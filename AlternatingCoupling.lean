module

public import Mathlib

@[expose] public section

/-!
# A counterexample to the alternating coupling question

Bérczi, Gehér, Imolay, Lovász, Maga and Schwarcz,
*Matroid Products via Submodular Coupling*, Section 5, Problem 1.

The last theorem, `Coupling.no_three_alternating_coupling`, uses the eight
terms of (3-ALT) directly and requires the two families of cylinders only.
The stronger explicit witness is `Coupling.counterexample`.
The two ground sets have cardinalities 4 and 10000. The second is written
as a sum to distinguish the four columns used in the contraction.

The finite certificate is part of this file. Each of its 240 leaves is an
instance of third alternation with a positive integer multiplier and explicit
relabellings of all eight subsets. The equality of the two lists of totals
is established by reduction inside the kernel.
-/

/-! ## 1. The two marginal functions and their third differences -/

open Finset
namespace Coupling
noncomputable section
variable {α β : Type} [DecidableEq α] [DecidableEq β]

def gain (F : Finset α → ℝ) (A B : Finset α) := F (A ∪ B) - F A
def cross (F : Finset α → ℝ) (A B C : Finset α) :=
  gain F A B - gain F (A ∪ C) B

structure Alt (F : Finset α → ℝ) : Prop where
  zero : F ∅ = 0
  inc : ∀ A B, 0 ≤ gain F A B
  sub : ∀ A B C, 0 ≤ cross F A B C
  third : ∀ A B C D, cross F (A ∪ D) B C ≤ cross F A B C

theorem Alt.mono {F : Finset α → ℝ} (h : Alt F) {A B : Finset α}
    (e : A ⊆ B) : F A ≤ F B := by
  have t := h.inc A B
  rwa [gain,union_eq_right.mpr e,sub_nonneg] at t

def poly (n : ℕ) (t : ℝ) : ℝ := ((n : ℝ)-2)*t - t*(t-1)/2
def cap (n : ℕ) (A : Finset α) : ℝ :=
  poly n A.card + if A.card = n then 1 else 0

variable [Fintype α] {n : ℕ}

theorem cap_step (hn : Fintype.card α = n) (A : Finset α) (x : α) :
    gain (cap n) A {x} = if x ∈ A then 0 else max 0 ((n:ℝ)-2-A.card) := by
  rw [gain,union_comm,singleton_union]
  split
  next hx => rw [insert_eq_of_mem hx,sub_self]
  next hx =>
    have hlt := card_le_univ (insert x A)
    rw [hn,card_insert_of_notMem hx] at hlt
    simp only [cap,poly,card_insert_of_notMem hx,ite_eq_right (show A.card ≠ n by omega),add_zero]
    by_cases he : A.card+1 = n
    · rw [ite_eq_left he,← he]; push_cast; rw [max_eq_left (by linarith)]; ring
    · rw [ite_eq_right he]; push_cast
      have hh : (A.card:ℝ)+2 ≤ n := by exact_mod_cast (show A.card+2 ≤ n by omega)
      rw [max_eq_right (by linarith)]; ring

theorem cap_alt (hn : Fintype.card α = n) (hn' : 2 ≤ n) :
    Alt (cap n : Finset α → ℝ) := by
  have mono1 (x : α) (A C : Finset α) :
      gain (cap n) (A ∪ C) {x} ≤ gain (cap n) A {x} := by
    rw [cap_step hn,cap_step hn]
    have hc : (A.card:ℝ) ≤ (A ∪ C).card := by
      exact_mod_cast card_le_card (show A ⊆ A ∪ C from subset_union_left)
    simp only [mem_union]
    split_ifs with h h1 h2
    · exact le_rfl
    · exact le_max_left _ _
    · exact False.elim (h (Or.inl h2))
    · exact max_le_max le_rfl (sub_le_sub_left hc _)
  have pair (x : α) (A C D : Finset α) :
      cross (cap n) (A ∪ D) {x} C ≤ cross (cap n) A {x} C := by
    have hu : ((A ∪ D) ∪ C).card + A.card ≤ (A ∪ C).card + (A ∪ D).card := by
      have h := card_union_add_card_inter (A ∪ C) (A ∪ D)
      rw [show A ∪ C ∪ (A ∪ D) = A ∪ D ∪ C by ext; simp; tauto] at h
      have h' := card_le_card (show A ⊆ (A ∪ C) ∩ (A ∪ D) from
        subset_inter subset_union_left subset_union_left)
      omega
    by_cases hd : x ∈ A ∪ D
    · have h1 := mono1 x A C
      rw [cross,cross,cap_step hn (A ∪ D),ite_eq_left hd,cap_step hn (A ∪ D ∪ C),
        ite_eq_left (mem_union_left _ hd)]
      linarith
    by_cases hc : x ∈ C
    · have h1 := mono1 x A D
      rw [cross,cross,cap_step hn (A ∪ D ∪ C),ite_eq_left (mem_union_right _ hc),
        cap_step hn (A ∪ C),ite_eq_left (mem_union_right _ hc)]
      linarith
    have ha : x ∉ A := fun h => hd (mem_union_left _ h)
    simp only [cross,cap_step hn]
    rw [ite_eq_right hd, ite_eq_right (show x ∉ A ∪ D ∪ C from fun h => (mem_union.mp h).elim hd hc),ite_eq_right ha,
      ite_eq_right (show x ∉ A ∪ C by simp [ha,hc])]
    have q1 := card_le_card (show A ⊆ A ∪ D from subset_union_left)
    have q2 := card_le_card (show A ⊆ A ∪ C from subset_union_left)
    have hu' : (((A ∪ D) ∪ C).card:ℝ) + A.card ≤ ((A ∪ C).card:ℝ) + (A ∪ D).card :=
      by exact_mod_cast hu
    have q1' : (A.card:ℝ) ≤ (A ∪ D).card := by exact_mod_cast q1
    have q2' : (A.card:ℝ) ≤ (A ∪ C).card := by exact_mod_cast q2
    simp only [max_def]; split_ifs <;> linarith
  have allB (B : Finset α) : (∀ A, 0 ≤ gain (cap n) A B) ∧
      (∀ A C, 0 ≤ cross (cap n) A B C) ∧
      (∀ A C D, cross (cap n) (A ∪ D) B C ≤ cross (cap n) A B C) := by
    induction B using Finset.induction_on with
    | empty => simp [gain,cross]
    | @insert x S hx ih =>
      have eg (A : Finset α) : gain (cap n) A (insert x S) =
          gain (cap n) A S + gain (cap n) (A ∪ S) {x} := by
        simp only [gain,union_insert,union_comm _ ({x} : Finset α),singleton_union]; ring
      have ec (A C : Finset α) : cross (cap n) A (insert x S) C =
          cross (cap n) A S C + cross (cap n) (A ∪ S) {x} C := by
        simp only [cross,eg,union_right_comm A C S]; ring
      refine ⟨fun A => ?_,fun A C => ?_,fun A C D => ?_⟩
      · rw [eg]
        apply add_nonneg (ih.1 A)
        rw [cap_step hn]; split
        · exact le_rfl
        · exact le_max_left _ _
      · rw [ec]
        exact add_nonneg (ih.2.1 A C) (sub_nonneg.mpr (mono1 x _ _))
      · rw [ec,ec,union_right_comm A D S]
        exact add_le_add (ih.2.2 A C D) (pair x _ _ _)
  refine ⟨?_, fun A B => (allB B).1 A, fun A B => (allB B).2.1 A,
    fun A B => (allB B).2.2 A⟩
  simp [cap,poly,show 0 ≠ n by omega]

end
end Coupling

/-! ## 2. Zero third differences persist on smaller sets -/

namespace Coupling
open Finset
noncomputable section

variable {X Y : Type} [DecidableEq X] [DecidableEq Y]
  [Fintype X] [Fintype Y]

def move (p : Equiv.Perm X) (q : Equiv.Perm Y) (A : Finset (X × Y)) :=
  A.map (p.prodCongr q).toEmbedding

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
lemma move_rect (p : Equiv.Perm X) (q : Equiv.Perm Y) (A : Finset X) (B : Finset Y) :
    move p q (A ×ˢ B) = (A.map p.toEmbedding) ×ˢ (B.map q.toEmbedding) := by
  ext ⟨x,y⟩
  simp only [move,mem_map,mem_product,Prod.exists,Equiv.toEmbedding_apply,
    Equiv.prodCongr_apply]
  constructor
  · rintro ⟨a,b,⟨ha,hb⟩,rfl,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
  · rintro ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩
    exact ⟨a,b,⟨ha,hb⟩,rfl⟩

omit [Fintype X] [Fintype Y] in
lemma move_union (p : Equiv.Perm X) (q : Equiv.Perm Y) (A B : Finset (X × Y)) :
    move p q (A ∪ B) = move p q A ∪ move p q B := map_union _ _

structure Model (F : Finset (X × Y) → ℝ) : Prop where
  alt : Alt F
  symm : ∀ p q S, F (move p q S) = F S
  cols : ∀ B : Finset Y, F (univ ×ˢ B) = cap 10000 B
  rows : ∀ A : Finset X, 3 * F (A ×ˢ univ) = 49985001 * cap 4 A

section
variable {α : Type} [DecidableEq α] {H : Finset α → ℝ}

def triple (H : Finset α → ℝ) (A B C : Finset α) :=
  cross H ∅ A B - cross H C A B

lemma rot (A B C : Finset α) : triple H A B C = triple H B C A := by
  simp only [triple,cross,gain,empty_union]
  rw [show C ∪ B ∪ A = A ∪ C ∪ B by ac_rfl,union_comm C A,union_comm B A]
  ring

lemma mono3 (h : Alt H) (A B : Finset α) {C D : Finset α} (s : C ⊆ D) :
    triple H A B C ≤ triple H A B D := by
  have t := h.third C A B D
  rw [union_eq_right.mpr s] at t
  exact sub_le_sub_left t _

lemma shrink (h : Alt H) {A B C U V W : Finset α}
    (s : A ⊆ U) (t : B ⊆ V) (u : C ⊆ W)
    (e : triple H U V W = 0) : triple H A B C = 0 := by
  have t1 := mono3 h A B u
  have t2 := mono3 h B W s
  have t3 := mono3 h W U t
  rw [rot A B W] at t1
  rw [rot B W U] at t2
  rw [rot W U V,e] at t3
  apply le_antisymm (t1.trans (t2.trans t3))
  have z := h.third ∅ A B C
  rw [empty_union] at z
  exact sub_nonneg.mpr z

end
variable {F : Finset (X × Y) → ℝ}

lemma Model.inter_add (h : Model F) (I J K : Finset X) (A B C : Finset Y)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (bd : A.card + B.card + C.card < 10000) :
    cross F ∅ (I ×ˢ A) ((J ×ˢ B) ∪ (K ×ˢ C)) =
      cross F ∅ (I ×ˢ A) (J ×ˢ B) + cross F ∅ (I ×ˢ A) (K ×ˢ C) := by
  have ht : triple F (univ ×ˢ A) (univ ×ˢ B) (univ ×ˢ C) = 0 := by
    have hca : Disjoint (C ∪ B) A := disjoint_union_left.mpr ⟨ac.symm,ab.symm⟩
    simp only [triple,cross,gain,empty_union,h.alt.zero,← product_union,h.cols,cap,
      card_union_of_disjoint hca,card_union_of_disjoint ac.symm,card_union_of_disjoint ab.symm,
      card_union_of_disjoint bc.symm]
    simp only [ite_eq_right (show A.card ≠ 10000 by omega),
      ite_eq_right (show B.card ≠ 10000 by omega),ite_eq_right (show C.card ≠ 10000 by omega),
      ite_eq_right (show C.card+B.card+A.card ≠ 10000 by omega),
      ite_eq_right (show C.card+A.card ≠ 10000 by omega),
      ite_eq_right (show C.card+B.card ≠ 10000 by omega),
      ite_eq_right (show B.card+A.card ≠ 10000 by omega),poly]
    push_cast
    ring
  have hr : ∀ (L : Finset X) (D : Finset Y), L ×ˢ D ⊆ univ ×ˢ D :=
    fun _ _ _ hx => mem_product.mpr ⟨mem_univ _,(mem_product.mp hx).2⟩
  have hs := shrink h.alt (hr I A) (hr J B) (hr K C) ht
  simp only [triple,cross,gain,empty_union] at hs ⊢
  rw [union_comm (J ×ˢ B) (K ×ˢ C)]
  linarith

omit [DecidableEq Y] [Fintype Y] in
lemma two_perm {x y u v : Y} (hxy : x ≠ y) (huv : u ≠ v) :
    ∃ q : Equiv.Perm Y, q x = u ∧ q y = v := by
  let f := fun b : Bool => if b then x else y
  let g := fun b : Bool => if b then u else v
  have hf : Function.Injective f := by
    intro a b; cases a <;> cases b <;> simp [f,hxy,hxy.symm]
  have hg : Function.Injective g := by
    intro a b; cases a <;> cases b <;> simp [g,huv,huv.symm]
  obtain ⟨q,hq⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨q,hq true,hq false⟩

lemma Model.single (h : Model F) (I : Finset X) (x y : Y) :
    F (I ×ˢ {x}) = F (I ×ˢ {y}) := by
  have hs := h.symm (Equiv.refl X) (Equiv.swap x y) (I ×ˢ {x})
  rw [move_rect] at hs
  simpa using hs.symm

lemma Model.pair (h : Model F) (I J : Finset X) {x y u v : Y}
    (hxy : x ≠ y) (huv : u ≠ v) :
    cross F ∅ (I ×ˢ {x}) (J ×ˢ {y}) = cross F ∅ (I ×ˢ {u}) (J ×ˢ {v}) := by
  obtain ⟨q,r,s⟩ := two_perm hxy huv
  have hs := h.symm (Equiv.refl X) q ((J ×ˢ {y}) ∪ (I ×ˢ {x}))
  rw [move_union,move_rect,move_rect] at hs
  simp [r,s] at hs
  simp only [cross,gain,empty_union]
  rw [h.single I x u,h.single J y v]
  rw [show F ((J ×ˢ {v}) ∪ (I ×ˢ {u})) = F ((J ×ˢ {y}) ∪ (I ×ˢ {x})) by simpa using hs]


end
end Coupling

/-! ## 3. Averaging the putative coupling over both permutation groups -/

namespace Coupling
open Finset
noncomputable section
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
variable {F : Finset (X × Y) → ℝ}

def Couples (f : Finset X → ℝ) (g : Finset Y → ℝ) (H : Finset (X × Y) → ℝ) : Prop :=
  Alt H ∧ (∀ A, H (A ×ˢ univ) = f A * g univ) ∧ (∀ B, H (univ ×ˢ B) = f univ * g B)

abbrev GroupXY (X Y : Type) := Equiv.Perm X × Equiv.Perm Y

def avg (f : GroupXY X Y → ℝ) : ℝ :=
  (∑ a, f a) / ((Fintype.card (GroupXY X Y) : ℝ) * 3)

lemma avg_const (c : ℝ) : avg (X:=X) (Y:=Y) (fun _ => c) = c/3 := by
  have hp : (0:ℝ) < Fintype.card (GroupXY X Y) := by exact_mod_cast Fintype.card_pos
  simp only [avg,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma avg_sub (f g : GroupXY X Y → ℝ) :
    avg (fun s => f s - g s) = avg f - avg g := by
  simp [avg,sum_sub_distrib,sub_div]

lemma avg_mono {f g : GroupXY X Y → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

lemma avg_pos {f : GroupXY X Y → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (by positivity)

def mean (F : Finset (X × Y) → ℝ) (A : Finset (X × Y)) :=
  avg fun s : GroupXY X Y => F (move s.1 s.2 A)

lemma averaged (hx : Fintype.card X = 4) (hy : Fintype.card Y = 10000)
    (hf : Couples (cap 4) (cap 10000) F) : Model (mean F) := by
  have gc (A B : Finset (X × Y)) : gain (mean F) A B =
      avg fun s : GroupXY X Y => gain F (move s.1 s.2 A) (move s.1 s.2 B) := by
    simp only [gain,mean,move_union,avg_sub]
  have cc (A B C : Finset (X × Y)) : cross (mean F) A B C =
      avg fun s : GroupXY X Y => cross F (move s.1 s.2 A) (move s.1 s.2 B) (move s.1 s.2 C) := by
    simp only [cross,gc,move_union,avg_sub]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simp only [mean,move,map_empty,hf.1.zero,avg_const,zero_div]
  · intro A B
    rw [gc]
    exact avg_pos fun _ => hf.1.inc _ _
  · intro A B C
    rw [cc]
    exact avg_pos fun _ => hf.1.sub _ _ _
  · intro A B C D
    rw [cc,cc]
    simp only [move_union]
    exact avg_mono fun _ => hf.1.third _ _ _ _
  · intro p q S
    unfold mean avg
    congr 1
    apply sum_equiv (Equiv.mulRight ((p,q) : GroupXY X Y)) (by simp)
    intro i hi
    unfold move
    rw [map_map]
    rfl
  · intro B
    have e (a : GroupXY X Y) : F (move a.1 a.2 (univ ×ˢ B)) = 3 * cap 10000 B := by
      rw [move_rect,map_univ_equiv,hf.2.2]
      have t : cap 4 (univ : Finset X) = 3 := by norm_num [cap,poly,hx]
      rw [t]
      simp [cap]
    simp only [mean,e,avg_const]
    ring
  · intro A
    have e (a : GroupXY X Y) : F (move a.1 a.2 (A ×ˢ univ)) = cap 4 A * 49985001 := by
      rw [move_rect,map_univ_equiv,hf.2.1]
      have t : cap 10000 (univ : Finset Y) = 49985001 := by norm_num [cap,poly,hy]
      rw [t]
      simp [cap]
    simp only [mean,e,avg_const]
    ring
end
end Coupling

/-! ## 4. The quadratic rectangle identity and the last column estimate -/

namespace Coupling
open Finset
noncomputable section
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
variable {F : Finset (X × Y) → ℝ}


lemma Model.increment (h : Model F) (I J : Finset X) {u v : Y} (huv : u ≠ v)
    (S : Finset Y) (x : Y) (hx : x ∉ S) (hs : S.card < 9999) :
    gain F (J ×ˢ S) (I ×ˢ {x}) = F (I ×ˢ {u}) -
        (S.card:ℝ) * cross F ∅ (I ×ˢ {u}) (J ×ˢ {v}) := by
  have hp : cross F ∅ (I ×ˢ {x}) (J ×ˢ S) =
        (S.card:ℝ) * cross F ∅ (I ×ˢ {u}) (J ×ˢ {v}) := by
    induction S using Finset.induction_on with
    | empty => simp [cross,gain]
    | @insert y S hy ih =>
      rw [card_insert_of_notMem hy] at hs ⊢
      rw [mem_insert,not_or] at hx
      rw [← singleton_union,product_union,h.inter_add I J J {x} {y} S
        (by simpa using hx.1) (by simpa using hx.2) (by simpa using hy)
        (by simp only [card_singleton];omega), h.pair I J hx.1 huv,ih hx.2 (by omega)]
      push_cast
      ring
  rw [cross,empty_union] at hp
  unfold gain at hp ⊢
  rw [empty_union,h.alt.zero,sub_zero,h.single I x u] at hp
  linarith only [hp]

lemma Model.rectval (h : Model F) (I : Finset X) {u v : Y} (huv : u ≠ v)
    (S : Finset Y) (hs : S.card ≤ 9999) :
    F (I ×ˢ S) = S.card * F (I ×ˢ {u}) -
       (S.card:ℝ) * (S.card-1:ℝ)/2 * cross F ∅ (I ×ˢ {u}) (I ×ˢ {v}) := by
  induction S using Finset.induction_on with
  | empty => simp [h.alt.zero]
  | @insert y S hy ih =>
    rw [card_insert_of_notMem hy] at hs ⊢
    have hv := h.increment I I huv S y hy (by omega)
    rw [gain,← product_union,union_comm,singleton_union] at hv
    rw [ih (by omega)] at hv
    push_cast
    linarith only [hv]

lemma Model.colval (h : Model F) (S : Finset Y) (hs : S.card < 10000) :
    F (univ ×ˢ S) = poly 10000 S.card := by
  rw [h.cols,cap,ite_eq_right hs.ne,add_zero]

lemma Model.exhaust (h : Model F) (I : Finset X) {u v : Y} (huv : u ≠ v)
    (hy : Fintype.card Y = 10000) :
    F (I ×ˢ {u}) = 9998 * cross F ∅ (I ×ˢ {u}) (univ ×ˢ {v}) := by
  let S := ({u,v} : Finset Y)ᶜ
  have hc : S.card = 9998 := by simp [S,card_compl,hy,huv]
  have hu : u ∉ S := by simp [S]
  have ht : (S ∪ {u}).card = 9999 := by rw [union_comm,singleton_union,card_insert_of_notMem hu,hc]
  have b := h.alt.mono (show univ ×ˢ S ∪ I ×ˢ {u} ⊆ (univ : Finset X) ×ˢ (S ∪ {u}) by
    rw [product_union]
    exact union_subset_union (Subset.refl _) (fun _ ha => mem_product.mpr
      ⟨mem_univ _,(mem_product.mp ha).2⟩))
  rw [h.colval _ (by omega),ht] at b
  have i := h.increment I univ huv S u hu (by omega)
  have p := h.alt.inc (univ ×ˢ S) (I ×ˢ {u})
  rw [gain] at i p
  rw [h.colval S (by omega),hc] at i p
  norm_num [poly,-Finset.product_singleton] at b i p
  linarith only [b,i,p]

/-- Difference of two samples on the four remaining columns is fixed,
    to within the increment of the last column on the full rectangle. -/
theorem Model.bounds (h : Model F) (hy : Fintype.card Y = 10000)
    (I : Finset X) (D : Finset Y) (hd : D.card = 9996) {u v : Y}
    (hu : u ∉ D) (hv : v ∉ D) (huv : u ≠ v) :
    let z := F (univ ×ˢ D ∪ I ×ˢ {u,v}) - F (univ ×ˢ D ∪ I ×ˢ {u})
    z ≤ cap 4 I / 3 ∧ cap 4 I / 3 ≤ z + 2/9999 := by
  have i := h.increment I univ huv D v hv (by omega)
  have t := h.inter_add I univ I {v} D {u} (by simpa using hv)
    (by simpa using huv.symm) (by simpa using hu) (by simp [hd])
  have e := h.exhaust I huv hy
  rw [hd] at i
  rw [h.pair I I huv.symm huv] at t
  rw [cross,cross] at t
  have q := h.rectval I huv (univ.erase v) (by simp [hy])
  rw [card_erase_of_mem (mem_univ v),card_univ,hy] at q
  have m := h.alt.mono (show I ×ˢ (univ.erase v) ⊆ I ×ˢ (univ : Finset Y) from
    fun _ ha => mem_product.mpr ⟨(mem_product.mp ha).1,mem_univ _⟩)
  have b := h.alt.sub ∅ (I ×ˢ {v}) (I ×ˢ (univ.erase v))
  have a := h.alt.mono (show I ×ˢ {v} ⊆ (univ : Finset X) ×ˢ {v} from
    fun _ ha => mem_product.mpr ⟨mem_univ _,(mem_product.mp ha).2⟩)
  rw [h.colval _ (by simp),card_singleton] at a
  simp only [cross,gain,empty_union,h.alt.zero] at b
  rw [← product_union,union_comm (univ.erase v),singleton_union,
    insert_erase (mem_univ v)] at b
  have heq : univ ×ˢ D ∪ I ×ˢ {u,v} =
      (univ ×ˢ D ∪ I ×ˢ {u}) ∪ I ×ˢ {v} := by
    rw [← singleton_union,product_union,union_assoc]
  rw [gain] at i
  simp only [gain,empty_union,h.alt.zero] at t
  rw [h.single I v u] at t
  norm_num [poly,-Finset.product_singleton] at i q a
  dsimp only
  rw [heq]
  have r := h.rows I
  constructor <;> linarith only [i,t,e,q,m,b,a,r]

end
end Coupling

/-! ## 5. Contracting 9996 columns and retaining four -/

namespace Coupling
open Finset
noncomputable section
variable {Z : Type} [DecidableEq Z] [Fintype Z]

abbrev Col (Z : Type) := Fin 4 ⊕ Z
def old (Z : Type) [Fintype Z] : Finset (Col Z) :=
  univ.map ⟨Sum.inr,Sum.inr_injective⟩
def newCol (Z : Type) : Fin 4 ↪ Col Z := ⟨Sum.inl,Sum.inl_injective⟩
def liftCell (Z : Type) : (Fin 4 × Fin 4) ↪ (Fin 4 × Col Z) :=
  ⟨fun x => (x.1, Sum.inl x.2), by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simpa using h⟩

def contract (F : Finset (Fin 4 × Col Z) → ℝ) (S : Finset (Fin 4 × Fin 4)) :=
  F (univ ×ˢ old Z ∪ S.map (liftCell Z)) - F (univ ×ˢ old Z)

variable {F : Finset (Fin 4 × Col Z) → ℝ}

omit [DecidableEq Z] [Fintype Z] in
lemma lift_rect (I B : Finset (Fin 4)) :
    (I ×ˢ B).map (liftCell Z) = I ×ˢ (B.map (newCol Z)) := by
  ext ⟨i,y⟩
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,e⟩ := mem_map.mp h
    change (a, Sum.inl b) = (i,y) at e
    cases e
    exact mem_product.mpr ⟨(mem_product.mp hab).1,mem_map.mpr ⟨_,(mem_product.mp hab).2,rfl⟩⟩
  · intro h
    obtain ⟨hi,hy⟩ := mem_product.mp h
    obtain ⟨b,hb,e⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨(i,b),mem_product.mpr ⟨hi,hb⟩,Prod.ext rfl e⟩

lemma Model.contract_symm (h : Model F) (p q : Equiv.Perm (Fin 4)) (S : Finset (Fin 4 × Fin 4)) :
    contract F (move p q S) = contract F S := by
  let r := q.sumCongr (Equiv.refl Z)
  have hr : (old Z).map r.toEmbedding = old Z := by
    unfold old
    rw [map_map]
    rfl
  have hh := h.symm p r (univ ×ˢ old Z ∪ S.map (liftCell Z))
  rw [move_union,move_rect,hr,map_univ_equiv] at hh
  unfold contract
  apply congrArg (fun t => t - F (univ ×ˢ old Z))
  unfold move at *
  rw [map_map] at hh ⊢
  exact hh

lemma Model.contract_third (h : Model F) (A B C D : Finset (Fin 4 × Fin 4)) :
    cross (contract F) (A ∪ D) B C ≤ cross (contract F) A B C := by
  have hh := h.alt.third (univ ×ˢ old Z ∪ A.map (liftCell Z)) (B.map (liftCell Z))
    (C.map (liftCell Z)) (D.map (liftCell Z))
  simp only [cross,gain,contract,map_union,union_assoc] at hh ⊢
  linarith only [hh]

omit [DecidableEq Z] in
lemma old_card (hz : Fintype.card Z = 9996) : (old Z).card = 9996 := by
  simp [old,hz]

omit [DecidableEq Z] in
lemma col_card (hz : Fintype.card Z = 9996) : Fintype.card (Col Z) = 10000 := by
  simp [Col,hz]

lemma Model.contract_cols (h : Model F) (hz : Fintype.card Z = 9996) (A : Finset (Fin 4)) :
    contract F (univ ×ˢ A) = cap 4 A := by
  have hd : Disjoint (old Z) (A.map (newCol Z)) := by
    rw [disjoint_left]
    rintro x hx hy
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,hi⟩ := mem_map.mp hy
    cases hi
  rw [contract,lift_rect,← product_union,h.cols,h.cols,cap,card_union_of_disjoint hd,
    card_map,old_card hz,cap,old_card hz,cap]
  have hl : A.card ≤ 4 := by simpa using card_le_univ A
  interval_cases A.card <;> norm_num [poly]

lemma Model.contract_bounds (h : Model F) (hz : Fintype.card Z = 9996) (I : Finset (Fin 4)) :
    let z := contract F (I ×ˢ {0,1}) - contract F (I ×ˢ {0})
    z ≤ cap 4 I / 3 ∧ cap 4 I / 3 ≤ z + 2 / 9999 := by
  have he := h.bounds (col_card hz) I (old Z) (old_card hz)
    (u := newCol Z 0) (v := newCol Z 1) (by simp [newCol,old]) (by simp [newCol,old])
    ((newCol Z).injective.ne (by decide))
  simp only [contract,lift_rect,map_insert,map_singleton,sub_sub_sub_cancel_right]
  exact he

end
end Coupling

/-! ## 6. An integer certificate on sixteen cells -/

/- An exact separation on a four by four contraction.
   Bit 4*j+i denotes cell (i,j). A permutation code contains four base-4
   digits specifying the source coordinates of its four outputs. -/
namespace GridCertificate
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section

def digit (p i : ℕ) := (p / 4^i) % 4

def valid (p : ℕ) : Bool :=
  ((1 <<< digit p 0 : ℕ) ||| (1 <<< digit p 1) ||| (1 <<< digit p 2) |||
    (1 <<< digit p 3)) == 15

def shuffle (s p mask step : ℕ) :=
  ((s >>> (step * digit p 0)) &&& mask) |||
  (((s >>> (step * digit p 1)) &&& mask) <<< step) |||
  (((s >>> (step * digit p 2)) &&& mask) <<< (step*2)) |||
  (((s >>> (step * digit p 3)) &&& mask) <<< (step*3))

def relabel (s p : ℕ) :=
  if valid p && valid (p / 256) then
    shuffle (shuffle s p 4369 1) (p / 256) 15 4
  else s

/-- On masks, use the low 16 bits. Repetitions in a third difference
    include the first and second difference conditions. -/
structure Grid (h : ℕ → ℝ) : Prop where
  symm : ∀ s p, h (relabel s p) = h s
  alt : ∀ s b c d,
    h s + h (s ||| b ||| c) + h (s ||| b ||| d) + h (s ||| c ||| d) ≤
    h (s ||| b) + h (s ||| c) + h (s ||| d) + h (s ||| b ||| c ||| d)

abbrev Terms := List (ℕ × ℕ)
def value (h : ℕ → ℝ) : Terms → ℝ
  | [] => 0
  | (i,w)::t => w * h i + value h t

-- Fuel exhaustion only appends the remaining terms. Soundness is unconditional.
def collect : ℕ → Terms → Terms → Terms
  | 0, a, b => a ++ b
  | _+1, [], b => b
  | _+1, a, [] => a
  | n+1, (i,w)::a, (j,v)::b =>
    if i == j then (i,w+v)::collect n a b
    else if i < j then (i,w)::collect n a ((j,v)::b)
    else (j,v)::collect n ((i,w)::a) b

theorem value_collect (h : ℕ → ℝ) (n : ℕ) (a b : Terms) :
    value h (collect n a b) = value h a + value h b := by
  induction n generalizing a b with
  | zero =>
    simp only [collect]
    induction a with
    | nil => simp [value]
    | cons x a ih => cases x; simp [value, ih, add_assoc]
  | succ n ih =>
    rcases a with _|⟨⟨i,w⟩,a⟩
    · simp [collect,value]
    rcases b with _|⟨⟨j,v⟩,b⟩
    · simp [collect,value]
    by_cases e : i = j
    · subst j; simp [collect,value,ih]; ring
    by_cases l : i < j <;> simp [collect,e,l,value,ih] <;> ring

def four (w i j k l : ℕ) : Terms :=
  collect 5 (collect 2 [(i,w)] [(j,w)]) (collect 2 [(k,w)] [(l,w)])

theorem value_four (h : ℕ → ℝ) (w i j k l : ℕ) :
    value h (four w i j k l) = w * (h i + h j + h k + h l) := by
  simp only [four, value_collect, value]
  ring

inductive Cert
  | leaf (w s b c d p q r t u v x y : ℕ)
  | join (a b : Cert)

def side (right : Bool) : Cert → Terms
  | .leaf w s b c d p q r t u v x y =>
    if right then four w (relabel (s ||| b) u) (relabel (s ||| c) v)
      (relabel (s ||| d) x) (relabel (s ||| b ||| c ||| d) y)
    else four w (relabel s p) (relabel (s ||| b ||| c) q)
      (relabel (s ||| b ||| d) r) (relabel (s ||| c ||| d) t)
  | .join a b => collect 600 (side right a) (side right b)

theorem sound {h : ℕ → ℝ} (G : Grid h) (z : Cert) :
    value h (side false z) ≤ value h (side true z) := by
  induction z with
  | leaf w s b c d p q r t u v x y =>
    simp only [side, Bool.false_eq_true, ↓reduceIte, value_four, G.symm]
    exact mul_le_mul_of_nonneg_left (G.alt s b c d) (Nat.cast_nonneg w)
  | join a b ia ib =>
    simp only [side, value_collect]
    exact add_le_add ia ib

def witness : Cert :=
  (.join (.join (.join (.join (.join (.join (.join (.leaf 148524021332421 0 1 2 64 58395 58545 57720 57657 58476 58413 57630 58566)
  (.join (.leaf 193609077734229 0 1 32 1024 58395 57780 53880 50745 58476 57645 53790 50916)
  (.leaf 1108638900812814 4096 1 16 8192 37740 46188 37812 34740 40044 36204 37809 37812)))
  (.join (.join (.leaf 76088107848924 4096 1 32 1024 37740 45492 29304 7113 40044 34737 19314 50916)
  (.leaf 1242552796770 4096 2 4 128 37740 40152 34701 34638 37809 37746 34659 40035))
  (.join (.leaf 264650047226718 4096 2 32 8192 37740 37809 37809 34737 37809 34737 37809 37809)
  (.leaf 41478568845516 4096 2 64 2048 37740 34761 19341 6990 37809 34674 19299 6969))))
  (.join (.join (.join (.leaf 377600239374852 4096 2 64 8192 37740 34761 37809 34758 37809 34674 37809 34761)
  (.leaf 256762480311360 12288 1 32 16384 37809 34740 37848 34761 37812 34737 37830 34788))
  (.join (.leaf 12571102463445 12288 1 64 128 37809 34776 34716 34587 37812 34758 34695 36276)
  (.leaf 158204290413984 28672 1 32 32768 37830 34788 37740 34605 37848 34761 37659 34740)))
  (.join (.join (.leaf 22991726134818 4352 1 2 64 20076 30900 57720 57828 30828 30900 14712 58584)
  (.leaf 562488794822880 4352 1 2 1024 20076 30900 29304 29412 30828 30900 20088 29412))
  (.join (.leaf 844312462541484 4352 1 512 8192 20076 29364 25524 20145 30828 20148 19380 20148)
  (.leaf 20273806269726 4352 2 64 2048 20076 57828 29364 13944 30900 14712 20076 50916)))))
  (.join (.join (.join (.leaf 43904094488526 8448 1 2 4 19380 27828 27876 30945 25524 29361 19410 27876)
  (.join (.leaf 1242552796770 8448 1 64 2048 19380 34776 20148 7734 25524 7122 20109 7896)
  (.leaf 14344239377664 8448 1 512 1024 19380 20148 20196 20169 25524 20145 20169 20196)))
  (.join (.join (.leaf 226672632395226 8448 1 1024 4096 19380 20196 25524 19416 25524 20169 19380 19416)
  (.leaf 58947924567792 8448 1 1024 32768 19380 20196 25500 19314 25524 20169 19356 19320))
  (.join (.leaf 341853434334339 8448 4 512 4096 19380 29385 25560 20145 19410 20145 19380 20166)
  (.leaf 114070384821384 12544 1 2 64 19380 27828 34776 11745 25524 19377 10200 40152))))
  (.join (.join (.join (.leaf 48178268324064 12544 1 64 512 19380 34776 20148 7878 25524 10200 20145 7896)
  (.leaf 3942124328700 12544 1 16384 32768 19380 25560 25500 19308 25524 19416 19356 25452))
  (.join (.leaf 45071600943234 12544 2 1024 32768 19380 20193 19377 19320 19377 19416 19356 19425)
  (.leaf 3229995360132 12544 2 16384 32768 19380 19425 19377 19308 19377 19416 19356 19377)))
  (.join (.join (.leaf 383536820471877 12544 4 2048 16384 19380 19314 19410 19308 25560 19356 19416 19314)
  (.leaf 58947924567792 24832 1 512 32768 19416 19428 25452 19377 25560 19425 19308 19380))
  (.join (.leaf 24511756193904 24832 2 1024 4096 19416 20169 19425 19410 19425 19410 19416 19401)
  (.leaf 71519027031237 24832 2 2048 4096 19416 20025 19425 19308 19425 19299 19416 19377))))))
  (.join (.join (.join (.join (.leaf 101531606633352 28928 1 2048 32768 19416 19308 25452 19299 25560 19308 19308 19308)
  (.join (.leaf 225991218212148 28928 2 2048 32768 19416 19377 19377 19299 19425 19308 19308 19341)
  (.leaf 58947924567792 57600 1 512 4096 19308 19380 25452 19377 25452 19377 19308 19380)))
  (.join (.join (.leaf 62890048896492 61696 1 2 64 19308 25524 34680 7113 25452 19377 7026 37848)
  (.leaf 161493150449691 13056 1 2 4 20145 30897 30948 30945 20148 20145 20166 30945))
  (.join (.leaf 5648792168748 13056 1 1024 16384 20145 20196 19428 20166 20148 20193 19425 20184)
  (.leaf 27902012136960 13056 4 1024 32768 20145 20166 19398 19425 20166 20193 19377 19398))))
  (.join (.join (.join (.leaf 187862476336905 21248 8 1024 8192 19428 20043 19335 20166 19347 20178 19425 19995)
  (.leaf 97532993444676 21248 8 2048 32768 19428 20067 19347 19347 19347 20088 19380 19347))
  (.join (.leaf 78461886099228 29440 1 2048 32768 19425 19380 19380 19335 19428 19377 19377 19356)
  (.leaf 157670581399095 29440 8 1024 32768 19425 19995 19335 19398 19335 20166 19377 19227)))
  (.join (.join (.leaf 182182337592999 29440 8 2048 32768 19425 19335 19335 19335 19335 19377 19377 19335)
  (.leaf 22461363288504 54016 2 1024 8192 19380 19401 19377 19398 19377 19410 19377 19401))
  (.join (.leaf 31866720373440 62208 1 2 4 19377 25521 19416 19401 19380 19377 19398 25569)
  (.leaf 22438698593094 62208 1 2 64 19377 25521 7128 7113 19380 19377 7110 25542)))))
  (.join (.join (.join (.leaf 29993988265122 30464 2048 32768 2048 20166 19995 20166 19995 20166 19398 20166 19995)
  (.join (.leaf 32723514525696 30464 1 2048 32768 20166 20184 19416 19995 20184 20166 19398 20076)
  (.leaf 157670581399095 46848 4 2048 16384 19425 19998 19398 19995 19398 20103 19398 19998)))
  (.join (.join (.leaf 321154082686368 4368 32 512 8192 14700 14772 11700 7860 14772 14004 10164 14769)
  (.leaf 10933682341572 8464 1 2 4 10164 40116 40164 40164 37812 40116 37848 40164))
  (.join (.leaf 12058043793246 8464 1 32 512 10164 36276 20148 14769 37812 11700 7860 14772)
  (.leaf 158963848978176 8464 2 32 4096 10164 51633 37812 11700 40116 11700 10164 11697))))
  (.join (.join (.join (.leaf 439253559708912 8464 64 1024 4096 10164 14793 10200 7128 11748 7908 10164 10200)
  (.leaf 37892509001100 12560 2 32 512 10164 11697 7857 14769 37812 11700 7860 14769))
  (.join (.leaf 85763109318552 28944 32 2048 32768 10200 7092 10164 7020 10212 7020 10092 7092)
  (.leaf 7884248657400 28944 128 2048 32768 10200 10092 10092 7020 10092 7020 10092 10083)))
  (.join (.join (.leaf 30441103511868 12816 4 32 256 7092 36297 20184 14769 27876 11697 7860 14790)
  (.leaf 9535553672724 21008 1 2 128 7140 25572 10164 34737 19428 34785 10161 34737))
  (.join (.leaf 39185589505212 21008 1 32 128 7140 10212 10164 11745 19428 10209 10161 11748)
  (.leaf 58955761185084 21008 1 128 8192 7140 10164 19428 10161 19428 10161 7140 10164)))))))
  (.join (.join (.join (.join (.join (.leaf 89345692199718 21008 32 256 8192 7140 10212 10209 7140 10209 7140 7140 10209)
  (.join (.leaf 1666883541540 61968 1 2 64 7092 25524 10212 34761 19380 34737 10185 34785)
  (.leaf 59556281813412 61968 1 32 64 7092 10164 10212 10185 19380 10161 10185 10212)))
  (.join (.join (.leaf 9535553672724 13072 1 1024 32768 7860 20196 19380 7140 20148 7908 7092 19428)
  (.leaf 3346432986852 13072 64 1024 16384 7860 7896 7128 7896 14820 7908 7140 7890))
  (.join (.leaf 22461363288504 58128 32 1024 4096 7092 7137 10161 7128 10161 7128 7092 7137)
  (.leaf 10234618007148 26128 1 32 64 7896 7908 7896 14790 20184 14793 14790 14808))))
  (.join (.join (.join (.leaf 3390255943056 26128 2 256 32768 7896 7905 7137 7128 7905 7896 7128 7137)
  (.leaf 30191894937810 26128 2 2048 32768 7896 7905 7137 7788 7905 7896 7128 7857))
  (.join (.leaf 9535553672724 42512 1 256 4096 7140 20148 19428 7140 19428 7860 7140 19428)
  (.leaf 1666883541540 62992 1 2 4 7128 19428 19416 25560 19416 7137 7122 25560)))
  (.join (.join (.leaf 24011039421756 30480 1 2 128 7896 20196 7788 7857 20184 7905 7788 7860)
  (.leaf 11014834285836 30480 128 2048 32768 7896 7788 7020 7788 7788 7896 7128 7779))
  (.join (.leaf 87165323642529 65296 32 32 32 7788 7857 7857 7857 7857 7857 7857 7857)
  (.leaf 9542803816044 65296 2 32 2 7788 7857 7857 7857 7857 7857 7857 7857)))))
  (.join (.join (.join (.leaf 82671134180382 65296 2 64 2 7788 7881 7857 7881 7857 7794 7857 7881)
  (.join (.leaf 91327319723709 13104 1 2 1 14769 58545 14772 58545 14772 14769 14772 58545)
  (.leaf 9018495929664 21296 1 2 128 10212 37860 11748 11745 10212 10209 11748 36324)))
  (.join (.join (.leaf 5456989819368 21296 1 128 2048 10212 11748 7908 14712 10212 11748 7908 14712)
  (.leaf 1429007303268 21296 4 128 2048 10212 14802 14034 14712 14802 11748 7908 14706))
  (.join (.leaf 6692865973704 21296 8 64 2048 10212 11667 7059 14040 10131 11748 7908 14691)
  (.leaf 28139876584956 21296 8 128 2048 10212 10131 7059 14712 10131 11748 7908 14691))))
  (.join (.join (.join (.leaf 10096629762132 29488 64 64 64 10209 11745 11745 11745 11745 11745 11745 11745)
  (.leaf 29633305599630 29488 128 128 128 10209 10161 10161 10161 10161 10161 10161 10161))
  (.join (.leaf 175279714378893 29488 32768 32768 32768 10209 10161 10161 10161 10161 10161 10161 10161)
  (.leaf 17533447763715 29488 1 2 1 10209 37857 10212 37857 10212 10209 10212 37857)))
  (.join (.join (.leaf 8061127137891 29488 1 2 64 10209 37857 11748 11745 10212 10209 11745 36321)
  (.leaf 14577114631104 54064 4 64 1024 10164 10194 7122 10194 10194 10212 7140 10194))
  (.join (.leaf 89286207721983 62256 64 64 64 10161 10209 10209 10209 10209 10209 10209 10209)
  (.leaf 7171253881500 62256 1 2 1 10161 37809 10164 37809 10164 10161 10164 37809))))))
  (.join (.join (.join (.join (.leaf 9939719177772 62256 1 2 64 10161 37809 10212 10209 10164 10161 10209 34785)
  (.join (.leaf 22029668571672 62768 1 2 128 7140 19428 10104 10209 7140 7137 10104 10212)
  (.leaf 19374146133732 30512 8 64 8 7905 14619 7815 14619 7815 14790 7815 14619)))
  (.join (.join (.leaf 2130043753143 30512 1 2 64 7905 20193 14808 14793 7908 7905 14790 14817)
  (.leaf 28928886033186 46896 64 64 64 7137 10209 10209 10209 10209 10209 10209 10209))
  (.join (.leaf 704419566444 46896 4 16384 4 7137 7110 7110 7110 7110 7137 7110 7110)
  (.leaf 150024505833261 63280 128 128 128 7137 7089 7089 7089 7089 7089 7089 7089))))
  (.join (.join (.join (.leaf 4233924294882 63280 1 2 64 7137 19425 10200 10185 7140 7137 10182 10209)
  (.leaf 188668680158313 65328 64 64 64 7857 7878 7878 7878 7878 7878 7878 7878))
  (.join (.leaf 1725415766478 65328 1 2 4 7857 20145 7896 7881 7860 7857 7878 20193)
  (.leaf 21504189886875 30576 128 128 128 14790 14790 14790 14790 14790 14790 14790 14790)))
  (.join (.join (.leaf 9509308857216 46960 4 16384 4 10209 10182 10182 10182 10182 10182 10182 10182)
  (.leaf 4842462544866 46960 1 2 16384 10209 10209 10200 10185 10212 10209 10182 10209))
  (.join (.leaf 40089885583839 63344 128 128 128 10182 11718 11718 11718 11718 11718 11718 11718)
  (.leaf 148933705820607 64368 128 128 128 7137 11655 11655 11655 11655 11655 11655 11655)))))
  (.join (.join (.join (.leaf 1090800012654 64368 1 2 128 7137 7137 11676 11661 7140 7137 11655 11697)
  (.join (.leaf 378783071575413 65392 128 128 128 7878 14619 14619 14619 14619 14619 14619 14619)
  (.leaf 169897531319748 8721 2 32 256 20148 58545 30900 14772 58545 57777 20148 58545)))
  (.join (.join (.leaf 145886491897992 12817 2 32 256 19380 46257 30900 14772 27828 11700 20148 58545)
  (.leaf 14475485749032 12817 4 256 16384 19380 30948 25572 19428 27876 20148 19428 19416))
  (.join (.leaf 34245657428904 12817 4 2048 32768 19380 29412 25572 19356 27876 20148 19380 19320)
  (.leaf 41814640654758 16913 2 32 256 19428 46281 30936 14808 25572 10212 20184 58566))))
  (.join (.join (.join (.leaf 699064334424 16913 256 1024 8192 19428 20184 19428 20184 20184 20184 19428 20184)
  (.leaf 14475485749032 25361 4 1024 4096 19428 20184 19416 20184 19416 20184 19428 20184))
  (.join (.leaf 19071107345448 25361 8 2048 4096 19428 19356 25524 19380 25524 20196 19428 19356)
  (.leaf 9535553672724 26129 2 256 4096 20184 20196 19428 20184 20196 20184 19416 20196)))
  (.join (.join (.leaf 26679375473238 13089 2 1024 16384 7860 29409 25569 7908 30897 7908 7140 20193)
  (.leaf 20535420452472 13089 2 1024 32768 7860 29409 25521 7140 30897 7908 7092 19425))
  (.join (.leaf 5436052270668 29473 2048 32768 2048 7140 7092 7092 7092 7092 7092 7092 7092)
  (.leaf 34221946118544 29473 2 1024 32768 7140 20193 25521 7140 25569 7908 7092 19425))))))))
  (.join (.join (.join (.join (.join (.join (.leaf 11717422189092 29473 4 8 2048 7140 27873 20193 19377 25569 25521 7092 27825)
  (.join (.leaf 36329481627156 29473 4 2048 32768 7140 20193 25569 7092 25569 7092 7092 19425)
  (.leaf 6724689645960 29473 8 1024 32768 7140 20145 25521 7140 25521 7908 7092 19377)))
  (.join (.join (.leaf 21489004307376 62241 4 8 64 7092 25521 7122 34740 25569 25521 10212 25545)
  (.leaf 17281401981552 33825 2 16 2048 7140 46110 29325 13980 27705 11640 50835 58395))
  (.join (.leaf 24197166863964 33825 2 64 256 7140 46110 29325 14700 27705 36210 7860 50823)
  (.leaf 10389084336756 37921 2 4 16 7140 25545 37842 34770 25545 37830 10200 37842))))
  (.join (.join (.join (.leaf 23756466044232 37921 2 16 64 7140 37842 37830 11640 25545 10200 11640 34770)
  (.leaf 28411246113480 37921 2 16 16384 7140 37842 25545 10200 25545 10200 10200 37842))
  (.join (.leaf 15401505486132 37921 2 256 8192 7140 19425 25545 7140 25545 7140 7140 19425)
  (.leaf 20248310147400 37921 8 16 16384 7140 45426 37686 10200 27705 10200 10200 36210)))
  (.join (.join (.leaf 9169655546196 37921 8 64 512 7140 39990 27705 14700 27705 11640 7860 39990)
  (.leaf 10888234761456 37921 16 64 128 7140 11640 11640 11640 10200 11640 11640 11640))
  (.join (.leaf 27687563167392 37921 16 2048 8192 7140 13980 10200 7860 10200 7860 7140 7860)
  (.leaf 44425858107114 46113 2 16 16384 7140 37830 25545 10200 25545 10200 7140 37830)))))
  (.join (.join (.join (.leaf 36299281646304 46113 2 128 16384 7140 34758 25545 10104 25545 10104 7140 34758)
  (.join (.leaf 8543855002374 46113 4 64 16384 7140 34770 37830 34770 37830 34770 7140 34770)
  (.leaf 2479630158612 46113 8 128 16384 7140 34638 25401 10104 25401 10104 7140 34638)))
  (.join (.join (.leaf 28858576017912 62497 2 4 16 7140 25545 37830 34770 25545 37830 10200 37830)
  (.leaf 9504675038304 21793 2 512 8192 7908 20193 19425 7908 20193 7908 7140 20193))
  (.join (.leaf 1143608384520 29985 8 2048 32768 7140 20145 19377 7092 27873 7908 7140 19341)
  (.leaf 29105505693828 38177 64 512 16384 7140 13932 10200 7140 11640 7860 7140 7128))))
  (.join (.join (.join (.leaf 6957877793544 42273 2 512 4096 7140 20145 19425 7140 20145 20145 7140 19425)
  (.leaf 8215156018692 42273 4 512 4096 7140 29229 25569 7140 30765 20145 7140 19425))
  (.join (.leaf 3248174122740 42273 8 2048 16384 7140 29325 19377 7092 29325 20145 7140 20109)
  (.leaf 3075004283616 46369 4 128 16384 7140 34680 25545 10104 25569 10104 7140 34674)))
  (.join (.join (.leaf 21566499743376 46369 64 2048 16384 7140 7128 10200 7092 10200 7860 7140 7128)
  (.leaf 4253255771328 50465 2 512 8192 7140 19425 19425 19425 19425 7140 7140 19425))
  (.join (.leaf 33823391732820 50465 4 512 8192 7140 19401 25545 19425 25545 7140 7140 19401)
  (.leaf 16255036150164 50465 16 64 128 7140 11640 11640 11640 10200 10200 11640 11640))))))
  (.join (.join (.join (.join (.leaf 36505154320704 54561 16 512 8192 7140 7140 7140 7140 10200 7140 7140 7140)
  (.join (.leaf 22361224879440 58657 64 512 4096 7140 7128 10200 7140 10200 19425 7140 7128)
  (.leaf 11268219582522 30497 2 2048 32768 7908 20193 19425 7860 20193 7908 7140 20145)))
  (.join (.join (.leaf 17322677220978 30497 4 2048 32768 7908 20169 19401 7860 20169 7908 7140 20169)
  (.leaf 182727871218 30497 8 2048 32768 7908 20145 19377 7860 20145 7908 7140 20109))
  (.join (.leaf 17774501822208 46881 4 2048 16384 7140 20193 19401 7860 19425 7860 7140 20169)
  (.leaf 17784590073120 55073 128 2048 8192 7140 7836 7092 7860 7092 7860 7140 7836))))
  (.join (.join (.join (.leaf 2012408638344 52257 2 4 8 7860 30777 30765 30765 20145 30777 30765 30765)
  (.leaf 10124155073700 52257 4 256 4096 7860 20169 19401 7860 30777 7860 7092 20169))
  (.join (.leaf 21848915109294 56353 64 256 8192 7092 7896 7128 7092 11640 7860 7092 7128)
  (.leaf 19409626854234 56353 64 512 8192 7092 7896 7128 19377 11640 7860 7092 7128)))
  (.join (.join (.leaf 6094651262580 56609 2 4 16 7860 20169 20148 7896 20145 20169 7860 20196)
  (.leaf 19181735885574 56609 4 512 8192 7860 20169 19401 7860 20169 7860 7092 20169))
  (.join (.leaf 16640267825250 56609 16 64 128 7860 14712 14700 14700 7860 7896 7836 14700)
  (.leaf 7461967190688 60705 2 4 16 7092 20169 19380 7128 20145 20169 7092 19428)))))
  (.join (.join (.join (.leaf 8699485540806 60705 4 512 4096 7092 20169 19401 7860 20169 20145 7092 20169)
  (.join (.leaf 9578382834456 64801 2 16 64 7092 19380 7137 7128 19377 7092 7128 7140)
  (.leaf 9018495929664 25393 128 2048 4096 10212 14820 10164 7092 11748 7908 10212 10164)))
  (.join (.join (.leaf 4509039354840 25905 2 512 32768 7140 20193 19428 7140 19428 7908 7140 19425)
  (.leaf 6235462798848 25905 2 2048 32768 7140 20193 19428 7092 19428 7908 7140 19380))
  (.join (.leaf 3730983595344 25905 128 2048 32768 7140 14052 10104 7092 11736 7908 7140 7068)
  (.leaf 9456306386688 42289 2 512 4096 7140 20145 19428 7140 19428 7860 7140 19425))))
  (.join (.join (.join (.leaf 5931630746658 58673 64 512 4096 7140 10200 10200 7140 10200 7140 7140 10200)
  (.leaf 14755637811420 54833 2 256 8192 7140 19428 19425 7140 19425 7140 7140 19425))
  (.join (.leaf 1368157206024 30513 2048 2048 2048 7908 7908 7908 7908 7908 7908 7908 7908)
  (.leaf 4363200050616 50993 128 2048 8192 7140 13932 7092 7860 13932 7860 7140 7836)))
  (.join (.join (.leaf 1574846607492 55089 4 128 2048 7140 11736 7896 7836 7128 7092 7860 13944)
  (.leaf 7754785143696 63281 2048 2048 2048 7140 7860 7860 7860 7860 7860 7860 7860))
  (.join (.leaf 3773544266016 63281 2 8 128 7140 19377 7089 7068 19425 19380 7092 19377)
  (.leaf 1288195767000 64561 4 8 256 7092 34635 7128 7068 7128 7068 7092 25524)))))))
  (.join (.join (.join (.join (.join (.leaf 4180869485442 56625 512 8192 512 7860 7860 7860 7860 7860 7092 7860 7860)
  (.join (.leaf 1226504391840 60721 4 512 4096 7092 7896 7128 7860 7128 7860 7092 7896)
  (.leaf 3117731399424 60977 256 4096 256 7860 7860 7860 7860 7860 7092 7860 7860)))
  (.join (.join (.leaf 2224327141116 60977 4 256 4096 7860 7896 7128 7860 7896 7860 7092 7896)
  (.leaf 2181600025308 60977 64 256 4096 7860 7896 7128 7860 7896 7860 7092 7896))
  (.join (.leaf 370721190186 26209 8 8 8 14808 58422 58422 58422 58422 58422 58422 58422)
  (.leaf 67375775011608 26209 128 128 128 14808 14808 14808 14808 14808 14808 14808 14808))))
  (.join (.join (.join (.leaf 4509247964832 26209 2 4 2 14808 58566 58569 58566 58569 58566 58569 58566)
  (.leaf 7070128836768 30305 128 128 128 10200 11736 11736 11736 11736 11736 11736 11736))
  (.join (.leaf 2254519677420 30305 2 4 2 10200 40134 37833 40134 37833 37830 37833 40134)
  (.leaf 909969492960 30305 128 2048 128 10200 14808 11736 14808 11736 7896 11736 14808)))
  (.join (.join (.leaf 12766737490308 58977 16 16 16 10200 10200 10200 10200 10200 10200 10200 10200)
  (.leaf 8170770775842 58977 2 4 128 10200 37830 36297 36294 37833 37830 11736 46134))
  (.join (.leaf 13912311090906 63073 128 128 128 10200 10200 10200 10200 10200 10200 10200 10200)
  (.leaf 3439004065764 63073 2 4 2 10200 37830 37833 37830 37833 37830 37833 37830)))))
  (.join (.join (.join (.leaf 1096480063116 63073 8 128 8 10200 37686 37686 37686 37686 10200 37686 37686)
  (.join (.leaf 644097883500 63073 128 2048 128 10200 10092 10200 10092 10200 7128 10200 10092)
  (.leaf 5327775356520 63073 2 4 16 10200 37830 10209 10194 37833 37830 10200 37830)))
  (.join (.join (.leaf 10856833035678 63073 2 4 128 10200 37830 34761 34758 37833 37830 10200 34758)
  (.leaf 13062589714692 30561 128 128 128 7896 14808 14808 14808 14808 14808 14808 14808))
  (.join (.leaf 4260087506286 30561 2 4 16 7896 30918 14817 14802 7905 7890 14808 58566)
  (.leaf 5090183964804 63329 2 4 16 7128 25542 10209 10194 7137 7122 10200 37830))))
  (.join (.join (.join (.leaf 4823020730232 51809 16 1024 8192 7140 13944 10164 7896 11676 7896 7140 7896)
  (.leaf 19374146133732 51809 128 1024 8192 7140 14700 11676 7896 11676 7896 7140 14700))
  (.join (.leaf 1574846607492 55905 16 256 8192 7140 7140 10164 7140 10164 7140 7140 7140)
  (.leaf 2048391935640 60001 16 256 4096 7140 7140 10164 7140 10164 7140 7140 7140)))
  (.join (.join (.leaf 644097883500 65121 2 4 128 7128 19398 10161 10098 19401 19398 10092 37686)
  (.leaf 1574846607492 60273 2 4 4096 7140 19425 7137 7128 7137 7128 7140 19425))
  (.join (.leaf 54559172174283 13107 4 4 4 58545 58593 58593 58593 58593 58593 58593 58593)
  (.leaf 6973655058387 29491 4 4 4 37857 40161 40161 40161 40161 40161 40161 40161))))))
  (.join (.join (.join (.join (.leaf 17481694249458 29491 32768 32768 32768 37857 37809 37809 37809 37809 37809 37809 37809)
  (.join (.leaf 370721190186 49971 4096 8192 4096 37809 37809 37812 37809 37812 37809 37812 37809)
  (.leaf 741442380372 54067 4 64 1024 37812 37860 25572 10212 37860 34788 19428 37842)))
  (.join (.join (.leaf 6295847871456 25907 4 64 4 19428 46290 27876 46290 27876 11748 27876 46290)
  (.leaf 2224327141116 25907 8 128 8 19428 46290 27876 46290 27876 11748 27876 46290))
  (.join (.leaf 2224327141116 25907 4 64 2048 19428 46290 29409 14049 27876 11748 20193 53958)
  (.leaf 7881459779196 42291 4 128 4 19428 36312 25572 36312 25572 14001 25572 36312))))
  (.join (.join (.join (.leaf 1574846607492 42291 4 128 512 19428 36312 30897 14001 25572 14001 20145 55437)
  (.leaf 8022271315464 46387 2048 2048 2048 19428 20148 20148 20148 20148 20148 20148 20148))
  (.join (.leaf 2461918532832 62771 4 64 2048 19428 37842 19428 7140 25572 10212 19380 19410)
  (.leaf 10650218765715 30515 4 4 4 20193 30945 30945 30945 30945 30945 30945 30945)))
  (.join (.join (.leaf 1285535610846 46899 2048 2048 2048 19425 20145 20145 20145 20145 20145 20145 20145)
  (.leaf 5896900113210 63283 2048 2048 2048 19425 20145 20145 20145 20145 20145 20145 20145))
  (.join (.leaf 9169655546196 52275 4 4 4 20145 58398 58398 58398 58398 58398 58398 58398)
  (.leaf 3293300263248 56371 4 256 4 19380 20196 19428 20196 19428 20148 19428 20196)))))
  (.join (.join (.join (.leaf 1574846607492 56371 4 128 256 19380 45390 20196 7860 19428 7092 20148 57720)
  (.join (.leaf 1226504391840 56371 4 256 512 19380 20196 19425 20148 19428 20148 19377 20196)
  (.leaf 4171484346732 64563 4 256 512 19377 19428 19425 20145 19425 19380 19377 20193)))
  (.join (.join (.leaf 17040350025144 30291 32768 32768 32768 7140 7140 7140 7140 7140 7140 7140 7140)
  (.leaf 4448654282232 46675 4 128 16384 7140 34758 25554 10209 25554 11745 7140 34758))
  (.join (.leaf 17125804256760 42835 2048 2048 2048 7140 7908 7908 7908 7908 7908 7908 7908)
  (.leaf 1786808516616 42835 8 128 2048 7140 50823 50823 14001 27864 14769 7908 50823))))
  (.join (.join (.join (.leaf 3328308230976 46963 16384 16384 16384 10209 10209 10209 10209 10209 10209 10209 10209)
  (.leaf 6987700125864 65395 4 4 4 7905 20166 20166 20166 20166 20166 20166 20166))
  (.join (.leaf 4260087506286 30583 8 8 8 58566 58566 58566 58566 58566 58566 58566 58566)
  (.leaf 741442380372 46967 8 8 8 37857 40161 40161 40161 40161 40161 40161 40161)))
  (.join (.join (.leaf 9350271471090 63351 8 8 8 37830 40134 40134 40134 40134 40134 40134 40134)
  (.leaf 9195849670212 64375 1024 1024 1024 19425 20166 20166 20166 20166 20166 20166 20166))
  (.join (.leaf 25533821267166 65399 8 8 8 20166 30918 30918 30918 30918 30918 30918 30918)
  (.leaf 25533821267166 65527 8 8 8 14790 58395 58395 58395 58395 58395 58395 58395)))))))))

def lhs : Terms := [(0, 342133099066650), (1, 843299119705644), (51, 1333031583307158), (119, 98558189897376), (255, 220388084189913)]
def rhs : Terms := [(3, 1333031583307158), (7, 98558189897376), (15, 158204290413984), (17, 843299119705644), (4095, 378783071575413), (65535, 25533821267166)]

theorem balance :
    collect 600 (side false witness) rhs = collect 600 (side true witness) lhs := by
  exact of_decide_eq_true rfl

theorem separation {h : ℕ → ℝ} (G : Grid h) : value h lhs ≤ value h rhs := by
  have he := congrArg (value h) balance
  rw [value_collect, value_collect] at he
  linarith only [he, sound G witness]

end
end GridCertificate

/-! ## 7. Reading a bit permutation as a permutation of the grid -/

namespace Coupling
open Finset GridCertificate
abbrev Four := Fin 4

def pick (p : ℕ) (i : Four) : Four := ⟨digit p i, Nat.mod_lt _ (by decide : 0 < 4)⟩

theorem good_pick (p : ℕ) (h : valid p = true) : Function.Bijective (pick p) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i
  have go : (15 : ℕ).testBit i = true := by fin_cases i <;> decide
  unfold valid at h
  have ht := congrArg (fun t : ℕ => t.testBit i) (beq_iff_eq.mp h)
  rw [go] at ht
  simp only [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,Bool.or_eq_true,
    decide_eq_true_eq] at ht
  rcases ht with ((a|a)|a)|a
  · exact ⟨0,Fin.ext (by simpa [pick,eq_comm] using a)⟩
  · exact ⟨1,Fin.ext (by simpa [pick,eq_comm] using a)⟩
  · exact ⟨2,Fin.ext (by simpa [pick,eq_comm] using a)⟩
  · exact ⟨3,Fin.ext (by simpa [pick,eq_comm] using a)⟩

def decode (s : ℕ) : Finset (Four × Four) := univ.filter fun x =>
  s.testBit (4*x.2.val+x.1.val) = true

@[simp] lemma mem_decode (s : ℕ) (x y : Four) :
    (x,y) ∈ decode s ↔ s.testBit (4*y.val+x.val) = true := by simp [decode]

theorem decode_or (s t : ℕ) : decode (s ||| t) = decode s ∪ decode t := by
  ext ⟨x,y⟩
  simp [Nat.testBit_or]

@[local simp] lemma bit15_0 : Nat.testBit 15 0 = true := by decide
@[local simp] lemma bit15_1 : Nat.testBit 15 1 = true := by decide
@[local simp] lemma bit15_2 : Nat.testBit 15 2 = true := by decide
@[local simp] lemma bit15_3 : Nat.testBit 15 3 = true := by decide
@[local simp] lemma bit15_4 : Nat.testBit 15 4 = false := by decide
@[local simp] lemma bit15_5 : Nat.testBit 15 5 = false := by decide
@[local simp] lemma bit15_6 : Nat.testBit 15 6 = false := by decide
@[local simp] lemma bit15_7 : Nat.testBit 15 7 = false := by decide
@[local simp] lemma bit15_8 : Nat.testBit 15 8 = false := by decide
@[local simp] lemma bit15_9 : Nat.testBit 15 9 = false := by decide
@[local simp] lemma bit15_10 : Nat.testBit 15 10 = false := by decide
@[local simp] lemma bit15_11 : Nat.testBit 15 11 = false := by decide
@[local simp] lemma bit15_12 : Nat.testBit 15 12 = false := by decide
@[local simp] lemma bit15_13 : Nat.testBit 15 13 = false := by decide
@[local simp] lemma bit15_14 : Nat.testBit 15 14 = false := by decide
@[local simp] lemma bit15_15 : Nat.testBit 15 15 = false := by decide
@[local simp] lemma bit4369_0 : Nat.testBit 4369 0 = true := by decide
@[local simp] lemma bit4369_1 : Nat.testBit 4369 1 = false := by decide
@[local simp] lemma bit4369_2 : Nat.testBit 4369 2 = false := by decide
@[local simp] lemma bit4369_3 : Nat.testBit 4369 3 = false := by decide
@[local simp] lemma bit4369_4 : Nat.testBit 4369 4 = true := by decide
@[local simp] lemma bit4369_5 : Nat.testBit 4369 5 = false := by decide
@[local simp] lemma bit4369_6 : Nat.testBit 4369 6 = false := by decide
@[local simp] lemma bit4369_7 : Nat.testBit 4369 7 = false := by decide
@[local simp] lemma bit4369_8 : Nat.testBit 4369 8 = true := by decide
@[local simp] lemma bit4369_9 : Nat.testBit 4369 9 = false := by decide
@[local simp] lemma bit4369_10 : Nat.testBit 4369 10 = false := by decide
@[local simp] lemma bit4369_11 : Nat.testBit 4369 11 = false := by decide
@[local simp] lemma bit4369_12 : Nat.testBit 4369 12 = true := by decide
@[local simp] lemma bit4369_13 : Nat.testBit 4369 13 = false := by decide
@[local simp] lemma bit4369_14 : Nat.testBit 4369 14 = false := by decide
@[local simp] lemma bit4369_15 : Nat.testBit 4369 15 = false := by decide
lemma shift_cols (s p : ℕ) (x y : Four) :
    (shuffle s p 15 4).testBit (4*y.val+x.val) =
      s.testBit (4*(pick p y).val+x.val) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [shuffle,pick,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight]

lemma shift_rows (s p : ℕ) (x y : Four) :
    (shuffle s p 4369 1).testBit (4*y.val+x.val) =
      s.testBit (4*y.val+(pick p x).val) := by
  fin_cases x <;> fin_cases y <;>
    norm_num [shuffle,pick,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Nat.add_comm]


theorem relabel_mem (s p : ℕ) (e : valid p = true)
    (d : valid (p / 256) = true) (x y : Four) :
    (x,y) ∈ decode (relabel s p) ↔ (pick p x,pick (p/256) y) ∈ decode s := by
  simp only [mem_decode,relabel,e,d,Bool.and_self,ite_true,shift_cols,shift_rows]

end Coupling

/-! ## 8. The contradiction from the contracted coupling -/

/-! A negative answer to the finite k-alternating coupling question at k=3.
    Only cylinder constraints are used. -/
namespace Coupling
open Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {Z : Type} [DecidableEq Z] [Fintype Z]
  {F : Finset (Four × Col Z) → ℝ}

def small (F : Finset (Four × Col Z) → ℝ) (s : ℕ) := contract F (decode s)

theorem Model.grid (h : Model F) : GridCertificate.Grid (small F) := by
  constructor
  · intro s p
    by_cases hp : (GridCertificate.valid p && GridCertificate.valid (p/256)) = true
    · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hp
      let u : Equiv.Perm Four := Equiv.ofBijective (pick p) (good_pick p a)
      let v : Equiv.Perm Four := Equiv.ofBijective (pick (p/256)) (good_pick _ b)
      have he : move u v (decode (GridCertificate.relabel s p)) = decode s := by
        apply Finset.ext
        rintro ⟨x,y⟩
        constructor
        · intro hx
          obtain ⟨⟨i,j⟩,hm,he⟩ := mem_map.mp hx
          change (pick p i,pick (p/256) j) = (x,y) at he
          rw [← he]
          exact (relabel_mem s p a b i j).mp hm
        · intro hx
          refine mem_map.mpr ⟨(u.symm x,v.symm y),?_,?_⟩
          · rw [relabel_mem s p a b]
            change (u (u.symm x),v (v.symm y)) ∈ decode s
            simpa using hx
          · exact Prod.ext (u.apply_symm_apply x) (v.apply_symm_apply y)
      have hh := h.contract_symm u v (decode (GridCertificate.relabel s p))
      rw [he] at hh
      exact hh.symm
    · simp only [GridCertificate.relabel,ite_eq_right hp]
  · intro s b c d
    have hh := h.contract_third (decode s) (decode b) (decode c) (decode d)
    simp only [cross,gain,small,decode_or,union_left_comm,union_comm] at hh ⊢
    linarith only [hh]

lemma rect_masks :
    decode 0 = univ ×ˢ (∅ : Finset Four) ∧
    decode 15 = univ ×ˢ ({0} : Finset Four) ∧
    decode 255 = univ ×ˢ ({0,1} : Finset Four) ∧
    decode 4095 = univ ×ˢ ({0,1,2} : Finset Four) ∧
    decode 65535 = univ ×ˢ (univ : Finset Four) ∧
    decode 1 = ({0} : Finset Four) ×ˢ ({0} : Finset Four) ∧
    decode 17 = ({0} : Finset Four) ×ˢ ({0,1} : Finset Four) ∧
    decode 3 = ({0,1} : Finset Four) ×ˢ ({0} : Finset Four) ∧
    decode 51 = ({0,1} : Finset Four) ×ˢ ({0,1} : Finset Four) ∧
    decode 7 = ({0,1,2} : Finset Four) ×ˢ ({0} : Finset Four) ∧
    decode 119 = ({0,1,2} : Finset Four) ×ˢ ({0,1} : Finset Four) := by
  decide +kernel

theorem impossible (h : Model F) (hz : Fintype.card Z = 9996) : False := by
  have hs := GridCertificate.separation h.grid
  obtain ⟨z,a,b,c,d,j,k,l,m,n,o⟩ := rect_masks
  simp only [GridCertificate.lhs,GridCertificate.rhs,
    GridCertificate.value, small,z,a,b,c,d,j,k,l,m,n,o,h.contract_cols hz] at hs
  have h1 := (h.contract_bounds hz {0}).1
  have h2 := (h.contract_bounds hz {0,1}).2
  have h3 := (h.contract_bounds hz {0,1,2}).2
  norm_num [cap,poly,Four] at hs h1 h2 h3
  linarith only [hs,h1,h2,h3]

/-- Explicit pair of 3-alternating functions with no 3-alternating coupling.
The second ground set has four distinguished points and 9996 other points. -/
theorem counterexample :
    Alt (cap 4 : Finset Four → ℝ) ∧
    Alt (cap 10000 : Finset (Col (Fin 9996)) → ℝ) ∧
    ¬ ∃ H : Finset (Four × Col (Fin 9996)) → ℝ, Couples (cap 4) (cap 10000) H := by
  have hx : Fintype.card Four = 4 := Fintype.card_fin _
  have hz : Fintype.card (Fin 9996) = 9996 := Fintype.card_fin _
  refine ⟨cap_alt hx (by decide),cap_alt (col_card hz) (by decide),?_⟩
  rintro ⟨H,hH⟩
  exact impossible (averaged hx (col_card hz) hH) hz

end
end Coupling

/-! ## 9. The eight terms of the published definition and the final statement -/

namespace Coupling
open Finset
noncomputable section

variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

/-- The order-three instance of (k-ALT), expanded over the eight subsets.
    The four sets may overlap, coincide or be empty. -/
def ThreeAlternating (f : Finset X → ℝ) : Prop :=
  f ∅ = 0 ∧ (∀ A, 0 ≤ f A) ∧ ∀ A B C D,
  f A - f (A ∪ B) - f (A ∪ C) - f (A ∪ D) +
  f (A ∪ B ∪ C) + f (A ∪ B ∪ D) + f (A ∪ C ∪ D) - f (A ∪ B ∪ C ∪ D) ≤ 0

omit [Fintype X] in
theorem order_three_iff (f : Finset X → ℝ) : ThreeAlternating f ↔ Alt f := by
  have eq (A B C D : Finset X) :
      f A - f (A ∪ B) - f (A ∪ C) - f (A ∪ D) +
      f (A ∪ B ∪ C) + f (A ∪ B ∪ D) + f (A ∪ C ∪ D) - f (A ∪ B ∪ C ∪ D) =
      cross f (A ∪ D) B C - cross f A B C := by
    simp only [cross,gain,union_left_comm,union_comm]
    ring
  constructor
  · rintro ⟨h0,_,h⟩
    have th (A B C D : Finset X) : cross f (A ∪ D) B C ≤ cross f A B C := by
      rw [← sub_nonpos,← eq]
      exact h A B C D
    have sub (A B C : Finset X) : 0 ≤ cross f A B C := by
      have ht := th A B C C
      rw [show cross f (A ∪ C) B C = 0 by simp [cross]] at ht
      exact ht
    refine ⟨h0, fun A B => ?_, sub, th⟩
    simpa [cross,gain,union_assoc] using sub A B B
  · intro h
    refine ⟨h.zero,fun A => ?_,fun A B C D => ?_⟩
    · simpa [h.zero] using h.mono (empty_subset A)
    · rw [eq]
      exact sub_nonpos.mpr (h.third A B C D)

/-- A counterexample with precisely the two cylinder conditions in the
    question. The candidate joint function is allowed arbitrary real values. -/
theorem no_three_alternating_coupling :
    ∃ (f : Finset (Fin 4) → ℝ) (g : Finset (Fin 4 ⊕ Fin 9996) → ℝ),
      ThreeAlternating f ∧ ThreeAlternating g ∧
      ¬ ∃ H : Finset (Fin 4 × (Fin 4 ⊕ Fin 9996)) → ℝ,
        ThreeAlternating H ∧
        (∀ A, H (A ×ˢ univ) = f A * g univ) ∧
        (∀ B, H (univ ×ˢ B) = f univ * g B) := by
  obtain ⟨hf,hg,hn⟩ := counterexample
  refine ⟨cap 4,cap 10000,(order_three_iff _).mpr hf,(order_three_iff _).mpr hg,?_⟩
  rintro ⟨H,hH,ha,hb⟩
  exact hn ⟨H,(order_three_iff _).mp hH,ha,hb⟩

end
end Coupling

#print axioms Coupling.no_three_alternating_coupling

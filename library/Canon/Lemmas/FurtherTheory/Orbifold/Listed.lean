/-
Graded matrices as lists of weighted indices.
-/
import Canon.Lemmas.FurtherTheory.Orbifold.DegreeMat
import Mathlib.Algebra.CharP.Basic

/-!
# Computing with graded matrices

A graded matrix over a ring of positive characteristic can be given by a list of pairs of an index
and a natural number for every row.  Composites and tensor products are again such matrices, so an
equation between composites is left to computation.

* `FurtherTheory.DegreeMat.IsListed`: a matrix is given by lists.
* `FurtherTheory.DegreeMat.eq_of_isListed`: matrices with the same sums of weights are equal.
-/

namespace FurtherTheory.DegreeMat

open CategoryTheory MonoidalCategory SLnSkein TensorCat

variable {G R : Type} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}
  {X Y Z X' Y' : DegreeMat b}

section Lists

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]

/-- The sum of the weights of an index in a list. -/
def coef : List (ι × ℕ) → ι → ℕ
  | [], _ => 0
  | p :: L, c => (if p.1 = c then p.2 else 0) + coef L c

/-- Two lists have the same sums of weights modulo `m`. -/
def agree (m : ℕ) (L M : List (ι × ℕ)) : Bool :=
  (L ++ M).all fun p => coef L p.1 % m == coef M p.1 % m

theorem coef_append (L M : List (ι × ℕ)) (c : ι) : coef (L ++ M) c = coef L c + coef M c := by
  induction L with
  | nil => simp [coef]
  | cons p L ih => simp [coef, ih, add_assoc]

theorem coef_eq_zero {L : List (ι × ℕ)} {c : ι} (h : ∀ p ∈ L, p.1 ≠ c) : coef L c = 0 := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [coef, if_neg (h p (by simp)), ih fun q hq => h q (by simp [hq])]

theorem modEq_of_agree {m : ℕ} {L M : List (ι × ℕ)} (h : agree m L M = true) (c : ι) :
    coef L c ≡ coef M c [MOD m] := by
  rw [agree, List.all_eq_true] at h
  by_cases hc : ∃ p ∈ L ++ M, p.1 = c
  · obtain ⟨p, hp, rfl⟩ := hc
    exact beq_iff_eq.1 (h p hp)
  · push Not at hc
    rw [coef_eq_zero fun p hp => hc p (by simp [hp]), coef_eq_zero fun p hp => hc p (by simp [hp])]

/-- The images of a weighted index. -/
def image (S : ι → List (κ × ℕ)) (p : ι × ℕ) : List (κ × ℕ) :=
  (S p.1).map fun q => (q.1, p.2 * q.2)

omit [DecidableEq ι] in
theorem coef_image (S : ι → List (κ × ℕ)) (p : ι × ℕ) (c : κ) :
    coef (image S p) c = p.2 * coef (S p.1) c := by
  rw [image]
  induction S p.1 with
  | nil => simp [coef]
  | cons q L ih => simp only [List.map_cons, coef, ih, mul_add, mul_ite, mul_zero]

end Lists

/-- The rows of a matrix are given by lists of weighted indices. -/
def IsListed (f : X ⟶ Y) (L : X.ι → List (Y.ι × ℕ)) : Prop :=
  ∀ a c, toMat f a c = (coef (L a) c : R)

theorem IsListed.comp {f : X ⟶ Y} {g : Y ⟶ Z} {L M} (hf : IsListed f L) (hg : IsListed g M) :
    IsListed (f ≫ g) fun a => (L a).flatMap (image M) := fun a c => by
  rw [toMat_comp, RMat.comp_apply]
  simp only [hf a, fun j => hg j c]
  induction L a with
  | nil => simp [coef]
  | cons p L ih =>
    simp only [coef, List.flatMap_cons, coef_append, coef_image, Nat.cast_add, Nat.cast_mul,
      add_mul,
      Finset.sum_add_distrib, ih]
    simp

theorem coef_map_left {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (w : ι) (L : List (κ × ℕ))
    (q : ι × κ) : coef (L.map fun r => ((w, r.1), r.2)) q = if w = q.1 then coef L q.2 else 0 := by
  induction L with
  | nil => simp [coef]
  | cons r L ih =>
    simp only [List.map_cons, coef, ih, Prod.ext_iff]
    split_ifs <;> simp_all

theorem coef_map_right {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (w : κ) (L : List (ι × ℕ))
    (q : ι × κ) : coef (L.map fun r => ((r.1, w), r.2)) q = if w = q.2 then coef L q.1 else 0 := by
  induction L with
  | nil => simp [coef]
  | cons r L ih =>
    simp only [List.map_cons, coef, ih, Prod.ext_iff]
    split_ifs <;> simp_all

theorem IsListed.whiskerLeft (W : DegreeMat b) {g : X ⟶ Y} {M} (hg : IsListed g M) :
    IsListed (W ◁ g) fun p => (M p.2).map fun r => ((p.1, r.1), r.2) := fun p q => by
  rw [toMat_whiskerLeft, RMat.whiskerLeft_apply]
  refine Eq.trans ?_ (congrArg Nat.cast (coef_map_left p.1 (M p.2) q)).symm
  rw [hg]
  split_ifs <;> simp

theorem IsListed.whiskerRight {f : X ⟶ Y} {L} (hf : IsListed f L) (W : DegreeMat b) :
    IsListed (f ▷ W) fun p => (L p.1).map fun r => ((r.1, p.2), r.2) := fun p q => by
  rw [toMat_whiskerRight, RMat.whiskerRight_apply]
  refine Eq.trans ?_ (congrArg Nat.cast (coef_map_right p.2 (L p.1) q)).symm
  rw [hf]
  split_ifs <;> simp

theorem IsListed.smul {f : X ⟶ Y} {L} {c : R} (n : ℕ) (hc : c = n) (hf : IsListed f L) :
    IsListed (c • f) fun a => (L a).map fun q => (q.1, n * q.2) := fun a i => by
  rw [toMat_smul, RMat.smul_apply, hf, hc, ← Nat.cast_mul, ← coef_image L (a, n) i, image]

theorem isListed_wperm {f : X ⟶ Y} {e : X.ι → Y.ι} {w : X.ι → R} (hf : toMat f = wperm e w)
    (n : X.ι → ℕ) (hn : ∀ a, w a = n a) : IsListed f fun a => [(e a, n a)] := fun a c => by
  rw [hf, wperm, hn]
  simp [coef]

theorem isListed_perm {f : X ⟶ Y} (e : X.ι → Y.ι) (hf : toMat f = RMat.perm e) :
    IsListed f fun a => [(e a, 1)] :=
  isListed_wperm (hf.trans (perm_eq_wperm (X := X.mat) (Y := Y.mat) e)) (fun _ => 1)
    fun _ => Nat.cast_one.symm

theorem isListed_id (X : DegreeMat b) : IsListed (𝟙 X) fun a => [(a, 1)] :=
  isListed_perm (fun a => a) (RMat.perm_id _).symm

theorem isListed_associator_hom (X Y Z : DegreeMat b) : IsListed (α_ X Y Z).hom
    fun p : (X.ι × Y.ι) × Z.ι => [((p.1.1, p.1.2, p.2), 1)] :=
  isListed_perm _ rfl

theorem isListed_associator_inv (X Y Z : DegreeMat b) : IsListed (α_ X Y Z).inv
    fun p : X.ι × Y.ι × Z.ι => [(((p.1, p.2.1), p.2.2), 1)] :=
  isListed_perm _ rfl

theorem isListed_leftUnitor_hom (X : DegreeMat b) : IsListed (λ_ X).hom
    fun p : PUnit.{1} × X.ι => [(p.2, 1)] :=
  isListed_perm _ rfl

theorem isListed_leftUnitor_inv (X : DegreeMat b) : IsListed (λ_ X).inv
    fun a => [((PUnit.unit, a), 1)] :=
  isListed_perm _ rfl

theorem isListed_rightUnitor_hom (X : DegreeMat b) : IsListed (ρ_ X).hom
    fun p : X.ι × PUnit.{1} => [(p.1, 1)] :=
  isListed_perm _ rfl

theorem isListed_rightUnitor_inv (X : DegreeMat b) : IsListed (ρ_ X).inv
    fun a => [((a, PUnit.unit), 1)] :=
  isListed_perm _ rfl

/-- The graded matrix of a list for each row. -/
def ofList (L : X.ι → List (Y.ι × ℕ)) (h : ∀ a, ∀ p ∈ L a, X.deg a = Y.deg p.1) : X ⟶ Y :=
  ⟨fun a c => (coef (L a) c : R), fun a c hac => by
    change ((coef (L a) c : ℕ) : R) = 0
    rw [coef_eq_zero fun p hp e => hac ((h a p hp).trans (congrArg Y.deg e)), Nat.cast_zero]⟩

theorem isListed_ofList (L : X.ι → List (Y.ι × ℕ)) (h) : IsListed (ofList (b := b) L h) L :=
  fun _ _ => rfl

theorem coef_map_diag {ι : Type} [DecidableEq ι] (l : List ι) (q : ι × ι) :
    coef (l.map fun i => ((i, i), 1)) q = if q.1 = q.2 then l.count q.1 else 0 := by
  obtain ⟨x, y⟩ := q
  induction l with
  | nil => simp [coef]
  | cons i l ih =>
    simp only [List.map_cons, coef, ih, Prod.mk.injEq, List.count_cons, beq_iff_eq]
    by_cases h : x = y
    · subst h
      by_cases hi : i = x <;> simp [hi, add_comm]
    · rw [if_neg fun e => h (e.1.symm.trans e.2), if_neg h, if_neg h]

/-- The coevaluation is listed by an enumeration of the indices. -/
theorem isListed_coevaluation (X : DegreeMat b) (l : List X.ι) (hl : ∀ i, l.count i = 1) :
    IsListed (η_ X (Xᘁ : DegreeMat b)) fun _ => l.map fun i => ((i, i), 1) := fun a c => by
  rw [toMat_coevaluation]
  refine Eq.trans ?_ (congrArg Nat.cast (coef_map_diag l c)).symm
  rw [hl]
  split_ifs <;> simp

theorem isListed_evaluation (X : DegreeMat b) : IsListed (ε_ X (Xᘁ : DegreeMat b))
    fun p : X.ι × X.ι => if p.1 = p.2 then [(PUnit.unit, 1)] else [] := fun p c => by
  change (if p.1 = p.2 then (1 : R) else 0) =
    (coef (if p.1 = p.2 then [(PUnit.unit.{1}, 1)] else []) c : ℕ)
  obtain ⟨⟩ := c
  split_ifs <;> simp [coef]

theorem isListed_twist (X : DegreeMat b) (n : X.ι → ℕ)
    (hn : ∀ i, (b.quadratic (X.deg i) : R) = n i) :
    IsListed ((twist b).hom.app X) fun i => [(i, n i)] :=
  isListed_wperm (toMat_twistIso X) n hn

theorem isListed_braiding_hom (X Y : DegreeMat b) (n : X.ι → Y.ι → ℕ)
    (hn : ∀ i j, (b.toFun (X.deg i) (Y.deg j) : R) = n i j) :
    IsListed (β_ X Y).hom fun p : X.ι × Y.ι => [((p.2, p.1), n p.1 p.2)] :=
  isListed_wperm (toMat_braiding_hom X Y) (fun p => n p.1 p.2) fun p => hn p.1 p.2

theorem isListed_braiding_inv (X Y : DegreeMat b) (n : X.ι → Y.ι → ℕ)
    (hn : ∀ i j, (((b.toFun (X.deg i) (Y.deg j))⁻¹ : Rˣ) : R) = n i j) :
    IsListed (β_ X Y).inv fun p : Y.ι × X.ι => [((p.2, p.1), n p.2 p.1)] :=
  isListed_wperm (toMat_braiding_inv X Y) (fun p => n p.2 p.1) fun p => hn p.2 p.1

/-- Graded matrices are equal when the sums of the weights in their rows agree. -/
theorem eq_of_isListed (m : ℕ) [CharP R m] {f g : X ⟶ Y} {L M} (hf : IsListed f L)
    (hg : IsListed g M) (h : ∀ a, agree m (L a) (M a) = true) : f = g :=
  hom_ext (RMat.hom_ext fun a c => by
    rw [hf, hg, CharP.natCast_eq_natCast R m]
    exact modEq_of_agree (h a) c)

/-- Graded matrices differ when the sums of the weights of an entry do. -/
theorem ne_of_isListed (m : ℕ) [CharP R m] {f g : X ⟶ Y} {L M} (hf : IsListed f L)
    (hg : IsListed g M) (a : X.ι) (c : Y.ι) (h : coef (L a) c % m ≠ coef (M a) c % m) : f ≠ g := by
  rintro rfl
  exact h ((CharP.natCast_eq_natCast R m).1 ((hf a c).symm.trans (hg a c)))

end FurtherTheory.DegreeMat

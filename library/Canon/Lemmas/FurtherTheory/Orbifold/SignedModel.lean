/-
Matrices of multivalued maps with powers of the imaginary unit as weights.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.RelationModel
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Multivalued maps with fourth roots of unity as weights

A multivalued map of finite sets whose values carry powers of the imaginary unit as weights has a
matrix, too, and composites of such matrices are computed on the maps, as in
`DefectTQFT.RelationModel`.

* `FurtherTheory.SignedModel.signed`: the matrix of a weighted multivalued map.
* `FurtherTheory.SignedModel.eq_of_isSigned`: composites of the same map are equal.
-/

noncomputable section

namespace FurtherTheory.SignedModel

open CategoryTheory MonoidalCategory
open SLnSkein DefectTQFT.RelationModel

/-- The powers of the imaginary unit. -/
def quarter (e : ZMod 4) : ℂ := Complex.I ^ e.val

theorem quarter_zero : quarter 0 = 1 := by simp [quarter]

theorem quarter_add (e f : ZMod 4) : quarter (e + f) = quarter e * quarter f := by
  rw [quarter, quarter, quarter, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ Complex.I_pow_four]

section Coeff

variable {κ κ' : Type} [DecidableEq κ] [DecidableEq κ']

/-- The coefficient at `b` of the sum of the pairs `(y, e)`, each with the weight `i ^ e`. -/
def coeff (s : Multiset (κ × ZMod 4)) (b : κ) : ℂ :=
  (s.map fun p => if p.1 = b then quarter p.2 else 0).sum

theorem coeff_zero (b : κ) : coeff 0 b = 0 := rfl

theorem coeff_cons (p : κ × ZMod 4) (s : Multiset (κ × ZMod 4)) (b : κ) :
    coeff (p ::ₘ s) b = (if p.1 = b then quarter p.2 else 0) + coeff s b := by
  simp [coeff]

theorem coeff_add (s t : Multiset (κ × ZMod 4)) (b : κ) :
    coeff (s + t) b = coeff s b + coeff t b := by
  simp [coeff]

theorem coeff_map_add (e : ZMod 4) (s : Multiset (κ × ZMod 4)) (b : κ) :
    coeff (s.map fun q => (q.1, e + q.2)) b = quarter e * coeff s b := by
  induction s using Multiset.induction with
  | empty => simp [coeff_zero]
  | cons q s ih =>
    rw [Multiset.map_cons, coeff_cons, coeff_cons, ih, mul_add, mul_ite, mul_zero, quarter_add]

theorem coeff_map_prod (p : κ × ZMod 4) (s : Multiset (κ' × ZMod 4)) (b : κ) (b' : κ') :
    coeff (s.map fun q => ((p.1, q.1), p.2 + q.2)) (b, b') =
      (if p.1 = b then quarter p.2 else 0) * coeff s b' := by
  induction s using Multiset.induction with
  | empty => simp [coeff_zero]
  | cons q s ih =>
    rw [Multiset.map_cons, coeff_cons, coeff_cons, ih, mul_add]
    by_cases h : p.1 = b <;> by_cases h' : q.1 = b' <;> simp [h, h', quarter_add]

end Coeff

variable {X Y Z X' Y' : HMat}

/-- The matrix of a weighted multivalued map. -/
def signed (R : X.ι → Multiset (Y.ι × ZMod 4)) : X ⟶ Y := fun a b => coeff (R a) b

/-- `f` is the matrix of the weighted multivalued map `R`. -/
def IsSigned (f : X ⟶ Y) (R : X.ι → Multiset (Y.ι × ZMod 4)) : Prop :=
  f = signed R

theorem isSigned_signed (R : X.ι → Multiset (Y.ι × ZMod 4)) : IsSigned (signed R) R := rfl

/-- A multivalued map without weights. -/
theorem isSigned_of_isRel {f : X ⟶ Y} {R : X.ι → Multiset Y.ι} (h : IsRel f R) :
    IsSigned f fun a => (R a).map fun b => (b, 0) := by
  refine Eq.trans h ?_
  ext a b
  simp only [rel, signed]
  induction R a using Multiset.induction with
  | empty => simp [coeff_zero]
  | cons c s ih =>
    rw [Multiset.map_cons, coeff_cons, Multiset.count_cons, Nat.cast_add, ih, add_comm]
    simp [eq_comm, quarter_zero]

theorem IsSigned.comp {f : X ⟶ Y} {g : Y ⟶ Z} {R S} (hf : IsSigned f R) (hg : IsSigned g S) :
    IsSigned (f ≫ g) fun a => (R a).bind fun p => (S p.1).map fun q => (q.1, p.2 + q.2) := by
  refine (congrArg₂ (· ≫ ·) hf hg).trans ?_
  ext a c
  rw [RMat.comp_apply]
  simp only [signed]
  induction R a using Multiset.induction with
  | empty => simp [coeff_zero]
  | cons p s ih =>
    simp only [coeff_cons, Multiset.cons_bind, coeff_add, coeff_map_add, ← ih, add_mul,
      Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem IsSigned.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} {R S} (hf : IsSigned f R)
    (hg : IsSigned g S) :
    IsSigned (f ⊗ₘ g) fun a => (R a.1).bind fun p => (S a.2).map fun q =>
      ((p.1, q.1), p.2 + q.2) := by
  refine (congrArg₂ RMat.kron hf hg).trans ?_
  ext ⟨a, a'⟩ ⟨b, b'⟩
  show coeff (R a) b * coeff (S a') b' = coeff _ (b, b')
  simp only
  induction R a using Multiset.induction with
  | empty => simp [coeff_zero]
  | cons p s ih => rw [coeff_cons, add_mul, ih, Multiset.cons_bind, coeff_add, coeff_map_prod]

theorem isSigned_id (X : HMat) : IsSigned (𝟙 X) fun a => {(a, 0)} :=
  isSigned_of_isRel (isRel_id X)

theorem IsSigned.whiskerLeft (X : HMat) {g : X' ⟶ Y'} {S} (hg : IsSigned g S) :
    IsSigned (X ◁ g) fun a => (({(a.1, 0)} : Multiset (X.ι × ZMod 4))).bind fun p =>
      (S a.2).map fun q => ((p.1, q.1), p.2 + q.2) :=
  IsSigned.tensor (isSigned_id X) hg

theorem IsSigned.whiskerRight {f : X ⟶ Y} {R} (hf : IsSigned f R) (X' : HMat) :
    IsSigned (f ▷ X') fun a => (R a.1).bind fun p =>
      (({(a.2, 0)} : Multiset (X'.ι × ZMod 4))).map fun q => ((p.1, q.1), p.2 + q.2) :=
  IsSigned.tensor hf (isSigned_id X')

theorem IsSigned.smul {f : X ⟶ Y} {R} (c : ℂ) (n : ℕ) (hc : c = n) (hf : IsSigned f R) :
    IsSigned (c • f) fun a => n • R a := by
  refine (congrArg₂ (· • ·) hc hf).trans ?_
  ext a b
  show (n : ℂ) * coeff (R a) b = coeff (n • R a) b
  clear hc
  induction n with
  | zero => simp [coeff_zero]
  | succ n ih => rw [succ_nsmul, coeff_add, ← ih, Nat.cast_succ, add_mul, one_mul]

theorem eq_of_isSigned {f g : X ⟶ Y} {R S} (hf : IsSigned f R) (hg : IsSigned g S)
    (h : ∀ a, R a = S a) : f = g :=
  hf.trans ((congrArg signed (funext h)).trans hg.symm)

theorem ne_of_isSigned {f g : X ⟶ Y} {R S} {a : X.ι} {b : Y.ι} (hf : IsSigned f R)
    (hg : IsSigned g S) (hR : R a = {(b, 0)}) (hS : S a = {(b, 2)}) : f ≠ g := fun h => by
  have h1 : coeff (R a) b = coeff (S a) b :=
    congrFun (congrFun (hf.symm.trans (h.trans hg)) a) b
  have h2 : quarter 2 = -1 := Complex.I_sq
  rw [hR, hS] at h1
  simp only [coeff, Multiset.map_singleton, Multiset.sum_singleton, if_true, quarter_zero, h2] at h1
  exact absurd (congrArg Complex.re h1) (by norm_num)

end FurtherTheory.SignedModel

end

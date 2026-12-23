/-
The Euler–Poincaré principle for cochain complexes of vector spaces.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Euler–Poincaré principle for cochain complexes of vector spaces

The homology of a cochain complex of finite-dimensional vector spaces is finite-dimensional, is
zero where the complex is, and when all but finitely many chain objects are zero its alternating
sum of dimensions is that of the complex.

## Main results

* `CochainComplex.finrank_homology_add`: the dimension of one homology.
* `CochainComplex.finsum_negOnePow_finrank_homology`: the Euler–Poincaré principle.
-/

open CategoryTheory

namespace CochainComplex

variable {k : Type} [Field k] (K : CochainComplex (ModuleCat.{0} k) ℤ)
  [∀ i, Module.Finite k (K.X i)]

/-- The homology in degree `i` as a quotient of the cycles. -/
noncomputable def homologyEquivQuotient (i : ℤ) :
    K.homology i ≃ₗ[k] LinearMap.ker (K.d i (i + 1)).hom ⧸
      LinearMap.range (K.sc' (i - 1) i (i + 1)).moduleCatToCycles :=
  ((K.homologyIsoSc' (i - 1) i (i + 1) (by simp) (by simp)) ≪≫
    (K.sc' (i - 1) i (i + 1)).moduleCatHomologyIso).toLinearEquiv

/-- The dimensions of the homology and of the two images add up to that of the chain object. -/
theorem finrank_homology_add (i : ℤ) :
    Module.finrank k (K.homology i) + Module.finrank k (LinearMap.range (K.d i (i + 1)).hom) +
        Module.finrank k (LinearMap.range (K.d (i - 1) i).hom) = Module.finrank k (K.X i) := by
  set S := K.sc' (i - 1) i (i + 1)
  have : Module.Finite k S.X₂ := inferInstanceAs (Module.Finite k (K.X i))
  have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h2 := LinearMap.finrank_range_add_finrank_ker (K.d i (i + 1)).hom
  have h3 : Module.finrank k (LinearMap.range S.moduleCatToCycles) =
      Module.finrank k (LinearMap.range (K.d (i - 1) i).hom) := by
    have e : LinearMap.range (K.d (i - 1) i).hom =
        (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype := by
      rw [← LinearMap.range_comp]
      rfl
    rw [e]
    exact (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _).finrank_eq
  have h0 : Module.finrank k (K.homology i) = Module.finrank k
      (LinearMap.ker (K.d i (i + 1)).hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    (K.homologyEquivQuotient i).finrank_eq
  rw [h0, ← h2, ← h3]
  have h1' : Module.finrank k (LinearMap.ker (K.d i (i + 1)).hom ⧸
      LinearMap.range S.moduleCatToCycles) +
      Module.finrank k (LinearMap.range S.moduleCatToCycles) =
      Module.finrank k (LinearMap.ker (K.d i (i + 1)).hom) := h1
  omega

omit [∀ i, Module.Finite k (K.X i)] in
/-- There is no homology where the chain object is zero. -/
theorem subsingleton_homology (i : ℤ) [Subsingleton (K.X i)] : Subsingleton (K.homology i) :=
  have : Subsingleton (LinearMap.ker (K.d i (i + 1)).hom) := inferInstance
  have : Subsingleton (LinearMap.ker (K.d i (i + 1)).hom ⧸
      LinearMap.range (K.sc' (i - 1) i (i + 1)).moduleCatToCycles) :=
    (Submodule.Quotient.mk_surjective _).subsingleton
  (K.homologyEquivQuotient i).toEquiv.subsingleton

/-- **The Euler–Poincaré principle.**  When all but finitely many chain objects are zero, the
alternating sum of the dimensions of the homology is that of the chain objects. -/
theorem finsum_negOnePow_finrank_homology
    (h : {i : ℤ | Nontrivial (K.X i)}.Finite) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (K.homology i) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (K.X i) := by
  have hzero : ∀ i, i ∉ {i : ℤ | Nontrivial (K.X i)} → Module.finrank k (K.X i) = 0 := fun i hi =>
    (Module.finrank_eq_zero_iff_of_free k _).2 (not_nontrivial_iff_subsingleton.1 hi)
  set r : ℤ → ℤ := fun i => (i.negOnePow : ℤ) *
    Module.finrank k (LinearMap.range (K.d i (i + 1)).hom) with hr
  have hrs : (Function.support r).Finite := h.subset fun i hi => by
    by_contra hn
    have := K.finrank_homology_add i
    rw [hzero i hn] at this
    exact hi (by simp only [hr, mul_eq_zero, Int.natCast_eq_zero]; omega)
  have hhs : (Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * Module.finrank k (K.homology i)).Finite := h.subset fun i hi => by
    by_contra hn
    have := K.finrank_homology_add i
    rw [hzero i hn] at this
    exact hi (by simp only [mul_eq_zero, Int.natCast_eq_zero]; omega)
  have hrs' : (Function.support fun i => r (i - 1)).Finite :=
    (hrs.image fun i => i + 1).subset fun i hi => ⟨i - 1, hi, by ring⟩
  have key : ∀ i : ℤ, (i.negOnePow : ℤ) * Module.finrank k (K.X i) =
      (i.negOnePow : ℤ) * Module.finrank k (K.homology i) + (r i - r (i - 1)) := fun i => by
    have h' : ((i - 1).negOnePow : ℤ) = -(i.negOnePow : ℤ) := by
      rw [Int.negOnePow_sub, Int.negOnePow_one, mul_neg_one, Units.val_neg]
    have := K.finrank_homology_add i
    have he : ∀ j, j = i → Module.finrank k (LinearMap.range (K.d (i - 1) j).hom) =
        Module.finrank k (LinearMap.range (K.d (i - 1) i).hom) := by
      rintro j rfl
      rfl
    simp only [hr, h']
    rw [← this, he (i - 1 + 1) (sub_add_cancel i 1)]
    push_cast
    ring
  rw [finsum_congr key, finsum_add_distrib hhs ((hrs.union hrs').subset (Function.support_sub r _)),
    finsum_sub_distrib hrs hrs', ← finsum_comp_equiv (Equiv.subRight (1 : ℤ)) (f := r)]
  simp

end CochainComplex

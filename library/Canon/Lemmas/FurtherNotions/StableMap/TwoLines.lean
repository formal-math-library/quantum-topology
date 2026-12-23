import Canon.Lemmas.FurtherNotions.StableMap.SquareRoot
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Analysis.Complex.Basic

/-!
# Two disjoint lines

The curve `w² = g²` consists of the lines `w = g` and `w = -g`. They are disjoint if `g` has no
zeros.

## Main definitions

* `FurtherNotions.StableMap.restrictLine`: the restriction of functions to one of the lines.
* `FurtherNotions.StableMap.linesHom`: the restriction of functions to the two lines.
* `FurtherNotions.StableMap.linesMap`: the two lines as a map to the curve.

## Main results

* `FurtherNotions.StableMap.isIso_linesMap`: it is an isomorphism if the lines are disjoint.
-/

open CategoryTheory AlgebraicGeometry Limits
open scoped QuadraticAlgebra

noncomputable section

namespace FurtherNotions.StableMap

variable {P : Type} [CommRing P] [Algebra ℂ P] {g b : P} (hb : g ^ 2 = b)

/-- The restriction of functions to the line `w = g`. -/
def restrictLine : SqrtAlgebra P b →ₐ[ℂ] P := SqrtAlgebra.lift (AlgHom.id ℂ P) g hb

/-- A function of the coordinate alone has the same restriction to both lines. -/
theorem restrictLine_algebraMap (p : P) : restrictLine hb (algebraMap P _ p) = p :=
  SqrtAlgebra.lift_algebraMap _ _ _ p

/-- The restriction of functions to the two lines `w = g` and `w = -g`. -/
def linesHom : SqrtAlgebra P b →ₐ[ℂ] P × P :=
  (restrictLine hb).prod (restrictLine ((neg_sq g).trans hb))

/-- The lines are disjoint if `g` is invertible. -/
theorem bijective_linesHom (hg : IsUnit g) : Function.Bijective (linesHom hb) := by
  obtain ⟨h, hgh⟩ := hg.exists_right_inv
  have h2 : algebraMap ℂ P 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℂ P) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hz => ?_, fun p => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hz
    change z.re + z.im * g = 0 at h₁
    change z.re + z.im * -g = 0 at h₂
    refine QuadraticAlgebra.ext ?_ ?_
    · change z.re = 0
      linear_combination algebraMap ℂ P 2⁻¹ * h₁ + algebraMap ℂ P 2⁻¹ * h₂ - z.re * h2
    · change z.im = 0
      linear_combination algebraMap ℂ P 2⁻¹ * h * h₁ - algebraMap ℂ P 2⁻¹ * h * h₂ -
        z.im * g * h * h2 - z.im * hgh
  · refine ⟨⟨algebraMap ℂ P 2⁻¹ * (p.1 + p.2), algebraMap ℂ P 2⁻¹ * h * (p.1 - p.2)⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · change algebraMap ℂ P 2⁻¹ * (p.1 + p.2) + algebraMap ℂ P 2⁻¹ * h * (p.1 - p.2) * g = p.1
      linear_combination p.1 * h2 + algebraMap ℂ P 2⁻¹ * (p.1 - p.2) * hgh
    · change algebraMap ℂ P 2⁻¹ * (p.1 + p.2) + algebraMap ℂ P 2⁻¹ * h * (p.1 - p.2) * -g = p.2
      linear_combination p.2 * h2 - algebraMap ℂ P 2⁻¹ * (p.1 - p.2) * hgh

/-- The two lines `w = g` and `w = -g` as a map to the curve. -/
def linesMap : Spec (.of P) ⨿ Spec (.of P) ⟶ Spec (.of (SqrtAlgebra P b)) :=
  coprodSpec P P ≫ Spec.map (CommRingCat.ofHom (linesHom hb).toRingHom)

/-- The first of the two lines. -/
@[reassoc]
theorem inl_linesMap : coprod.inl ≫ linesMap hb =
    Spec.map (CommRingCat.ofHom (restrictLine hb).toRingHom) := by
  rw [linesMap, coprodSpec_inl_assoc, ← Spec.map_comp]
  rfl

/-- The second of the two lines. -/
@[reassoc]
theorem inr_linesMap : coprod.inr ≫ linesMap hb =
    Spec.map (CommRingCat.ofHom (restrictLine ((neg_sq g).trans hb)).toRingHom) := by
  rw [linesMap, coprodSpec_inr_assoc, ← Spec.map_comp]
  rfl

/-- If the lines are disjoint, they are the whole curve. -/
theorem isIso_linesMap (hg : IsUnit g) : IsIso (linesMap hb) := by
  have : IsIso (CommRingCat.ofHom (linesHom hb).toRingHom) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_linesHom hb hg)
  rw [linesMap]
  infer_instance

end FurtherNotions.StableMap

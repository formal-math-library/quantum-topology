import Canon.Lemmas.FurtherNotions.EllipticCurve.Group

/-!
# Multiplication by two on an elliptic curve

## Main results

* `FurtherNotions.WeierstrassScheme.zeroSection_double`: multiplication by two keeps the zero section.
* `FurtherNotions.WeierstrassScheme.not_isPullback_double_cubic`: on `y² = x³ - x` it is not cartesian.
-/

open CategoryTheory hiding Projective
open Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

universe u

noncomputable section

namespace FurtherNotions.WeierstrassScheme

section Double

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] (W : Projective R)
  [W.IsElliptic]

/-- Multiplication by two on an elliptic curve over a reduced noetherian ring. -/
def double : curve W ⟶ curve W := lift (𝟙 _) (𝟙 _) ≫ add W

variable {W}

theorem toPoint_double {K : Type u} [Field K] [Algebra R K] (a : specOver R K ⟶ curve W) :
    toPoint (a ≫ double W) = toPoint a + toPoint a := by
  rw [double, ← Category.assoc, toPoint_add, Category.assoc, Category.assoc, lift_fst, lift_snd,
    Category.comp_id]

theorem zeroSection_double : zeroSection W ≫ double W = zeroSection W := by
  have : IsReduced (𝟙_ (Over (Spec (.of R)))).left := inferInstanceAs (IsReduced (Spec (.of R)))
  refine hom_ext_of_toPoint W fun K _ _ t => ?_
  rw [← Category.assoc, toPoint_double, toPoint_zeroSection, add_zero]

/-- If an elliptic curve has a point of order two, then multiplication by two is not cartesian. -/
theorem not_isPullback_double {K : Type u} [Field K] [Algebra R K] {P : (W⁄K).Point} (hP : P ≠ 0)
    (h : P + P = 0) :
    ¬ IsPullback (double W).left (structureMap W) (structureMap W) (𝟙 (Spec (.of R))) := by
  intro hpb
  have : IsIso ((Over.forget _).map (double W)) := hpb.isIso_fst_of_isIso
  have : IsIso (double W) := isIso_of_reflects_iso (double W) (Over.forget _)
  obtain ⟨a, ha⟩ := toPoint_surjective P
  obtain ⟨b, hb⟩ := toPoint_surjective (W := W) (0 : (W⁄K).Point)
  refine hP (ha.symm.trans ((congrArg toPoint ((cancel_mono (double W)).1
    (toPoint_injective ?_))).trans hb))
  rw [toPoint_double, toPoint_double, ha, hb, h, add_zero]

end Double

section Example

/-- The elliptic curve `y² = x³ - x` over the rational numbers. -/
def cubic : Projective ℚ := ⟨0, 0, 0, -1, 0⟩

instance : cubic.IsElliptic :=
  ⟨by simp [cubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]⟩

/-- Multiplication by two on `y² = x³ - x` is an endomorphism that is not cartesian. -/
theorem not_isPullback_double_cubic : ¬ IsPullback (double cubic).left (structureMap cubic)
    (structureMap cubic) (𝟙 (Spec (.of ℚ))) := by
  have h : (cubic⁄ℚ).Equation ![0, 0, 1] := by
    simp [equation_algebra_iff, cubic]
  have hP : (cubic⁄ℚ).NonsingularLift ⟦![0, 0, 1]⟧ :=
    nonsingular_of_equation _ h fun h => one_ne_zero (congrFun h 2)
  have hneg : -(⟨hP⟩ : (cubic⁄ℚ).Point) = ⟨hP⟩ := by
    ext1
    rw [Projective.Point.neg_point, Projective.negMap_eq]
    simp [Projective.neg, Projective.negY, cubic]
  refine not_isPullback_double (K := ℚ) (P := ⟨hP⟩) (Projective.Point.mk_ne_zero hP) ?_
  nth_rw 1 [← hneg]
  exact neg_add_cancel _

end Example

end FurtherNotions.WeierstrassScheme

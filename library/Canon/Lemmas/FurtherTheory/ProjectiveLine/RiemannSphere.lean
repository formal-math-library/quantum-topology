import Canon.Lemmas.StatementNotions.ChernForm.LinePoints
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The complex points of the projective line are the Riemann sphere

The quotient of the homogeneous coordinates, with the point at infinity where the denominator
vanishes, is a homeomorphism of the complex points of the projective line with the one-point
compactification of the plane.

## Main definitions

* `StatementNotions.lineSphere`: the homeomorphism.
-/

open AlgebraicGeometry CategoryTheory Filter Topology
open StatementNotions.SchemePoints (pointsIn t2Space_analyticPoints)

noncomputable section

namespace StatementNotions

/-- The coordinate of the point of a chart with a given coordinate. -/
theorem lineCoord_lineHomeomorph_symm (i : Fin 2) (t : ℂ) :
    lineCoord i ((lineHomeomorph i).symm t).1 = t := by
  rw [← lineHomeomorph_apply, Homeomorph.apply_symm_apply]

/-- Points of the two charts with inverse coordinates agree. -/
theorem lineHomeomorph_one_symm_inv {t : ℂ} (ht : t ≠ 0) :
    ((lineHomeomorph 1).symm t⁻¹).1 = ((lineHomeomorph 0).symm t).1 := by
  have h0 := lineCoord_lineHomeomorph_symm 0 t
  have h1 := (mem_lineChart_succ_iff 0 ((lineHomeomorph 0).symm t).2).2 (h0.symm ▸ ht)
  have h2 : lineHomeomorph 1 ⟨_, h1⟩ = t⁻¹ := by
    rw [lineHomeomorph_apply]
    exact (lineCoord_succ 0 ((lineHomeomorph 0).symm t).2 h1).trans (congrArg _ h0)
  rw [← h2, Homeomorph.symm_apply_apply]

/-- The point of the projective line with a given quotient of the homogeneous coordinates. -/
def ofSphere (p : OnePoint ℂ) : LinePoints :=
  p.elim ((lineHomeomorph 1).symm 0).1 fun t => ((lineHomeomorph 0).symm t).1

theorem continuous_ofSphere : Continuous ofSphere := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  induction p using OnePoint.rec with
  | infty =>
    rw [OnePoint.continuousAt_infty', coclosedCompact_eq_cocompact,
      ← Metric.cobounded_eq_cocompact]
    have h : Tendsto (fun t : ℂ => ((lineHomeomorph 1).symm t⁻¹).1) (Bornology.cobounded ℂ)
        (𝓝 ((lineHomeomorph 1).symm 0).1) :=
      ((continuous_subtype_val.comp (lineHomeomorph 1).symm.continuous).tendsto 0).comp
        tendsto_inv₀_cobounded
    exact h.congr' ((Bornology.eventually_ne_cobounded 0).mono fun _ => lineHomeomorph_one_symm_inv)
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact (continuous_subtype_val.comp (lineHomeomorph 0).symm.continuous).continuousAt

theorem bijective_ofSphere : Function.Bijective ofSphere := by
  have hinf : ((lineHomeomorph 1).symm 0).1 ∉ pointsIn (X := projectiveLine ℂ) (lineChart 0) :=
    fun h => (mem_lineChart_succ_iff 1 ((lineHomeomorph 1).symm 0).2).1 h
      (lineCoord_lineHomeomorph_symm 1 0)
  have hfin : ∀ t, ofSphere (t : ℂ) ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0) :=
    fun t => ((lineHomeomorph 0).symm t).2
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => rfl
      | coe t => exact absurd (hfin t) (h ▸ hinf)
    | coe s =>
      induction q using OnePoint.rec with
      | infty => exact absurd (hfin s) (h ▸ hinf)
      | coe t => exact congrArg _ ((lineHomeomorph 0).symm.injective (Subtype.ext h))
  · by_cases h0 : p ∈ pointsIn (X := projectiveLine ℂ) (lineChart 0)
    · exact ⟨(lineHomeomorph 0 ⟨p, h0⟩ : ℂ),
        congrArg Subtype.val ((lineHomeomorph 0).symm_apply_apply ⟨p, h0⟩)⟩
    · have h1 := (mem_lineChart_zero_or_one p).resolve_left h0
      have h2 : lineCoord 1 p = 0 := by
        by_contra h
        exact h0 ((mem_lineChart_succ_iff 1 h1).2 h)
      refine ⟨OnePoint.infty, ?_⟩
      change ((lineHomeomorph 1).symm 0).1 = p
      rw [← h2, ← lineHomeomorph_apply 1 ⟨p, h1⟩, Homeomorph.symm_apply_apply]

/-- The complex points of the projective line are the Riemann sphere. -/
def lineSphere : OnePoint ℂ ≃ₜ LinePoints :=
  haveI : T2Space LinePoints := t2Space_analyticPoints (X := projectiveLine ℂ)
  continuous_ofSphere.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ bijective_ofSphere)

/-- The sphere's number `t` is the point of the first chart with coordinate `t`. -/
theorem lineSphere_coe (t : ℂ) : lineSphere t = ((lineHomeomorph 0).symm t).1 := rfl

end StatementNotions

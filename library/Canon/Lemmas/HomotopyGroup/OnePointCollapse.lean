import Canon.Lemmas.FurtherTheory.StolzTeichner.CubeToSphere
import Canon.Lemmas.HomotopyGroup.BasedMapCube

/-!
# Collapse loops onto one-point compactifications

The one-point compactification of a real normed space of dimension `k ≥ 1` is the cube `I^k` with
its boundary collapsed.  The collapse can be chosen so that the reflection of the cube at its
centre is the reflection `v ↦ -v`.

## Main results

* `GenLoop.exists_isCollapse_onePoint`.
-/

open OnePoint Module
open scoped unitInterval Topology.Homotopy

namespace FurtherTheory.StableConjugation

theorem circleCoord_symm_eq_coe_iff (t : I) (a : ℝ) :
    SymmetricSpectrum.circleCoord.1 (σ t) =
        ((fun _ => a : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) ↔
      SymmetricSpectrum.circleCoord.1 t =
        ((fun _ => -a : Fin 1 → ℝ) : OnePoint (Fin 1 → ℝ)) := by
  have e (s : I) : (simplexPoint s).1 0 = s ∧ (simplexPoint s).1 1 = 1 - s := by
    constructor <;> simp [simplexPoint, stdSimplexHomeomorphUnitInterval, stdSimplexEquivIcc]
  have key (s : I) (b : ℝ) : (∃ h : 0 < (simplexPoint s).1 0 ∧ 0 < (simplexPoint s).1 1,
      stdSimplex.openHomeomorphReal ⟨simplexPoint s, h⟩ = b) ↔
        (0 < (s : ℝ) ∧ (s : ℝ) < 1) ∧ (s : ℝ) / (1 - s) - (1 - s) / s = b := by
    have h₁ (h) : stdSimplex.openHomeomorphReal ⟨simplexPoint s, h⟩ =
        (s : ℝ) / (1 - s) - (1 - s) / s := by
      show (simplexPoint s).1 0 / (simplexPoint s).1 1 -
        (simplexPoint s).1 1 / (simplexPoint s).1 0 = _
      rw [(e s).1, (e s).2]
    simp only [h₁, exists_prop, e, sub_pos]
  rw [circleCoord_eq_coe_iff, circleCoord_eq_coe_iff, key, key, unitInterval.coe_symm_eq,
    sub_sub_cancel]
  refine and_congr ⟨fun h => ⟨by linarith [h.2], by linarith [h.1]⟩,
    fun h => ⟨by linarith [h.2], by linarith [h.1]⟩⟩ ⟨fun h => ?_, fun h => ?_⟩ <;> linarith

theorem cubeToSphere_symm (d : ℕ) (t : Fin (d + 1) → I) :
    cubeToSphere d (fun i => σ (t i)) = OnePoint.map Neg.neg (cubeToSphere d t) := by
  have h (a : Fin (d + 1) → ℝ) : cubeToSphere d (fun i => σ (t i)) = a ↔
      cubeToSphere d t = ((-a : Fin (d + 1) → ℝ) : OnePoint (Fin (d + 1) → ℝ)) := by
    rw [cubeToSphere_eq_coe_iff, cubeToSphere_eq_coe_iff]
    exact forall_congr' fun i => circleCoord_symm_eq_coe_iff (t i) (a i)
  generalize hx : cubeToSphere d t = x at h ⊢
  induction x using OnePoint.rec with
  | infty =>
    generalize cubeToSphere d (fun i => σ (t i)) = y at h ⊢
    induction y using OnePoint.rec with
    | infty => rfl
    | coe a => exact absurd ((h a).1 rfl) (infty_ne_coe _)
  | coe a => exact (h (-a)).2 (by rw [neg_neg])

end FurtherTheory.StableConjugation

open FurtherTheory.StableConjugation in
/-- The one-point compactification of a space of dimension `k ≥ 1` is a collapsed cube. -/
theorem GenLoop.exists_isCollapse_onePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (h : finrank ℝ E = d + 1) :
    ∃ ℓ : Ω^ (Fin (d + 1)) (OnePoint E) ∞, IsCollapse ℓ ∧
      ∀ u, ℓ (fun i => σ (u i)) = OnePoint.map Neg.neg (ℓ u) := by
  let e : (Fin (d + 1) → ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [h])
  let f : OnePoint (Fin (d + 1) → ℝ) ≃ₜ OnePoint E := e.toHomeomorph.onePointCongr
  refine ⟨⟨(f : C(OnePoint (Fin (d + 1) → ℝ), OnePoint E)).comp (cubeToSphere d),
    fun u hu => congrArg f ((cubeToSphere_eq_infty_iff d u).2 hu)⟩, ⟨?_, fun u u' hu => ?_⟩,
    fun u => ?_⟩
  · exact f.surjective.comp (isQuotientMap_cubeToSphere d).surjective
  · exact (eq_or_mem_boundary (f.injective hu)).symm
  · refine (congrArg f (cubeToSphere_symm d u)).trans ?_
    show f (OnePoint.map Neg.neg (cubeToSphere d u)) = OnePoint.map Neg.neg (f (cubeToSphere d u))
    generalize cubeToSphere d u = x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (map_neg e a)

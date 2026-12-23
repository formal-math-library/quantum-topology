import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# Moving balls

In a connected open set of a 3-manifold one parametrised ball, or two disjoint ones, are carried
to any others with the same orientations by an isotopy with support in the set.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.exists_isIsotopicToIdIn_ball`
-/

open Set Metric Filter Function Topology Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus

/-- Space. -/
@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E3 F] [IsManifold (𝓡 3) ∞ F]
  {U : Set F}

omit [T2Space F] in
/-- An isotopy with compact support preserves an orientation after a composition. -/
private theorem preservesOrientationAt_comp_isotopic {o : Canon.ManifoldOrientation (𝓡 3) F}
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))} {e : E3 → F} {g : F → F}
    (he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e 0)
    (ho : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e 0)
    (hg : Canon.IsIsotopicToIdIn (𝓡 3) U g) :
    Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o (g ∘ e) 0 := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  exact (show Canon.PreservesOrientationAt o o g (e 0) from
    hg.isCompactlyIsotopicToId.isOrientationPreserving (o := o) (e 0)).comp ho
    (hg.contMDiff.mdifferentiableAt (by simp)) (he.contMDiffAt.mdifferentiableAt (by simp))

/-- **Moving a ball.** Two parametrised balls in a connected open set with the same orientation
are carried to one another by an isotopy inside the set. -/
theorem exists_isIsotopicToIdIn_ball (hU : IsOpen U) (hUc : IsPreconnected U)
    {o : Canon.ManifoldOrientation (𝓡 3) F} {p : Orientation ℝ E3 (Fin (finrank ℝ E3))}
    {e e' : E3 → F} (he : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e) (hei : Injective e)
    (heU : range e ⊆ U) (he' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e') (hei' : Injective e')
    (heU' : range e' ⊆ U)
    (ho : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e 0)
    (ho' : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e' 0)
    (R : ℝ) :
    ∃ g, Canon.IsIsotopicToIdIn (𝓡 3) U g ∧ ∀ u ∈ closedBall (0 : E3) R, g (e u) = e' u := by
  obtain ⟨g₁, hg₁, h0⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3) hU hUc
    (heU (mem_range_self 0)) (heU' (mem_range_self 0))
  obtain ⟨Φ, hΦ⟩ := hg₁.exists_diffeomorph
  have hd₁ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g₁ ∘ e) 0 :=
    IsLocalDiffeomorphAt.comp _ _ (he 0) (hΦ ▸ Φ.isLocalDiffeomorph (e 0))
  obtain ⟨g₂, hg₂, hgerm⟩ := Canon.exists_isIsotopicToIdIn_germ hd₁ (he' 0)
    (preservesOrientationAt_comp_isotopic (he 0) ho hg₁) ho' h0 hU
    (hg₁.mapsTo (heU (mem_range_self 0)))
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 hgerm
  set δ := ε / (|R| + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨L, hL, hLe⟩ := Canon.LocalDiffeotopy.mem_extendableMaps_of_det_pos
    (A := δ • ContinuousLinearMap.id ℝ E3) (by
      rw [show (δ • ContinuousLinearMap.id ℝ E3).toLinearMap = δ • LinearMap.id from rfl,
        LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos hδ _) R
  have hH := Canon.isIsotopicToIdIn_extendById_of_supported he hei heU hL
  have hH' := Canon.isIsotopicToIdIn_extendById_of_supported he' hei' heU' hL
  obtain ⟨G, hG, hGl, -⟩ := hH'.exists_inverse
  refine ⟨G ∘ (g₂ ∘ g₁) ∘ Canon.extendById e L, hG.comp ((hg₂.comp hg₁).comp hH), fun u hu => ?_⟩
  have hsmall : L u ∈ ball (0 : E3) ε := by
    rw [hLe u hu, mem_ball_zero_iff]
    show ‖δ • u‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hδ.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := mem_closedBall_zero_iff.1 hu
    exact mul_lt_mul_of_pos_left (by linarith [le_abs_self R]) hε
  have h1 : g₂ (g₁ (e (L u))) = e' (L u) := hb _ hsmall
  simp only [comp_apply, Canon.extendById_apply hei, h1]
  rw [show e' (L u) = Canon.extendById e' L (e' u) by rw [Canon.extendById_apply hei'], hGl]

end FurtherProofs.DInvariant.HandleCalculus

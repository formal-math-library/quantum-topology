/-
The complete hyperbolic structure on the complement of a smooth link.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.BranchedCover.FlatChartShrink
import Canon.Lemmas.Hyperbolic.LinkStructure.Complete
import Canon.Lemmas.Hyperbolic.OrientationCharacter
import Canon.Lemmas.Knot.HyperbolicLinkPieces
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.SmoothLink
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# The complete structure on the complement of a smooth link

A smooth link in a 3-manifold is locally the axis of the plane times a line.  So for a link in the
3-sphere the deformed structure with all parameters `0` is the complete one.

## Main results

* `Knot.Link.exists_chart_axis`
* `Hyperbolic.deformedLinkVolume_carrier_zero`, `deformedLinkVolume_borromeanRings_zero`
-/

open Set Topology Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace Knot.Link

/-- About each of its points a smooth link in a 3-manifold is the axis of a chart. -/
theorem exists_chart_axis {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    (L : Link (𝓡 3) M n) {y : M} (hy : y ∈ L.carrier) :
    ∃ φ : OpenPartialHomeomorph M (ℂ × ℝ), y ∈ φ.source ∧ φ.target = univ ∧
      ∀ x ∈ φ.source, x ∈ L.carrier ↔ (φ x).1 = 0 := by
  obtain ⟨Φ, hyΦ, hΦ⟩ := L.isProperSubmanifold_carrier.hasFlatChartAt_of_boundary_eq_empty
    TopManifold.boundary_eq_empty_of_chartedSpace hy
  let e : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ :=
    { toFun := fun v => (⟨v 1, v 2⟩, v 0)
      invFun := fun p => WithLp.toLp 2 ![p.2, p.1.re, p.1.im]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun p => by simp
      continuous_toFun := (Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous fun v : EuclideanSpace ℝ (Fin 3) => (v 1, v 2) by fun_prop)).prodMk
          (by fun_prop)
      continuous_invFun := by fun_prop }
  refine (Φ.trans e.toOpenPartialHomeomorph).exists_univ_of_straighten (fun x hx => ?_)
    (by simpa using hyΦ) hy
  have hx' : x ∈ Φ.source := by simpa using hx
  rw [TopManifold.mem_iff_of_image_source_inter_eq Φ hΦ hx']
  refine ⟨fun h => Complex.ext (h 1 le_rfl) (h 2 one_le_two), fun h i hi => ?_⟩
  fin_cases i
  · exact absurd hi (by simp)
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

end Knot.Link

namespace Hyperbolic

open Knot

/-- For a link in the 3-sphere with all parameters `0` the volume is the hyperbolic volume of the
complement. -/
theorem deformedLinkVolume_carrier_zero {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    deformedLinkVolume L.carrier (fun _ => 0) = Hyperbolic.volume ↥L.complement := by
  have : PathConnectedSpace ↥L.carrierᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_compl_carrier_sphere
  refine deformedLinkVolume_zero L.isClosed_carrier (fun y => L.exists_chart_axis) fun S => ?_
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let st := stereographic' 3 (L 0 0)
  have hsub : L.carrierᶜ ⊆ st.source := fun x hx => by
    rw [show st.source = {L 0 0}ᶜ from stereographic'_source _]
    exact fun h => hx (mem_iUnion.2 ⟨0, 0, (mem_singleton_iff.1 h).symm⟩)
  let c : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
  exact S.Γ_le_orientationPreserving_of_isOpenEmbedding (c.toHomeomorph.isOpenEmbedding.comp
    (st.isOpenEmbedding_restrict.comp (IsOpenEmbedding.inclusion hsub
      (L.isClosed_carrier.isOpen_compl.preimage continuous_subtype_val))))

/-- For the Borromean rings with all parameters `0` the volume is `16 Λ(π/4)`. -/
theorem deformedLinkVolume_borromeanRings_zero :
    deformedLinkVolume borromeanRings.carrier (fun _ => 0) =
      ENNReal.ofReal (16 * lobachevsky (π / 4)) :=
  (deformedLinkVolume_carrier_zero _).trans volume_complement_borromeanRings

end Hyperbolic

/-
Sections without zeros over the orbifold as unit sections of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddFrames

/-!
# Unit sections from sections over the orbifold

The imaginary quaternions are the vectors of the space.  So a section of imaginary quaternions over
the orbifold which has no zeros gives a unit section of the bifold bundle.

## Main result

* `exists_isUnitField`: an imaginary section without zeros gives a unit section.
-/

open scoped Topology Quaternion
open Set InstantonWeb GaugeAnalysis
open FarTopology.Excision FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official
  (imAction_apply quaternionTurn_eq quaternionTurn_spinValue_of_mul)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  {P : BifoldBundle A} {B : FrameOneForm A} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) (hB : P.IsConnection B)

/-- **An imaginary section without zeros** over the orbifold gives a unit section. -/
theorem exists_isUnitField {f : Bifold A → ℍ[ℝ]} {O : Set M} (hO : IsOpen O)
    (hf : ∀ p ∈ O, (quaternionBundle g ho hA hB).IsSmoothAt f p ∧ (f p).re = 0 ∧ f p ≠ 0) :
    ∃ c, IsUnitField P O c := by
  -- near each point the function gives a smooth section
  have h1 {p : M} (hp : p ∈ O) : ∃ γ, P.IsZeroForm γ ∧
      ∀ᶠ q in 𝓝 p, ∀ i x, A.chart i x = q → γ i x = ofSection P f i x := by
    obtain ⟨f', hf', h2⟩ := MetricBundle.exists_isSmooth_eventuallyEq (X := Bifold A)
      isClosed_singleton hO (singleton_subset_iff.2 hp) fun q hq => (hf q hq).1
    refine ⟨_, isZeroForm_ofSection g ho hA hB hf', ?_⟩
    filter_upwards [h2 p rfl] with q hq i x hx
    subst hx
    unfold ofSection
    split_ifs
    exacts [congrArg (fun v => star (turnChosen P i x) * skewOf v * turnChosen P i x) hq, rfl]
  set v : A.Index → Coord n → EuclideanSpace ℝ (Fin 3) := fun i x =>
    vecPart (spinValue (ofSection P f i x))
  have hv {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hxO : A.chart i x ∈ O) :
      v i x ≠ 0 := fun h => by
    obtain ⟨V, t, ht, hV, -, htc⟩ := exists_isFrameChange_toChosen P hx
    have ht' := ht.isRotation hV
    obtain ⟨γ, hγ, h2⟩ := h1 hxO
    have h3 : spinValue (ofSection P f i x) = 0 := by
      rw [← imQuaternion_vecPart (FlatModel.spin_re (ofSection P f i x))]
      exact (congrArg imQuaternionCLM h).trans (map_zero _)
    have h4 := quaternionTurn_spinValue_of_mul ht' (hγ.2.2.1 i x) (b := skewOf (f (A.chart i x)))
      (by
        rw [h2.self_of_nhds i x rfl, ofSection, if_pos hx, ← htc, ← mul_assoc, ← mul_assoc,
          FrameHolonomy.mul_star_of_isRotation ht', one_mul])
    rw [h2.self_of_nhds i x rfl, h3, map_zero, spinValue_skewOf,
      imQuaternion_vecPart (hf _ hxO).2.1] at h4
    exact (hf _ hxO).2.2 h4.symm
  refine ⟨fun i x => ‖v i x‖⁻¹ • v i x, fun hx hO => ?_, fun {i j x y} hx hy e hxO => ?_,
    fun i x hx => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv hx hO))]
  · obtain ⟨γ, hγ, h2⟩ := h1 hxO
    obtain ⟨U, ψ, hψ, hxU, rfl, -⟩ := exists_lift_regular hx hy.1 e
    have hT := P.isRotation i j x (ψ x) hx hy e
    have h3 := quaternionTurn_spinValue_of_mul hT (hγ.2.2.1 i x) (hγ.2.2.2 i j U ψ hψ x hxU hx.2)
    rw [h2.self_of_nhds i x rfl, h2.self_of_nhds j (ψ x) e.symm] at h3
    have h4 : P.transition i j x (ψ x) (v i x) = v j (ψ x) := imQuaternion_injective <| by
      rw [quaternionTurn_eq hT, FlatModel.spin_re, Quaternion.coe_zero, zero_add,
        imAction_apply] at h3
      exact h3.trans (imQuaternion_vecPart (FlatModel.spin_re _)).symm
    have h5 : ‖v j (ψ x)‖ = ‖v i x‖ := by
      rw [← h4]
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2 hT.1 _
    rw [map_smul, h4, h5]
  · obtain ⟨γ, hγ, h2⟩ := h1 hx.2
    have h3 : ContinuousWithinAt (v i) {x ∈ A.domain i | A.chart i x ∈ O} x := by
      refine (((vecPartCLM.comp spinCLM).continuous.continuousAt.comp_continuousWithinAt
        ((hγ.1 i).continuousOn x hx.1)).mono inter_subset_left).congr_of_eventuallyEq ?_
          (congrArg (fun a => vecPart (spinValue a)) (h2.self_of_nhds i x rfl).symm)
      filter_upwards [(((A.continuousOn_chart i) x hx.1).mono inter_subset_left).eventually h2]
        with y hy using congrArg (fun a => vecPart (spinValue a)) (hy i y rfl).symm
    exact (h3.norm.inv₀ (norm_ne_zero_iff.2 (hv hx.1 hx.2))).smul h3

end FurtherProofs.Orbifold.Official

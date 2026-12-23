/-
Instantons which have a slice in common.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Trajectories
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.InstantonTrajectory
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Trajectory

/-!
# Instantons with a common slice

Two instantons whose slices at some times are gauge equivalent are translates of each other, up to a
gauge transformation.  So they are regular together with the same terms.

## Main result

* `FurtherProofs.InstantonKnot.Official.isRegularWith_of_timeSlice`: the theorem.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {w : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {g : BifoldMetric A}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {B : FrameOneForm A}
  {hB : P.IsConnection B} {π : InstantonWeb.Perturbation A univ w}
  {L : SpinLift P (univ \ (∅ ∪ w))} {S : SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB)}

omit [ConnectedSpace M] in
/-- **Trajectories which agree at one time** are equal. -/
theorem eq_of_isTrajectory (hS : IsTermOf g ho hA π L hB S)
    {X Y X' Y' : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {a b : ℝ → M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsTrajectory X Y a) (hb : S.IsTrajectory X' Y' b) {t : ℝ} (h : a t = b t) : a = b := by
  have h1 := eq_of_isFlowLine_of_eq ho (isFlowLine_of_isTrajectory g ho hA hB hS ha)
    (isFlowLine_of_isTrajectory g ho hA hB hS hb) (t₀ := t) (by rw [h])
  funext s
  have h2 := add_left_cancel (congrFun h1 s)
  rw [← toForm_ofForm g ho hA P (ha.isFlowLine.isConnectionPath.isConnection s).2, h2,
    toForm_ofForm g ho hA P (hb.isFlowLine.isConnectionPath.isConnection s).2]

/-- **Instantons with a common slice** are regular together with the same terms. -/
theorem isRegularWith_of_timeSlice (hS : IsTermOf g ho hA π L hB S) (hr : S.IsRegular)
    {A' B' : ℝ × M → FurtherProofs.PropertyP.FormSpace} (hA' : S.IsInstanton A')
    (hB' : S.IsInstanton B') {t s : ℝ} {u : M → ℍ[ℝ]}
    (hu : u ∈ (quaternionBundle (I := 𝓡 3) g ho hA hB).gaugeGroup)
    (h : (quaternionBundle (I := 𝓡 3) g ho hA hB).gaugeTransform u (timeSlice A' t) =
      timeSlice B' s) {𝓢 : Set (SliceTerm (quaternionBundle (I := 𝓡 3) g ho hA hB))}
    (hD : S.IsRegularWith 𝓢 B') : S.IsRegularWith 𝓢 A' := by
  obtain ⟨X, Y, a, ha, v, hv, h1⟩ := hA'.exists_isTrajectory finrank_euclideanSpace_fin hr
  obtain ⟨X', Y', b, hb, w, hw, h2⟩ := hB'.exists_isTrajectory finrank_euclideanSpace_fin hr
  have h3 : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsGaugeEquivalent (timeSlice A' t) (a t) :=
    ⟨_, QuaternionBundle.slice_mem_gaugeGroup hv t, by
      rw [← timeSlice_gaugeTransform hv.1, h1]
      rfl⟩
  have h4 : (quaternionBundle (I := 𝓡 3) g ho hA hB).IsGaugeEquivalent (timeSlice B' s) (b s) :=
    ⟨_, QuaternionBundle.slice_mem_gaugeGroup hw s, by
      rw [← timeSlice_gaugeTransform hw.1, h2]
      rfl⟩
  obtain ⟨x, hx, h5⟩ := (h3.symm.trans ⟨u, hu, h⟩).trans h4
  have h6 := eq_of_isTrajectory hS (ha.gaugeTransform hx) (hb.comp_add (s - t)) (t := t)
    (h5.trans (by rw [add_sub_cancel]))
  rw [← SliceTerm.isRegularWith_gaugeTransform_iff hB'.isConnection hw, h2,
    ← SliceTerm.isRegularWith_comp_translate_iff (s - t)] at hD
  have h7 := ha.isFlowLine.isConnectionPath.isConnection_pathForm
  rwa [← SliceTerm.isRegularWith_gaugeTransform_iff hA'.isConnection hv, h1,
    ← SliceTerm.isRegularWith_gaugeTransform_iff h7 (u := fun p => x p.2)
      ⟨MetricBundle.IsSmooth.comp_snd hx.1, fun p => hx.2 p.2⟩,
    QuaternionBundle.gaugeTransform_pathForm hx, h6]

end FurtherProofs.InstantonKnot.Official

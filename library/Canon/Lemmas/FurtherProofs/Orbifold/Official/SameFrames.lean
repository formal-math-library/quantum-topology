/-
Models of two bundles over a bifold with the same frames.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.PartModels
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TurnedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RelativeModel

/-!
# Models with the same frames

A bifold with cylindrical ends is an orbifold with cylindrical ends after a change of the frames.
On the ends the frames are those of the slices, elsewhere they do not matter.  So two bundles which
are the same on the ends have models with the same frames.

## Main result

* `FurtherProofs.Orbifold.Official.BifoldEnds.Model.exists_isIdentification`
-/

open scoped Manifold Quaternion
open Set InstantonWeb

noncomputable section

namespace FurtherProofs.Orbifold.Official.BifoldEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [LindelofSpace W]
  [T2Space W] {R : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*} {g : BifoldMetric A}
  {P Q : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ} {D : BifoldEnds g P N ε ρ}
  {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)} {S : ∀ e, SliceTerm (N e).quaternions}
  {δ : ℝ} {hQ : ∀ e, IsPullBack Q (N e).bundle {t | ρ e < ε e * t} (D.index e)}

/-- On the ends the frames of two models are the same. -/
private theorem Model.agreesAt (m : (D.withBundle hQ).Model ho hA S δ) (m₀ : D.Model ho hA S δ)
    (e : κ) {x : Bifold A} (hx : x ∈ (m.ends.endAt e).map.target) :
    m₀.frame.AgreesAt m.frame id x := by
  have h1 (p : ℝ × (N e).Slice) (hp : 0 < ε e * p.1) :
      (m.ends.endAt e).map p = (m₀.ends.endAt e).map p :=
    (m.map_eq e p hp).trans (m₀.map_eq e p hp).symm
  have h2 := (m₀.ends.endAt e).isIdentification.toIsIdentification.symm.trans
    (m.ends.endAt e).isIdentification.toIsIdentification
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (m.ends.endAt e).map.source, (m.ends.endAt e).map p = x :=
    ⟨_, (m.ends.endAt e).map.map_target hx, (m.ends.endAt e).map.right_inv hx⟩
  have h3 := ((m.ends.endAt e).mem_source_map p).1 hp
  have h4 := ((m₀.ends.endAt e).mem_source_map p).2 h3
  have h5 : (m.ends.endAt e).map p ∈ (m₀.ends.endAt e).map.target :=
    h1 p h3 ▸ (m₀.ends.endAt e).map.map_source h4
  refine ⟨(m₀.ends.endAt e).map.symm.trans (m.ends.endAt e).map, ⟨h5, ?_⟩, ?_, h2⟩
  · show (m₀.ends.endAt e).map.symm ((m.ends.endAt e).map p) ∈ (m.ends.endAt e).map.source
    rwa [h1 p h3, (m₀.ends.endAt e).map.left_inv h4]
  · filter_upwards [(m₀.ends.endAt e).map.open_target.mem_nhds h5] with z hz
    exact (h1 _ (((m₀.ends.endAt e).mem_source_map _).1
      ((m₀.ends.endAt e).map.map_target hz))).trans ((m₀.ends.endAt e).map.right_inv hz)

/-- **The frames of a model** may be those of another one. -/
theorem Model.exists_isIdentification (m : (D.withBundle hQ).Model ho hA S δ)
    (m₀ : D.Model ho hA S δ) : ∃ m' : (D.withBundle hQ).Model ho hA S δ,
      m.AgreesOn m' isOpen_univ ∧ m'.frame.IsIdentification m₀.frame (.refl _) := by
  have h0 := isOpen_iUnion fun e => (m.ends.endAt e).map.open_target
  have h1 := m₀.isIsometry.trans (MetricFrame.IsIsometry.symm m.isIsometry)
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h1
  obtain ⟨B, hB, hm, h2, h3⟩ := h1.exists_regauge_of_agreesAt h0 fun x _ hx =>
    (mem_iUnion.1 hx).elim fun e he => m.agreesAt m₀ e he
  refine ⟨m.regauge hB hm (Q := fun _ => .refl ℝ ℍ[ℝ]) m.bundle.cover.measurable_turn
    (fun _ _ _ => rfl) h0 (fun x hx => ⟨h3 x hx, rfl⟩) fun e => subset_iUnion_of_subset e .rfl,
      ⟨?_, fun _ _ => rfl⟩, ?_⟩
  · have h4 := (m.bundle.isBundleMap_regauge hB hm (R := fun _ => .refl ℝ ℍ[ℝ])
      m.bundle.cover.measurable_turn fun _ _ _ => rfl).isCovered.symm
    exact MetricBundle.AgreesAlong.of_eqOn ⟨(MetricFrame.isIsometry_regauge hB hm).isPositive, h4⟩
      (fun _ _ => trivial) fun _ _ => rfl
  · exact h2.symm

end FurtherProofs.Orbifold.Official.BifoldEnds

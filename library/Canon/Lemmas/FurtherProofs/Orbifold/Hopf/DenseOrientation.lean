/-
Orientations which are given at the points of a dense set.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.SignDet

/-!
# Orientations on dense sets

Let the tangent spaces of a manifold be oriented at the points of a dense set.  If near each point
of the manifold these orientations are constant in the chart at this point, they are those of one
orientation of the manifold.

## Main results

* `Manifold.exists_carriesOrientation_to`, `Manifold.carriesOrientation_of_comp`: isomorphisms
  which carry orientations.
* `Manifold.Orientation.exists_of_dense`: the orientation of the manifold.
-/

open scoped Manifold Topology
open Set Function Module Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section Linear

variable {w w' w'' : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {L L' : E →L[ℝ] E}

/-- An isomorphism carries some orientation to a given one. -/
theorem exists_carriesOrientation_to (w' : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
    (hL : Bijective L) : ∃ w, CarriesOrientation w w' L := by
  classical
  obtain h | h := carriesOrientation_or_neg w' w' hL
  · exact ⟨w', h⟩
  · refine ⟨-w', ?_⟩
    rw [carriesOrientation_iff_sign_det w', ite_neg_eq_orientation] at h ⊢
    rw [neg_mul, ← h, neg_neg]

/-- The first one of two maps carries an orientation as the composite requires it. -/
theorem carriesOrientation_of_comp (h' : CarriesOrientation w' w'' L')
    (h : CarriesOrientation w w'' (L'.comp L)) : CarriesOrientation w w' L := by
  classical
  have h1 : LinearMap.det ((L'.comp L : E →L[ℝ] E) : E →ₗ[ℝ] E) =
    LinearMap.det (L' : E →ₗ[ℝ] E) * LinearMap.det (L : E →ₗ[ℝ] E) := LinearMap.det_comp _ _
  rw [carriesOrientation_iff_sign_det w] at h h' ⊢
  rw [h1, sign_mul, h'] at h
  revert h h'
  generalize SignType.sign (LinearMap.det (L' : E →ₗ[ℝ] E)) = a
  generalize SignType.sign (LinearMap.det (L : E →ₗ[ℝ] E)) = b
  split_ifs <;> revert a b <;> decide

end Linear

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]

/-- **Orientations of the tangent spaces at the points of a dense set** extend to the manifold if
they do so near each point. -/
theorem Orientation.exists_of_dense {R : Set N} (hR : Dense R)
    {θ : N → _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    (h : ∀ x, ∃ w, ∀ᶠ y in 𝓝 x, y ∈ R → CarriesOrientation w (θ y) (tangentCoordChange I x y y)) :
    ∃ o : Orientation I N, ∀ y ∈ R, o.toFun y = θ y := by
  have hs (x : N) : ∀ᶠ y in 𝓝 x, y ∈ (extChartAt I x).source := extChartAt_source_mem_nhds x
  choose w hw using h
  refine ⟨⟨w, fun x => ?_⟩, fun y hy => ?_⟩
  · filter_upwards [(hw x).eventually_nhds, hs x] with y hy hyx
    have hyx' : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
    let A : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hyx'
    refine ⟨A, fun v => rfl, (_root_.Orientation.eq_or_eq_neg (_root_.Orientation.map _ A (w y))
      (w x) (Fintype.card_fin _)).resolve_right fun h1 => ?_⟩
    have h2 : CarriesOrientation (w y) (-w x) (tangentCoordChange I y x y) :=
      ⟨A, fun v => rfl, (Orientation.reindex_finCongr_self _ _).trans h1⟩
    have h3 : ∀ᶠ z in 𝓝 y, CarriesOrientation (w y) (-w x) (tangentCoordChange I y x z) :=
      ((continuousOn_tangentCoordChange y x).continuousAt (inter_mem (hs y)
        ((isOpen_extChartAt_source x).mem_nhds hyx))).eventually h2.eventually
    obtain ⟨z, hz, h4, h5, h6, h7, h8⟩ := ((mem_closure_iff_frequently.1 (hR y)).and_eventually
      (h3.and (hy.and ((hw y).and ((hs y).and
        ((isOpen_extChartAt_source x).eventually_mem hyx)))))).exists
    refine CarriesOrientation.not_neg (carriesOrientation_of_comp (h5 hz) ?_) h4
    have h9 : (tangentCoordChange I x z z).comp (tangentCoordChange I y x z) =
        tangentCoordChange I y z z :=
      ContinuousLinearMap.ext fun v => tangentCoordChange_comp ⟨⟨h7, h8⟩, mem_extChartAt_source z⟩
    rw [h9]
    exact h6 hz
  · obtain ⟨A, hA, h1⟩ := (hw y).self_of_nhds hy
    obtain rfl : A = .refl ℝ E :=
      LinearEquiv.ext fun v => (hA v).trans (tangentCoordChange_self (mem_extChartAt_source y))
    rw [_root_.Orientation.map_refl] at h1
    exact (Orientation.reindex_finCongr_self _ _).symm.trans h1

end Manifold

/-
Maps of orbifolds which keep the orientation, from maps of the manifolds over them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap

/-!
# Orientations from a map of the manifolds

A local diffeomorphism of the manifolds over two orbifolds lies over a partial homeomorphism of the
orbifolds.  It need not carry chosen points to chosen points.  If it keeps the orientation of the
frames, then so does the map of the orbifolds.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_forall_det_pos`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- Moves from the chosen points keep the frame. -/
private theorem derivMatrix_move_base (T : MetricFrame I X n) (y : Cover I X) :
    T.cover.derivMatrix T.cover (move (base y)) (lift (proj y)) = 1 :=
  T.cover.eq_of_sum_smul_frame_eq (x := move (base y) (lift (proj y))) fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ _ _ i).symm.trans
      ((T.mfderiv_frame i (isMatched_base y)).trans (by simp [Matrix.one_apply]))

/-- **Maps of the manifolds which keep the orientation** lie over maps of the orbifolds which do
so. -/
theorem MetricFrame.isPositive_of_forall_det_pos {φ : Cover I' X' → Cover I X}
    (hφ : ∀ y, proj y ∈ j.source → IsLocalDiffeomorphAt I' I ∞ φ y ∧
      proj (φ y) = j (proj y) ∧ (φ y ∈ regular ↔ y ∈ regular) ∧
        0 < (T'.cover.derivMatrix T.cover φ y).det) : T'.IsPositive T j := by
  refine isPositive_of_dense (D := {x | (lift x : Cover I' X') ∈ regular}) ?_ fun x hx => ?_
  · rw [show (proj ⁻¹' {x | (lift x : Cover I' X') ∈ regular} : Set (Cover I' X')) = regular from
      Set.ext fun y => lift_mem_regular_iff]
    exact dense_regular
  have hs : IsOpen ((proj : Cover I' X' → X') ⁻¹' j.source) :=
    j.open_source.preimage continuous_proj
  have hxs : (lift x : Cover I' X') ∈ (proj : Cover I' X' → X') ⁻¹' j.source := by
    rwa [mem_preimage, proj_lift]
  obtain ⟨e, he⟩ := exists_isLift hx (hφ _ hxs).1 (by
    filter_upwards [hs.mem_nhds hxs] with y hy using ⟨(hφ y hy).2.1, (hφ y hy).2.2.1⟩)
  refine ⟨e, he, fun y hy hyr => ?_⟩
  have hr : y ∈ regular := lift_mem_regular_iff.1 hyr
  obtain ⟨h1, h2, -, h3⟩ := hφ y (he.proj_mem_source hy)
  have h4 : proj (φ y) = (proj (e y) : X) := h2.trans (he.proj_apply hy).symm
  set m := move (base (φ y))
  set m' := move (base (e y))
  set c : Cover I X := lift (proj (φ y))
  have hc : c ∈ m.source := lift_mem_source _
  have hc' : c ∈ m'.source := by
    rw [show c = lift (proj (e y)) from congrArg lift h4]
    exact lift_mem_source _
  have hm : m c = φ y := move_base _
  have hm' : m' c = e y := by
    rw [show c = lift (proj (e y)) from congrArg lift h4]
    exact move_base _
  have hφm : φ y ∈ m.target := hm ▸ m.map_source hc
  set ℓ : Cover I' X' → Cover I X := m.symm ∘ φ
  have hℓ : ℓ y = c := by
    show m.symm (φ y) = c
    rw [← hm, m.left_inv hc]
  have hφc : ContinuousAt φ y := h1.contMDiffAt.continuousAt
  have hℓc : ContMDiffAt I' I ∞ ℓ y := ((contMDiffOn_move_symm _).contMDiffAt
    (m.open_target.mem_nhds hφm)).comp y h1.contMDiffAt
  have h5 : m ∘ ℓ =ᶠ[𝓝 y] φ := by
    filter_upwards [hφc.eventually_mem (m.open_target.mem_nhds hφm)] with z hz using m.right_inv hz
  have h6 : m' ∘ ℓ =ᶠ[𝓝 y] e := by
    obtain ⟨W, hW, hyW, -, hinj⟩ := exists_injOn_proj ((he.mem_regular_iff hy).2 hr)
    have h7 : Tendsto (m' ∘ ℓ) (𝓝 y) (𝓝 (e y)) := by
      have h7 := (m'.continuousAt hc').tendsto
      rw [hm', ← hℓ] at h7
      exact h7.comp hℓc.continuousAt.tendsto
    have h8 := hℓc.continuousAt.tendsto
    rw [hℓ] at h8
    filter_upwards [h7.eventually (hW.mem_nhds hyW), (he.contMDiffAt hy).continuousAt.eventually_mem
      (hW.mem_nhds hyW), h8.eventually (m'.open_source.mem_nhds hc'), e.open_source.mem_nhds hy,
      h5, h8.eventually (m.open_source.mem_nhds hc)] with z h7 h8 h9 h10 h11 h12
    refine hinj h7 h8 ?_
    rw [he.proj_apply h10, ← (hφ z (he.proj_mem_source h10)).2.1, ← h11]
    exact (proj_move _ h9).trans (proj_move _ h12).symm
  have hd {a : OpenPartialHomeomorph (Cover I X) (Cover I X)} (ha : ContMDiffOn I I ∞ a a.source)
      (hca : c ∈ a.source) : MDifferentiableAt I I a (ℓ y) := by
    rw [hℓ]
    exact (ha.contMDiffAt (a.open_source.mem_nhds hca)).mdifferentiableAt (by simp)
  have h7 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T.cover) (T'' := T'.cover)
    (T' := T.cover) (hd (contMDiffOn_move _) hc) (hℓc.mdifferentiableAt (by simp))
  have h8 := InstantonKnot.MetricFrame.derivMatrix_comp (T := T.cover) (T'' := T'.cover)
    (T' := T.cover) (hd (contMDiffOn_move _) hc') (hℓc.mdifferentiableAt (by simp))
  have h9 : T.cover.derivMatrix T.cover m (ℓ y) = 1 := by
    rw [hℓ]
    exact derivMatrix_move_base T (φ y)
  have h10 : T.cover.derivMatrix T.cover m' (ℓ y) = 1 := by
    rw [hℓ, show c = lift (proj (e y)) from congrArg lift h4]
    exact derivMatrix_move_base T (e y)
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h5, h9] at h7
  rw [InstantonKnot.MetricFrame.derivMatrix_congr h6, h10] at h8
  rw [h8, ← h7]
  exact h3

end FurtherProofs.Orbifold

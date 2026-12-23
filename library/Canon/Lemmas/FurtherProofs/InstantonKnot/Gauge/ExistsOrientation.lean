/-
The orientation of a Riemannian manifold with frames.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Pull

/-!
# The orientation of the frames

The frames of a Riemannian manifold differ by rotations from smooth ones, so they are positive for
one orientation of the manifold.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_orientation`: the orientation.
* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.pull`: pulled back frames.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold Module

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- **The frames of a Riemannian manifold are positive** for one orientation. -/
theorem MetricFrame.exists_orientation (T : MetricFrame I M n) (hn : finrank ℝ E = n) :
    ∃ o : Manifold.Orientation I M, T.IsOriented o := by
  subst hn
  let b (k : T.Index) (x : M) (hx : x ∈ T.source k) :
      Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) := (T.isLocalFrameOn k).toBasisAt hx
  have hb (k : T.Index) (x : M) (hx : x ∈ T.source k) :
      ⇑(b k x hx) = fun i => ∑ j, T.turn k x i j • T.frame j x :=
    funext fun i => (T.isLocalFrameOn k).toBasisAt_coe hx i
  have hdet (k : T.Index) (x : M) : (T.turn k x).det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k x)).2
  let o (x : M) : _root_.Orientation ℝ (TangentSpace I x) (Fin (finrank ℝ E)) :=
    (b (T.index x) x (T.mem_source_index x)).orientation
  have ho (x : M) : frameSign (o x) (fun i => T.frame i x) = 1 := by
    have h1 := frameSign_sum_smul (R := (T.turn (T.index x) x)ᵀ)
      (frameSign_basis_of_eq (b := b _ x (T.mem_source_index x)) rfl)
      (by rw [Matrix.det_transpose, hdet]; exact one_pos)
    refine Eq.trans (congrArg _ (funext fun i => ?_)) h1
    rw [hb, ← sum_mul_smul, transpose_mul_of_mem (T.turn_mem _ x)]
    simp [Matrix.one_apply]
  have ho' (k : T.Index) (x : M) (hx : x ∈ T.source k) : (b k x hx).orientation = o x := by
    have h1 := frameSign_sum_smul (R := T.turn k x) (ho x) (by rw [hdet]; exact one_pos)
    obtain ⟨b', hb', hbo⟩ := exists_basis_of_frameSign_eq_one h1
    rw [← hbo]
    exact congrArg _ (DFunLike.coe_injective ((hb k x hx).trans hb'.symm))
  refine ⟨⟨o, fun x₀ => ?_⟩, rfl, ho⟩
  set k := T.index x₀
  have hk : x₀ ∈ T.source k := T.mem_source_index x₀
  let f (x : M) (i : Fin (finrank ℝ E)) : E :=
    tangentCoordChange I x x₀ x (∑ j, T.turn k x i j • T.frame j x)
  have hf : ContinuousAt f x₀ := continuousAt_pi.2 fun i =>
    ((FiberBundle.continuousAt_totalSpace (F := E) _).1
      ((T.isLocalFrameOn k).contMDiffAt (T.isOpen_source k) hk i).continuousAt).2
  have hf₀ : f x₀ = b k x₀ hk := by
    rw [hb]
    exact funext fun i => tangentCoordChange_self (mem_extChartAt_source x₀)
  let b₀ : Basis (Fin (finrank ℝ E)) ℝ E := b k x₀ hk
  have h1 : 0 < b₀.det (f x₀) := by
    rw [hf₀]
    exact one_pos.trans_eq b₀.det_self.symm
  filter_upwards [(chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀),
    (T.isOpen_source k).mem_nhds hk, ((continuous_basis_det b₀).continuousAt.comp hf).eventually
      (lt_mem_nhds h1)] with x hx hxk hdet
  refine ⟨tangentCoordChangeEquiv hx, fun v => rfl, ?_⟩
  rw [← ho' k x hxk, ← ho' k x₀ hk, ← Basis.orientation_map, eq_comm,
    Basis.orientation_eq_iff_det_pos]
  have h2 : ⇑((b k x hxk).map (tangentCoordChangeEquiv hx)) = f x := funext fun i => by
    rw [Basis.map_apply, hb]
    rfl
  rw [h2]
  exact hdet

/-- The frames which are pulled back along a map that preserves orientations. -/
theorem MetricFrame.IsOriented.pull {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [CompleteSpace E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {T : MetricFrame I M n}
    {o : Manifold.Orientation I M} (hT : T.IsOriented o) {j : N → M}
    (hj : IsLocalDiffeomorph I' I ∞ j) {o' : Manifold.Orientation I' N} (h : o'.Preserves o j)
    (hn : finrank ℝ E' = n) : (T.pull hj).IsOriented o' := by
  obtain ⟨rfl, hT⟩ := hT
  refine ⟨hn, fun x => ?_⟩
  refine (frameSign_mfderiv_of_preservesAt (h x) hn.symm _).symm.trans (Eq.trans ?_ (hT (j x)))
  exact congrArg _ (funext fun i => T.mfderiv_frame_pull hj _ x)

end FurtherProofs.InstantonKnot

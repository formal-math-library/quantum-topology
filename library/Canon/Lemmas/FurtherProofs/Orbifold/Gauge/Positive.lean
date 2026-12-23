/-
Partial homeomorphisms of orbifolds which keep the orientation of the frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Positive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification

/-!
# Orientations of orbifolds

A partial homeomorphism of orbifolds which lifts to partial diffeomorphisms of the manifolds over
them keeps the orientation if the lifts do so.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.IsIsometry`: isometries.
* `FurtherProofs.Orbifold.MetricFrame.IsPositive`: the condition on the orientations.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_det_pos`: the matrices at the chosen points
  are enough.
* `FurtherProofs.Orbifold.MetricFrame.IsPositive.trans`,
  `FurtherProofs.Orbifold.MetricFrame.IsPositive.symm`: composites and inverses.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A partial diffeomorphism of manifolds which keeps the orientation at a point does so near it. -/
private theorem exists_isPositive_restrOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {T' : InstantonKnot.MetricFrame I' N n}
    {j : OpenPartialHomeomorph N M} (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {x : N} (hx : x ∈ j.source)
    (h : 0 < (T'.derivMatrix T j x).det) :
    ∃ s, ∃ hs : IsOpen s, x ∈ s ∧ T'.IsPositive T (j.restrOpen s hs) := by
  set k := T.index (j x)
  set m := T'.index x
  set O := j.target ∩ j.symm ⁻¹' T'.source m ∩ T.source k
  have hO : IsOpen O :=
    (j.isOpen_inter_preimage_symm (T'.isOpen_source m)).inter (T.isOpen_source k)
  have h1 {y : N} (hy : y ∈ j.source) (hyO : j y ∈ O) :
      (T'.pushMatrix T j k m (j y)).det = (T'.derivMatrix T j y).det := by
    rw [InstantonKnot.MetricFrame.pushMatrix_eq m hyO.2 fun i =>
      (InstantonKnot.push_apply (T'.frame i) hy).trans
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T' T j y i), Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose, (Matrix.mem_specialOrthogonalGroup_iff.1 (T'.turn_mem m _)).2,
      (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem k _)).2, one_mul, mul_one]
  have h2 : ContinuousOn (fun y => (T'.pushMatrix T j k m y).det) O := by
    simp only [Matrix.det_apply]
    exact continuousOn_finsetSum _ fun σ _ => (continuousOn_finsetProd _ fun i _ =>
      (InstantonKnot.MetricFrame.contMDiffOn_pushMatrix hj hj' k m _ _).continuousOn).const_smul _
  have hxO : j x ∈ O := ⟨⟨j.map_source hx, by
    rw [mem_preimage, j.left_inv hx]
    exact T'.mem_source_index x⟩, T.mem_source_index _⟩
  have h3 := h2.isOpen_inter_preimage hO (isOpen_Ioi (a := (0 : ℝ)))
  refine ⟨j.source ∩ j ⁻¹' (O ∩ (fun y => (T'.pushMatrix T j k m y).det) ⁻¹' Ioi 0),
    j.isOpen_inter_preimage h3, ⟨hx, hxO, h.trans_eq (h1 hx hxO).symm⟩,
    hj.mono inter_subset_left, hj'.mono inter_subset_left, fun y hy => ⟨T'.derivMatrix T j y, ?_,
      InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T' T j y⟩⟩
  exact lt_of_lt_of_eq hy.2.2.2 (h1 hy.1 hy.2.2.1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {j : OpenPartialHomeomorph X' X}
  {i : OpenPartialHomeomorph X'' X'} {x : X'} {e : OpenPartialHomeomorph (Cover I' X') (Cover I X)}

namespace MetricFrame

/-- A partial homeomorphism which lifts to isometries of the manifolds. -/
def IsIsometry (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (j : OpenPartialHomeomorph X' X) : Prop :=
  ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧ T'.cover.IsIsometry T.cover e

/-- A partial homeomorphism which lifts to partial diffeomorphisms that keep the orientation of the
frames. -/
def IsPositive (T' : MetricFrame I' X' n) (T : MetricFrame I X n)
    (j : OpenPartialHomeomorph X' X) : Prop :=
  ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧ T'.cover.IsPositive T.cover e

theorem IsIsometry.isPositive (h : T'.IsIsometry T j) : T'.IsPositive T j :=
  fun x hx => (h x hx).imp fun _ he => ⟨he.1, he.2.isPositive⟩

/-- **The orientation is kept** if it is kept at the chosen points. -/
theorem isPositive_of_det_pos (h : ∀ x ∈ j.source, ∃ e, OrbifoldSpace.IsLift j x e ∧
    0 < (T'.cover.derivMatrix T.cover e (lift x)).det) : T'.IsPositive T j := fun x hx => by
  obtain ⟨e, he, h1⟩ := h x hx
  obtain ⟨s, hs, hxs, h2⟩ :=
    exists_isPositive_restrOpen he.contMDiffOn he.contMDiffOn_symm he.lift_mem_source h1
  exact ⟨_, he.restr hs hxs, h2⟩

theorem IsIdentification.isPositive (h : T'.IsIdentification T j) : T'.IsPositive T j :=
  isPositive_of_det_pos fun x hx => by
    obtain ⟨e, he⟩ := h x hx
    refine ⟨e, he.toIsLift, ?_⟩
    have h1 : T'.cover.derivMatrix T.cover e (lift x) = 1 :=
      T.cover.eq_of_sum_smul_frame_eq (x := e (lift x)) fun i =>
        (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum _ _ e _ i).symm.trans
          ((he.mfderiv_frame i he.lift_mem_source (mem_insert _ _)).trans
            (by simp [Matrix.one_apply]))
    simp [h1]

namespace IsPositive

theorem trans (h : T''.IsPositive T' i) (h' : T'.IsPositive T j) : T''.IsPositive T (i.trans j) :=
  fun x hx => by
    obtain ⟨d, hd, h1⟩ := h x hx.1
    obtain ⟨e, he, h2⟩ := h' (i x) hx.2
    exact ⟨_, hd.trans he, h1.trans h2⟩

theorem symm (h : T'.IsPositive T j) : T.IsPositive T' j.symm := fun y hy => by
  obtain ⟨e, he, h1⟩ := h (j.symm y) (j.map_target hy)
  have h2 := he.symm
  rw [j.right_inv hy] at h2
  exact ⟨_, h2, h1.symm⟩

/-- Only the map near each point matters. -/
theorem of_forall (h : ∀ x ∈ j.source, ∃ j' : OpenPartialHomeomorph X' X,
    x ∈ j'.source ∧ j' =ᶠ[𝓝 x] j ∧ T'.IsPositive T j') : T'.IsPositive T j := fun x hx => by
  obtain ⟨j', hx', h1, h2⟩ := h x hx
  obtain ⟨e, he, h3⟩ := h2 x hx'
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 ((j.open_source.eventually_mem hx).and h1)
  have hs : IsOpen ((proj : Cover I' X' → X') ⁻¹' U) := hUo.preimage continuous_proj
  exact ⟨_, (he.restr hs (by rwa [mem_preimage, proj_lift])).congr fun y hy =>
    ⟨(hU _ hy.2).1, (hU _ hy.2).2.symm⟩, h3.restrOpen hs⟩

theorem of_eqOnSource (h : T'.IsPositive T j) {j' : OpenPartialHomeomorph X' X} (hj : j' ≈ j) :
    T'.IsPositive T j' :=
  .of_forall fun x hx => ⟨j, hj.source_eq ▸ hx, by
    filter_upwards [j'.open_source.mem_nhds hx] with y hy using (hj.eqOn hy).symm, h⟩

theorem restrOpen (h : T'.IsPositive T j) {s : Set X'} (hs : IsOpen s) :
    T'.IsPositive T (j.restrOpen s hs) :=
  .of_forall fun _ hx => ⟨j, hx.1, .rfl, h⟩

end IsPositive

end MetricFrame

end FurtherProofs.Orbifold

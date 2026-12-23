/-
Maps of oriented orbifolds over maps of manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Oriented
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.DenseMap

/-!
# Maps of oriented orbifolds over maps of manifolds

Two orbifolds are mapped to manifolds, such that their frames are positive for the orientations of
the manifolds at the regular points.  Then local diffeomorphisms of the orbifolds over maps of the
manifolds which keep the orientation do so as well.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.isPositive_of_map`: orbifolds over manifolds.
* `FurtherProofs.Orbifold.MetricFrame.IsPositiveOver.isPositive`: manifolds with a surface of cone
  angle `π`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Maps over a map of oriented manifolds** keep the orientation. -/
theorem MetricFrame.isPositive_of_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X']
    [OrbifoldSpace I' X'] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M]
    [ChartedSpace K M] [IsManifold J ∞ M] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {K' : Type*} [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M'] {n : ℕ} {T : MetricFrame I X n}
    {S : InstantonKnot.MetricFrame J M n} {T' : MetricFrame I' X' n}
    {S' : InstantonKnot.MetricFrame J' M' n} {r : X → M} {r' : X' → M'}
    (hr : MDifferentiable I J (r ∘ proj : Cover I X → M))
    (hr' : MDifferentiable I' J' (r' ∘ proj : Cover I' X' → M'))
    (hT : ∀ y ∈ regular, 0 < (T.cover.derivMatrix S (r ∘ proj) y).det)
    (hT' : ∀ y ∈ regular, 0 < (T'.cover.derivMatrix S' (r' ∘ proj) y).det)
    {j : OpenPartialHomeomorph X X'} {g : OpenPartialHomeomorph M M'} (hg : S.IsPositive S' g)
    (hj : ∀ x ∈ j.source, r x ∈ g.source ∧ g (r x) = r' (j x))
    (h : ∀ x ∈ j.source, OrbifoldSpace.IsLocalDiffeomorphAt I I' j x) : T.IsPositive T' j := by
  refine isPositive_of_dense (D := {x | (lift x : Cover I X) ∈ regular}) ?_ fun x hx => ?_
  · rw [show (proj ⁻¹' {x | (lift x : Cover I X) ∈ regular} : Set (Cover I X)) = regular from
      Set.ext fun y => lift_mem_regular_iff]
    exact dense_regular
  obtain ⟨i, e, he, hi⟩ := h x hx
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 (inter_mem hi (j.open_source.mem_nhds hx))
  have he' := (he.restrOpen hWo hxW).of_eqOn (j := j) (fun y hy => (hW hy.2).2)
    fun y hy => (hW hy.2).1.symm
  refine ⟨_, he', fun y hy hyr => ?_⟩
  have hr₀ : y ∈ regular := lift_mem_regular_iff.1 hyr
  have hpy := hj _ (he'.proj_mem_source hy)
  obtain ⟨B, hB, hB'⟩ := hg.exists_matrix (r (proj y)) hpy.1
  have h1 : S.derivMatrix S' g (r (proj y)) = B := S'.eq_of_sum_smul_frame_eq fun i =>
    (InstantonKnot.MetricFrame.mfderiv_frame_eq_sum S S' g (r (proj y)) i).symm.trans (hB' i)
  have h2 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S') (T'' := T.cover) (T' := S)
    (f := (r ∘ proj : Cover I X → M)) ((hg.contMDiffOn.contMDiffAt
      (g.open_source.mem_nhds hpy.1)).mdifferentiableAt (by simp)) (hr y)
  have h3 := InstantonKnot.MetricFrame.derivMatrix_comp (T := S') (T'' := T.cover) (T' := T'.cover)
    (hr' _) ((he'.contMDiffAt hy).mdifferentiableAt (by simp))
  have h4 : g ∘ r ∘ proj =ᶠ[𝓝 y] (r' ∘ proj) ∘ e.restrOpen _ (hWo.preimage continuous_proj) := by
    filter_upwards [(OpenPartialHomeomorph.open_source _).mem_nhds hy] with z hz
    exact (hj _ (he'.proj_mem_source hz)).2.trans (congrArg r' (he'.proj_apply hz).symm)
  have h4 := congrArg Matrix.det (h2.symm.trans
    ((InstantonKnot.MetricFrame.derivMatrix_congr h4).trans h3))
  rw [Matrix.det_mul, Matrix.det_mul] at h4
  refine pos_of_mul_pos_left (h4 ▸ mul_pos (hT y hr₀) ?_)
    (hT' _ ((he'.mem_regular_iff hy).2 hr₀)).le
  exact h1 ▸ hB

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M}
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M'] [T2Space M']
  [SigmaCompactSpace M'] {D' : ConeStructure J' M'} {n : ℕ}

/-- **Maps of oriented manifolds** which lift to the orbifolds keep the orientation of the
frames. -/
theorem MetricFrame.IsPositiveOver.isPositive {T : MetricFrame 𝓘(ℝ, F) (ConeManifold D) n}
    {S : InstantonKnot.MetricFrame J M n} {T' : MetricFrame 𝓘(ℝ, F') (ConeManifold D') n}
    {S' : InstantonKnot.MetricFrame J' M' n} (hT : T.IsPositiveOver S) (hT' : T'.IsPositiveOver S')
    {j : OpenPartialHomeomorph M M'} (hj : S.IsPositive S' j)
    (h : ∀ x ∈ j.source, OrbifoldSpace.IsLocalDiffeomorphAt (X := ConeManifold D)
      (Y := ConeManifold D') 𝓘(ℝ, F) 𝓘(ℝ, F') j x) :
    T.IsPositive T' (show OpenPartialHomeomorph (ConeManifold D) (ConeManifold D') from j) :=
  isPositive_of_map (M := M) (M' := M') (X := ConeManifold D) (X' := ConeManifold D')
    (r := (id : M → M)) (r' := (id : M' → M'))
    ((ConeManifold.contMDiff_proj (D := D)).mdifferentiable (by simp))
    ((ConeManifold.contMDiff_proj (D := D')).mdifferentiable (by simp)) hT hT' hj
      (fun _ hx => ⟨hx, rfl⟩) h

end FurtherProofs.Orbifold

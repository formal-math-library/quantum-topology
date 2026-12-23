/-
Isometries of bifolds without singular points, in charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Frame

/-!
# The frames of two bifold metrics

A map between two manifolds which in charts keeps bifold metrics and the orientation carries the
frame of the first metric to that of the second up to rotations.

## Main result

* `FurtherProofs.InstantonKnot.Official.exists_mfderiv_frame`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {A' : BifoldAtlas n I' N (∅ : Set N)}

/-- The frame of a chart under a map which keeps the metrics and the orientation. -/
theorem exists_fderiv_column (g : BifoldMetric A) (g' : BifoldMetric A') {i : A.Index}
    {j : A'.Index} {x : Coord n} (hx : x ∈ A.domain i) {ψ : Coord n → Coord n}
    (hψ : ψ x ∈ A'.domain j)
    (hg : (jacobian ψ x)ᵀ * g'.gram j (ψ x) * jacobian ψ x = g.gram i x)
    (hd : 0 < (jacobian ψ x).det) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ a,
      fderiv ℝ ψ x (column g i a x) = ∑ b, R a b • column g' j b (ψ x) := by
  have hP : (root g i x).PosDef ∧ _ := (exists_root g i).choose_spec.2 x hx
  have hQ : (root g' j (ψ x)).PosDef ∧ _ := (exists_root g' j).choose_spec.2 _ hψ
  refine ⟨_, rotation_of_roots hP.1 hP.2 (g.posDef_gram i x hx) hQ.1 hQ.2
    (g'.posDef_gram j _ hψ) hg hd, fun a => ?_⟩
  have h : fderiv ℝ ψ x (column g i a x) = WithLp.toLp 2 fun μ =>
      (jacobian ψ x * root g i x) μ a := by
    ext μ
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (column g i a x)]
    simp [map_sum, jacobian, Matrix.mul_apply, column, mul_comm]
  rw [h, ← Matrix.mul_nonsing_inv_cancel_left _ (jacobian ψ x * root g i x)
    ((Matrix.isUnit_iff_isUnit_det _).1 hQ.1.isUnit), ← Matrix.mul_assoc (root g' j (ψ x))⁻¹]
  ext μ
  simp [column, Matrix.mul_apply, mul_comm]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [LindelofSpace M]

/-- The frame at a point, in the frame of a chart. -/
theorem exists_frame_eq_sum (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ a,
      ((frameCover (I := I) g ho hA).toMetricFrame.frame a (A.chart i x) : E) =
        ∑ b, R a b • mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x (column g i b x) := by
  have hp : A.chart i x ∈ A.chart i '' A.domain i := mem_image_of_mem _ hx
  have hi : inv A i (A.chart i x) = x :=
    inv_chart (injOn_chart (hA i) fun x hx => isFree_of_mem_domain hx) hx
  obtain ⟨R, hR, h⟩ := exists_turn_chartFrame (I := I) g ho hA
    ((frameCover (I := I) g ho hA).first (A.chart i x)).1 i
      ((frameCover (I := I) g ho hA).mem_source_first _) hp
  obtain ⟨L, hL, hL'⟩ := exists_equiv_coordinates (I := I) (hA i) hp
  refine ⟨R, hR, fun a => (h a).trans (Finset.sum_congr rfl fun b _ => congrArg (R a b • ·) ?_)⟩
  refine (chartFrame_eq g L hL b).trans ((hL' _).trans ?_)
  rw [hi]

variable [FiniteDimensional ℝ E'] [IsManifold I' ∞ N] [LindelofSpace N]

/-- **The frames of two bifold metrics** correspond up to a rotation under a map which in charts
keeps the metrics and the orientation. -/
theorem exists_mfderiv_frame (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (g' : BifoldMetric A') (ho' : A'.IsOriented)
    (hA' : ∀ i, Convex ℝ (A'.domain i)) {i : A.Index} {j : A'.Index} {x : Coord n}
    (hx : x ∈ A.domain i) {ψ : Coord n → Coord n} (hψ : ψ x ∈ A'.domain j)
    (hψd : DifferentiableAt ℝ ψ x)
    (hg : (jacobian ψ x)ᵀ * g'.gram j (ψ x) * jacobian ψ x = g.gram i x)
    (hd : 0 < (jacobian ψ x).det) {f : M → N} (hf : MDifferentiableAt I I' f (A.chart i x))
    (hfψ : f ∘ A.chart i =ᶠ[𝓝 x] A'.chart j ∘ ψ) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ, ∀ a,
      mfderiv I I' f (A.chart i x)
        ((frameCover (I := I) g ho hA).toMetricFrame.frame a (A.chart i x)) =
          ∑ b, R a b • (frameCover (I := I') g' ho' hA').toMetricFrame.frame b
            (f (A.chart i x)) := by
  obtain ⟨P, hP, h1⟩ := exists_frame_eq_sum (I := I) g ho hA hx
  obtain ⟨Q, hQ, h2⟩ := exists_fderiv_column g g' hx hψ hg hd
  obtain ⟨R, hR, h3⟩ := exists_frame_eq_sum (I := I') g' ho' hA' hψ
  have hfx : f (A.chart i x) = A'.chart j (ψ x) := hfψ.self_of_nhds
  let D : Coord n →L[ℝ] E' := mfderiv 𝓘(ℝ, Coord n) I' (A'.chart j) (ψ x)
  have hD (v : Coord n) : (mfderiv I I' f (A.chart i x)
      (mfderiv 𝓘(ℝ, Coord n) I (A.chart i) x v) : E') = D (fderiv ℝ ψ x v) := by
    have h4 := mfderiv_comp x hf
      ((A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).mdifferentiableAt (by simp))
    have h5 := mfderiv_comp x
      ((A'.contMDiffAt_chart j _ hψ (isFree_of_mem_domain hψ)).mdifferentiableAt (by simp))
      hψd.mdifferentiableAt
    rw [hfψ.mfderiv_eq, h5, mfderiv_eq_fderiv] at h4
    exact (congrArg (fun L : Coord n →L[ℝ] E' => L v) h4).symm
  have h6 (b : Fin n) : ((frameCover (I := I') g' ho' hA').toMetricFrame.frame b
      (f (A.chart i x)) : E') = ∑ c, R b c • D (column g' j c (ψ x)) := by
    rw [hfx]
    exact h3 b
  refine ⟨P * Q * Rᵀ, mul_mem (mul_mem hP hQ) (transpose_mem hR), fun a => ?_⟩
  refine (congrArg (mfderiv I I' f (A.chart i x)) (h1 a)).trans ((map_sum _ _ _).trans ?_)
  refine Eq.trans (b := ∑ b, P a b • ∑ c, Q b c • D (column g' j c (ψ x))) ?_ ?_
  · refine Finset.sum_congr rfl fun b _ => (map_smul _ _ _).trans (congrArg (P a b • ·) ?_)
    refine (hD _).trans ?_
    rw [h2, map_sum]
    exact Finset.sum_congr rfl fun c _ => map_smul _ _ _
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun b _ => congrArg (_ • ·) (h6 b).symm)
    refine (sum_mul_smul P Q _ a).symm.trans (Eq.trans ?_ (sum_mul_smul (P * Q * Rᵀ) R
      (fun c => D (column g' j c (ψ x))) a))
    rw [Matrix.mul_assoc _ Rᵀ, transpose_mul_of_mem hR, mul_one]

end FurtherProofs.InstantonKnot.Official

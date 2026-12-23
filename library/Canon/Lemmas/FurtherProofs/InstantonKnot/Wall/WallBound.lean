/-
One constant for the estimates over the products of a sphere and a flat torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Nearby
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.NearPoincare
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.Primitives
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SmallTorus

/-!
# The estimates near the wall

The areas of a round sphere and a flat torus are equal on the wall.  Near it one constant serves in
the embedding in `L⁴`, in the gauge fixing near the reducible connection and in the inequality of
Poincaré.

## Main definition

* `FurtherProofs.InstantonKnot.IsWallBound r K`: the constant `K` serves for the areas given by
  `r`.

## Main result

* `FurtherProofs.InstantonKnot.exists_isWallBound`: one constant for all areas near the wall.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open Set Manifold MeasureTheory Metric Real

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The constants of the estimates** over the product with the areas given by `r`: those of the
embedding in `L⁴`, of the gauge fixing and of the inequality of Poincaré. -/
structure IsWallBound (r : ℝ) (K : ℝ≥0) : Prop where
  isSobolevPiece : PropertyP.IsSobolevPiece ((𝓡 2).prod (𝓡 2)) (wallMetric r).frame univ K
  isSliceBound : (wallLine r).toQuaternionBundle.IsSliceBound 0 K
  norm_sq_le (J : (MetricBundle.trivial (wallMetric r) ℝ).jets)
    (hJ : ∫ x, (MetricBundle.trivial (wallMetric r) ℝ).jetValue J x ∂(wallMetric r).volume = 0) :
    ‖(MetricBundle.trivial (wallMetric r) ℝ).jetValue J‖ ^ 2 ≤
      K * ‖(MetricBundle.trivial (wallMetric r) ℝ).jetGradient J‖ ^ 2

/-- Larger constants. -/
theorem IsWallBound.mono {r : ℝ} {K K' : ℝ≥0} (h : IsWallBound r K) (hK : K ≤ K') :
    IsWallBound r K' :=
  ⟨h.isSobolevPiece.mono subset_rfl hK, h.isSliceBound.mono hK, fun J hJ =>
    (h.norm_sq_le J hJ).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hK) (sq_nonneg _))⟩

/-- The self-dual part of the curvature of the reducible connection. -/
private theorem norm_selfDualCurvature_zero_le (r : ℝ) (i : Fin 3)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × FlatTorus 2) :
    ‖(wallLine r).toQuaternionBundle.selfDualCurvature 0 i x‖ ≤ |1 - exp r ^ 2| := by
  have h0 : (wallLine r).toQuaternionBundle.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, by simp⟩
  have hk := (wallMetric r).mem_source_index x
  have h1 (a b : Fin 4) : (wallLine r).gaugeCurvature ((wallMetric r).index x) a b x =
      2 * planeForm 0 1 a b - exp r ^ 2 * 2 * planeForm 2 3 a b := by
    have h := ((wallLine r).gaugeCurvature_toMetricBundle hk a b 1).symm.trans
      ((hasConstantCurvature_wallLine r).gaugeCurvature hk a b 1)
    exact smul_left_injective ℝ (by simp) h
  have h2 := QuaternionBundle.sum_norm_selfDualCurvature_localForm_sq h0
    (⟨x, hk⟩ : (wallMetric r).piece _)
  have h3 : ‖((Complex.I : ℂ) : ℍ[ℝ])‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp
  have h4 := Finset.single_le_sum (f := fun i =>
    ‖(wallLine r).toQuaternionBundle.selfDualCurvature 0 i x‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ i)
  rw [← h2] at h4
  simp only [PropertyP.selfDualCurvature, LineBundle.curvature_localForm_zero, h1,
    PropertyP.selfDual, ← add_smul, norm_smul, h3] at h4
  rw [← abs_norm, ← sq_le_sq]
  refine h4.trans_eq ?_
  simp [Fin.sum_univ_three, planeForm]
  ring

/-- The one-forms with imaginary values have the curvature of all one-forms. -/
private theorem isCurvatureBound_imaginaryForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {N : ℝ}
    (h0 : 0 ≤ N) (h : ∀ x i j, ‖F.forms.curvatureMap i j x‖ ≤ N) :
    F.imaginaryForms.IsCurvatureBound N :=
  MetricBundle.isCurvatureBound_of_curvatureMap h0 fun x i j =>
    ContinuousLinearMap.opNorm_le_bound _ h0 fun p => by
      rw [← toForm.norm_map, ← toForm.norm_map p]
      exact (congrArg norm (QuaternionBundle.isParallel_toForm.curvatureMap i j x p).symm).trans_le
        (ContinuousLinearMap.le_of_opNorm_le _ (h x i j) _)

/-- One constant for the areas near given ones. -/
private theorem exists_eventually_isWallBound (r₀ : ℝ) : ∃ K, ∀ᶠ r in 𝓝 r₀, IsWallBound r K := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  have hG := isSmoothFamily_wallStretch
  obtain ⟨S₀, hS₀⟩ := wallFrame.exists_isSobolevPiece_of_isCompact isCompact_univ
  obtain ⟨S, hS⟩ : ∃ S, ∀ᶠ r in 𝓝 r₀,
      PropertyP.IsSobolevPiece ((𝓡 2).prod (𝓡 2)) (wallMetric r).frame univ S :=
    hS₀.exists_stretch hG isCompact_univ (fun _ x hx => absurd (mem_univ x) hx) r₀
  obtain ⟨N, hN⟩ := ((hG.isFamily_stretch wallBundle.toMetricBundle).forms
    hG).exists_norm_curvatureMap_le hG isCompact_univ r₀
  obtain ⟨P, hP⟩ : ∃ P : ℝ≥0, ∀ᶠ r in 𝓝 r₀, ∀ J : (MetricBundle.trivial (wallMetric r) ℝ).jets,
      ∫ x, (MetricBundle.trivial (wallMetric r) ℝ).jetValue J x ∂(wallMetric r).volume = 0 →
        ‖(MetricBundle.trivial (wallMetric r) ℝ).jetValue J‖ ^ 2 ≤
          P * ‖(MetricBundle.trivial (wallMetric r) ℝ).jetGradient J‖ ^ 2 :=
    hG.exists_norm_sq_le_jetGradient r₀
  obtain ⟨R, hR⟩ := exists_eventually_norm_le (g := fun r => 1 - exp r ^ 2) (x₀ := r₀)
    (by fun_prop)
  obtain ⟨K, hSK, hNK, hPK, hRK⟩ : ∃ K, S + 1 ≤ K ∧ N ≤ K ∧ P ≤ K ∧ R ≤ K :=
    ⟨max (S + 1) (max N (max P R)), by simp⟩
  refine ⟨K, ?_⟩
  filter_upwards [hS, hN, hP, hR] with r h1 h2 h3 h4
  have hK : 1 ≤ (K : ℝ) := NNReal.coe_le_coe.2 (le_add_self.trans hSK)
  rw [← NNReal.coe_le_coe] at hNK hPK hRK
  have h5 : (wallLine r).toQuaternionBundle.imaginaryForms.IsCurvatureBound K :=
    LineBundle.toQuaternionBundle_stretch (T := wallFrame) (hopfLine.prod squareLine)
      (wallStretch r) ▸ isCurvatureBound_imaginaryForms K.coe_nonneg fun x i j =>
        (h2 x (mem_univ x) i j).trans hNK
  have h6 : (wallLine r).toQuaternionBundle.HasPrimitives 0 K :=
    LineBundle.hasPrimitives_zero (isSurfaceTimesPlane_wallMetric r)
      (hasConstantCurvature_wallLine r) (fun J hJ => (h3 J hJ).trans (mul_le_mul_of_nonneg_right
        (hPK.trans (le_self_pow₀ hK two_ne_zero)) (sq_nonneg _))) (by nlinarith)
  exact {
    isSobolevPiece := h1.mono subset_rfl (le_self_add.trans hSK)
    isSliceBound := ⟨h5, fun J => (MetricBundle.isEmbedded _ h1 J).trans (by gcongr), by simp,
      fun i x => (norm_selfDualCurvature_zero_le r i x).trans (h4.trans hRK), h6⟩
    norm_sq_le := fun J hJ => (h3 J hJ).trans (mul_le_mul_of_nonneg_right hPK (sq_nonneg _)) }

/-- **One constant** serves for all areas near the wall. -/
theorem exists_isWallBound : ∃ K, ∀ r ∈ Icc (0 : ℝ) 1, IsWallBound r K :=
  isCompact_Icc.induction_on (p := fun s => ∃ K, ∀ r ∈ s, IsWallBound r K) ⟨0, by simp⟩
    (fun _ _ h ⟨K, hK⟩ => ⟨K, fun r hr => hK r (h hr)⟩)
    (fun _ _ ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun r hr => hr.elim
      (fun hr => (hK r hr).mono (le_max_left _ _)) fun hr => (hK' r hr).mono (le_max_right _ _)⟩)
    fun r₀ _ =>
      let ⟨K, hK⟩ := exists_eventually_isWallBound r₀
      ⟨_, mem_nhdsWithin_of_mem_nhds hK, K, fun _ hr => hr⟩

end FurtherProofs.InstantonKnot

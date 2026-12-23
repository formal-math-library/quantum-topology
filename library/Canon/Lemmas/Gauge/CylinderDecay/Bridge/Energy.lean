/-
The energy of a connection on a half cylinder bounds square integrals in coordinates.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Metric
import Canon.Lemmas.Manifold.HodgeStarTopForms
import Canon.Lemmas.Riemannian.VolumeMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Energy in coordinates

On a compact set in the image of a coordinate system Lebesgue measure is bounded by a multiple of
the volume measure, and the components of a curvature in the coordinate frame are bounded by a
multiple of its invariant norm.  A connection of finite energy on a half cylinder thus has square
integrable components of the curvature on every such set.

## Main results

* `Gauge.CylinderDecay.exists_setLIntegral_le_volumeMeasure`: Lebesgue measure against the volume.
* `Gauge.CylinderDecay.exists_norm_sq_curvature_le`: components against the invariant norm.
* `Gauge.CylinderDecay.integrableOn_sum_norm_sq_curvature`: square integrability.
-/

open Module Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal RealInnerProductSpace
open scoped Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

section Measure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  {ψ : OpenPartialHomeomorph M Coord} {K : Set Coord}

/-- On a compact set in the image of a coordinate system an integral for Lebesgue measure is at
most a constant times an integral for the volume measure. -/
theorem exists_setLIntegral_le_volumeMeasure (h : IsSmoothSystem ψ) (hK : IsCompact K)
    (hKt : K ⊆ ψ.target) :
    ∃ C : ℝ≥0, ∀ (q : Coord → ℝ≥0∞) (F : M → ℝ≥0∞), ContinuousOn q K →
      (∀ x ∈ K, q x ≤ F (ψ.symm x)) →
      ∫⁻ x in K, q x ≤ C * ∫⁻ p, F p ∂Riemannian.volumeMeasure g := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Coord := EuclideanSpace.equiv (Fin 3) ℝ
  let φ : EuclideanSpace ℝ (Fin 3) → M := fun y => ψ.symm (L y)
  set T : Set (EuclideanSpace ℝ (Fin 3)) := L ⁻¹' ψ.target with hT
  have hTo : IsOpen T := ψ.open_target.preimage L.continuous
  have hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ T :=
    h.contMDiffOn_symm.comp L.contDiff.contMDiff.contMDiffOn fun y hy => hy
  let G : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun y =>
    (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      g.inner (φ y)).bilinearComp
        (mfderiv (𝓡 3) (𝓡 3) φ y) (mfderiv (𝓡 3) (𝓡 3) φ y)
  have hG : ∀ y ∈ T, Riemannian.gramDensity (G y) =
      ENNReal.ofReal (Real.sqrt (coordGram g ψ (L y)).det) := by
    intro y hy
    have hv : ∀ i, (mfderiv (𝓡 3) (𝓡 3) φ y (EuclideanSpace.single i (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 3)) = coordFrame ψ (L y) i := fun i => by
      have hc := mfderiv_comp y (h.mdifferentiableAt_symm hy)
        L.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, L.fderiv] at hc
      exact congr($hc (EuclideanSpace.single i (1 : ℝ)))
    rw [Riemannian.gramDensity]
    congr 3
    ext i j
    exact congrArg₂ (fun a b => g.inner (φ y) a b) (hv i) (hv j)
  -- the coordinates of the compact set
  set K' : Set (EuclideanSpace ℝ (Fin 3)) := L ⁻¹' K with hK'
  have hK'c : IsCompact K' := L.toHomeomorph.isCompact_preimage.2 hK
  have hK'T : K' ⊆ T := preimage_mono hKt
  have hinj : InjOn φ K' := fun y hy z hz e => L.injective (ψ.symm.injOn (hKt hy) (hKt hz) e)
  set S : Set M := φ '' K' with hS
  have hSm : MeasurableSet S :=
    (hK'c.image_of_continuousOn (hφ.continuousOn.mono hK'T)).measurableSet
  have hSs : S ⊆ ψ.source := by
    rintro - ⟨y, hy, rfl⟩
    exact ψ.map_target (hKt hy)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun p : M => (chartAt (EuclideanSpace ℝ (Fin 3)) p).source)
    (fun p => (chartAt _ p).open_source) fun p _ => mem_iUnion.2 ⟨p, mem_chart_source _ p⟩
  set ν : Measure M :=
    ((volume.withDensity fun y => Riemannian.gramDensity (G y)).restrict K').map φ with hν
  have hφm : AEMeasurable φ
      ((volume.withDensity fun y => Riemannian.gramDensity (G y)).restrict K') :=
    (hφ.continuousOn.mono hK'T).aemeasurable hK'c.measurableSet
  have hνle : ∀ B, MeasurableSet B → ν B ≤ (t.card : ℝ≥0∞) * Riemannian.volumeMeasure g B := by
    intro B hB
    have hB' : ν B ≤ ∑ p ∈ t, ν (B ∩ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source) := by
      refine (measure_mono fun q hq => ?_).trans (measure_biUnion_finset_le t _)
      obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (ht (mem_univ q))
      exact mem_iUnion₂.2 ⟨p, hp, hq, hqp⟩
    refine hB'.trans ((Finset.sum_le_sum (g := fun _ => Riemannian.volumeMeasure g B)
      fun p _ => ?_).trans_eq (by simp))
    set e := chartAt (EuclideanSpace ℝ (Fin 3)) p with he
    have hBe : MeasurableSet (B ∩ e.source) := hB.inter e.open_source.measurableSet
    obtain ⟨P, hPdef⟩ : ∃ P, P = φ ⁻¹' (B ∩ e.source) ∩ K' := ⟨_, rfl⟩
    have hPm : MeasurableSet P := by
      have hm : Measurable (K'.domRestrict φ) :=
        ((hφ.continuousOn.mono hK'T).domRestrict).measurable
      have := hK'c.measurableSet.subtype_image (hm hBe)
      convert! this using 1
      ext y
      simp [hPdef]
      tauto
    have hPK : P ⊆ K' := hPdef ▸ inter_subset_right
    have hkey := Riemannian.lintegral_gramDensity_eq_of_subset hTo hφ (G := G)
      (fun y _ a b => rfl) (chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) p) hPm
      (hPK.trans hK'T) (hinj.mono hPK) fun y hy => (hPdef ▸ hy).1.2
    rw [hν, Measure.map_apply_of_aemeasurable hφm hBe,
      Measure.restrict_apply' hK'c.measurableSet, ← hPdef, withDensity_apply _ hPm, hkey.2]
    refine le_trans ?_ (Measure.le_iff'.1 (le_iSup₂ (f := fun e (_ : e ∈ atlas _ M) =>
      Riemannian.chartVolumeMeasure g e) e (chart_mem_atlas _ p)) B)
    rw [Riemannian.chartVolumeMeasure_apply hB]
    refine lintegral_mono_set ?_
    rintro - ⟨y, hy, rfl⟩
    rw [hPdef] at hy
    refine ⟨?_, e.map_source hy.1.2⟩
    show e.symm (e (φ y)) ∈ B
    rw [e.left_inv hy.1.2]
    exact hy.1.1
  have hνle' : ν ≤ (t.card : ℝ≥0∞) • Riemannian.volumeMeasure g :=
    Measure.le_iff.2 fun B hB => by simpa using hνle B hB
  -- the density is bounded below
  obtain ⟨c, hc, hcK⟩ : ∃ c > (0 : ℝ), ∀ y ∈ K', c ≤ Real.sqrt (coordGram g ψ (L y)).det := by
    rcases K'.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun y hy => by simp [he] at hy⟩
    obtain ⟨y, hy, hmin⟩ := hK'c.exists_isMinOn hne
      (((contDiffOn_det (contDiffOn_coordGram g h)).continuousOn.comp L.continuous.continuousOn
        fun z hz => hKt hz).sqrt)
    exact ⟨_, Real.sqrt_pos.2 (posDef_coordGram g h (hKt hy)).det_pos, fun z hz => hmin hz⟩
  refine ⟨Real.toNNReal c⁻¹ * t.card, fun q F hq hqF => ?_⟩
  obtain ⟨H, hHdef⟩ : ∃ H : M → ℝ≥0∞, H = S.indicator fun p => q (ψ p) := ⟨_, rfl⟩
  have hH : Measurable H := by
    classical
    rw [hHdef, ← piecewise_eq_indicator]
    refine ContinuousOn.measurable_piecewise (hq.comp (ψ.continuousOn.mono hSs) ?_)
      continuousOn_const hSm
    rintro - ⟨y, hy, rfl⟩
    show ψ (ψ.symm (L y)) ∈ K
    rw [ψ.right_inv (hKt hy)]
    exact hy
  have hHF : ∀ p, H p ≤ F p := fun p => by
    rw [hHdef]
    refine indicator_apply_le' (fun hp => ?_) fun _ => zero_le
    obtain ⟨y, hy, rfl⟩ := hp
    show q (ψ (ψ.symm (L y))) ≤ _
    rw [ψ.right_inv (hKt hy)]
    exact hqF _ hy
  have hHφ : ∀ y ∈ K', H (φ y) = q (L y) := fun y hy => by
    rw [hHdef, indicator_of_mem (mem_image_of_mem φ hy)]
    show q (ψ (ψ.symm (L y))) = _
    rw [ψ.right_inv (hKt hy)]
  have hL : MeasurePreserving (⇑L) volume volume := PiLp.volume_preserving_ofLp (Fin 3)
  calc ∫⁻ x in K, q x = ∫⁻ y in K', q (L y) :=
        (hL.setLIntegral_comp_preimage_emb L.toHomeomorph.measurableEmbedding q K).symm
    _ ≤ ∫⁻ y in K', ENNReal.ofReal c⁻¹ * (Riemannian.gramDensity (G y) * H (φ y)) := by
        refine setLIntegral_mono' hK'c.measurableSet fun y hy => ?_
        rw [hG y (hK'T hy), hHφ y hy, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc.le)]
        refine le_mul_of_one_le_left zero_le (ENNReal.one_le_ofReal.2 ?_)
        exact (one_le_inv_mul₀ hc).2 (hcK y hy)
    _ = ENNReal.ofReal c⁻¹ * ∫⁻ p, H p ∂ν := by
        have hdm : AEMeasurable (fun y => Riemannian.gramDensity (G y))
            (volume.restrict K') := by
          refine AEMeasurable.congr ?_ (ae_restrict_of_forall_mem hK'c.measurableSet
            fun y hy => (hG y (hK'T hy)).symm)
          exact ENNReal.measurable_ofReal.comp_aemeasurable
            ((((contDiffOn_det (contDiffOn_coordGram g h)).continuousOn.comp
              L.continuous.continuousOn fun z hz => hKt hz).sqrt).aemeasurable
                hK'c.measurableSet)
        have hHm : AEMeasurable (fun y => H (φ y)) (volume.restrict K') :=
          hH.comp_aemeasurable ((hφ.continuousOn.mono hK'T).aemeasurable hK'c.measurableSet)
        rw [hν, lintegral_map' hH.aemeasurable hφm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          restrict_withDensity hK'c.measurableSet,
          lintegral_withDensity_eq_lintegral_mul₀ hdm hHm]
        rfl
    _ ≤ ENNReal.ofReal c⁻¹ * ∫⁻ p, H p ∂((t.card : ℝ≥0∞) • Riemannian.volumeMeasure g) :=
        mul_le_mul_right (lintegral_mono' hνle' le_rfl) _
    _ ≤ _ := by
        rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.coe_mul,
          ENNReal.coe_natCast]
        exact mul_le_mul_right (lintegral_mono hHF) _

end Measure

section Algebra

/-- A continuous linear map out of a normed space is bounded by a multiple of the norm. -/
theorem exists_norm_apply_le {R F : Type*} [SeminormedAddCommGroup R] [NormedSpace ℝ R]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : R →L[ℝ] F) :
    ∃ C, ∀ X, ‖Φ X‖ ≤ C * ‖X‖ :=
  ⟨‖Φ‖, Φ.le_opNorm⟩

/-- The value of an alternating form of degree two on two vectors is controlled by its values on
an orthonormal basis. -/
theorem norm_sq_apply_two_le {W R : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [NormedAddCommGroup R] [NormedSpace ℝ R]
    (β : W [⋀^Fin 2]→L[ℝ] R) (u v : W) :
    ‖β ![u, v]‖ ^ 2 ≤ ⟪u, u⟫ * ⟪v, v⟫ *
      ∑ a, ∑ b, ‖β ![stdOrthonormalBasis ℝ W a, stdOrthonormalBasis ℝ W b]‖ ^ 2 := by
  set e := stdOrthonormalBasis ℝ W with he
  have hexp : β ![u, v] = ∑ a, ∑ b, (⟪u, e a⟫ * ⟪v, e b⟫) • β ![e a, e b] :=
    (Orientation.sum_inner_mul_inner_smul_apply β u v).symm
  have hp : ∀ w : W, ∑ a, ⟪w, e a⟫ ^ 2 = ⟪w, w⟫ := fun w => by
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (e.sum_inner_mul_inner w w)
    rw [pow_two, real_inner_comm w (e a)]
  have hb : ‖β ![u, v]‖ ≤ ∑ ab : Fin (finrank ℝ W) × Fin (finrank ℝ W),
      |⟪u, e ab.1⟫ * ⟪v, e ab.2⟫| * ‖β ![e ab.1, e ab.2]‖ := by
    rw [hexp, ← Fintype.sum_prod_type']
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun ab _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, hp]

end Algebra

section Norm

universe w

open MatrixBundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
  {P : MatrixBundle.{w} (𝓡 3) M G}
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  {ψ : OpenPartialHomeomorph M Coord} {x : Coord}

omit [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)] in
/-- The operator norm of a matrix is controlled by the squares of its entries. -/
theorem exists_norm_sq_le_sum_entries :
    ∃ C, 0 ≤ C ∧ ∀ X : Matrix (Fin N) (Fin N) 𝕜, ‖X‖ ^ 2 ≤ C * ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  refine ⟨∑ pq : Fin N × Fin N, ‖Matrix.single pq.1 pq.2 (1 : 𝕜)‖ ^ 2,
    Finset.sum_nonneg fun _ _ => sq_nonneg _, fun X => ?_⟩
  have hb : ‖X‖ ≤ ∑ pq : Fin N × Fin N,
      ‖Matrix.single pq.1 pq.2 (1 : 𝕜)‖ * ‖X pq.1 pq.2‖ := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X, ← Fintype.sum_prod_type']
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun pq _ => ?_)
    rw [show Matrix.single pq.1 pq.2 (X pq.1 pq.2) =
        X pq.1 pq.2 • Matrix.single pq.1 pq.2 (1 : 𝕜) by simp [Matrix.smul_single],
      norm_smul, mul_comm]
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  rw [Fintype.sum_prod_type (f := fun pq : Fin N × Fin N => ‖X pq.1 pq.2‖ ^ 2)]

/-- The value of the curvature on two tangent vectors is controlled by its invariant norm. -/
theorem exists_norm_sq_curvature_le :
    ∃ C, 0 ≤ C ∧ ∀ (A : HalfCylinderConnection P) (k : P.ι) (t : ℝ) (p : M)
      (u v : TangentSpace (𝓡 3) p),
      ‖(A.spatial t).curvature k p ![u, v]‖ ^ 2 ≤
        C * (g.inner p u u * g.inner p v v) * A.curvatureNormSq g k t p := by
  obtain ⟨C, hC, hX⟩ := exists_norm_sq_le_sum_entries (𝕜 := 𝕜) (N := N)
  refine ⟨2 * C, by positivity, fun A k t p u v => ?_⟩
  let : RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  set e := stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) p) with he
  set β := (A.spatial t).curvature k p with hβ
  have hS : ∑ a, ∑ b, ‖β ![e a, e b]‖ ^ 2 ≤ 2 * C * A.curvatureNormSq g k t p := by
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hX _).trans ?_
    simp only [← Finset.mul_sum]
    have hn : A.curvatureNormSq g k t p =
        (∑ a, ∑ r, ∑ q, ‖A.electricField k t p (e a) r q‖ ^ 2) +
          2⁻¹ * ∑ a, ∑ b, ∑ r, ∑ q, ‖β ![e a, e b] r q‖ ^ 2 := rfl
    have h0 : 0 ≤ ∑ a, ∑ r, ∑ q, ‖A.electricField k t p (e a) r q‖ ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun r _ =>
        Finset.sum_nonneg fun q _ => sq_nonneg _
    rw [hn, mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC
  refine (norm_sq_apply_two_le β u v).trans ?_
  calc g.inner p u u * g.inner p v v * ∑ a, ∑ b, ‖β ![e a, e b]‖ ^ 2
      ≤ g.inner p u u * g.inner p v v * (2 * C * A.curvatureNormSq g k t p) :=
        mul_le_mul_of_nonneg_left hS
          (mul_nonneg (real_inner_self_nonneg (x := u)) (real_inner_self_nonneg (x := v)))
    _ = _ := by ring

variable {F : Type*} [NormedAddCommGroup F] [Fact (G ≤ Matrix.unitaryGroup (Fin N) 𝕜)]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- **Finite energy in coordinates.**  The components of the curvature of a connection of finite
energy are square integrable on the times after one and a compact set of coordinates. -/
theorem integrableOn_sum_norm_sq_curvature (h : IsSmoothSystem ψ) {A : HalfCylinderConnection P}
    (hE : A.energy g < ⊤) {Φ : Matrix (Fin N) (Fin N) 𝕜 → F} {c : ℝ}
    (hΦ : ∀ X, ‖Φ X‖ ≤ c * ‖X‖) {k : P.ι}
    (hk : ψ.source ⊆ P.baseSet k) {K : Set Coord} (hK : IsCompact K) (hKt : K ⊆ ψ.target)
    (hc : ContinuousOn (fun q : ℝ × Coord => ∑ i : Fin 3, ‖Φ ((A.spatial q.1).curvature k
      (ψ.symm q.2) ![coordFrame ψ q.2 (i + 1), coordFrame ψ q.2 (i + 2)])‖ ^ 2) (Ici 1 ×ˢ K)) :
    IntegrableOn (fun q : ℝ × Coord => ∑ i : Fin 3, ‖Φ ((A.spatial q.1).curvature k
      (ψ.symm q.2) ![coordFrame ψ q.2 (i + 1), coordFrame ψ q.2 (i + 2)])‖ ^ 2)
      (Ici 1 ×ˢ K) (volume.prod volume) := by
  obtain ⟨C, hC, hcurv⟩ := exists_norm_sq_curvature_le (P := P) g
  obtain ⟨D, hD⟩ := exists_setLIntegral_le_volumeMeasure g h hK hKt
  have hcont : ContinuousOn (fun y => ∑ i : Fin 3,
      coordGram g ψ y (i + 1) (i + 1) * coordGram g ψ y (i + 2) (i + 2)) K :=
    continuousOn_finsetSum _ fun i _ =>
      ((contDiffOn_coordGram g h _ _).continuousOn.mono hKt).mul
        ((contDiffOn_coordGram g h _ _).continuousOn.mono hKt)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  set f : ℝ × Coord → ℝ := fun q => ∑ i : Fin 3, ‖Φ ((A.spatial q.1).curvature k
      (ψ.symm q.2) ![coordFrame ψ q.2 (i + 1), coordFrame ψ q.2 (i + 2)])‖ ^ 2 with hf
  set R : ℝ := c ^ 2 * C * max B 0 with hR
  have hm : MeasurableSet (Ici (1 : ℝ) ×ˢ K) := measurableSet_Ici.prod hK.measurableSet
  have hpt : ∀ t, ∀ y ∈ K, ENNReal.ofReal (f (t, y)) ≤ ENNReal.ofReal R *
      ⨆ i, ⨆ _ : ψ.symm y ∈ P.baseSet i,
        ENNReal.ofReal (A.curvatureNormSq g i t (ψ.symm y)) := by
    intro t y hy
    have hn : 0 ≤ A.curvatureNormSq g k t (ψ.symm y) :=
      add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hb : f (t, y) ≤ R * A.curvatureNormSq g k t (ψ.symm y) := by
      calc f (t, y) ≤ ∑ i : Fin 3, c ^ 2 * (C * (coordGram g ψ y (i + 1) (i + 1) *
            coordGram g ψ y (i + 2) (i + 2)) * A.curvatureNormSq g k t (ψ.symm y)) :=
            Finset.sum_le_sum fun i _ => by
              refine (pow_le_pow_left₀ (norm_nonneg _) (hΦ _) 2).trans ?_
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_left (hcurv A k t _ _ _) (sq_nonneg _)
        _ = c ^ 2 * C * (∑ i : Fin 3, coordGram g ψ y (i + 1) (i + 1) *
            coordGram g ψ y (i + 2) (i + 2)) * A.curvatureNormSq g k t (ψ.symm y) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hn
            exact ((Real.le_norm_self _).trans (hB y hy)).trans (le_max_left _ _)
    refine (ENNReal.ofReal_le_ofReal hb).trans ?_
    rw [ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right
      (le_iSup₂ (f := fun i (_ : ψ.symm y ∈ P.baseSet i) =>
        ENNReal.ofReal (A.curvatureNormSq g i t (ψ.symm y))) k
          (hk (ψ.map_target (hKt hy)))) _
  refine ⟨hc.aestronglyMeasurable hm, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun q => Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [← Measure.prod_restrict]
  have hmeas : AEMeasurable (fun q => ENNReal.ofReal (f q))
      ((volume.restrict (Ici (1 : ℝ))).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (hc.aemeasurable hm).ennreal_ofReal
  rw [lintegral_prod _ hmeas]
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.coe_lt_top (r := D))
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := R)) hE))
  calc ∫⁻ t in Ici (1 : ℝ), ∫⁻ y in K, ENNReal.ofReal (f (t, y))
      ≤ ∫⁻ t in Ici (1 : ℝ), D * (ENNReal.ofReal R * ∫⁻ p, (⨆ i, ⨆ _ : p ∈ P.baseSet i,
          ENNReal.ofReal (A.curvatureNormSq g i t p)) ∂Riemannian.volumeMeasure g) := by
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine hD _ _ ?_ fun y hy => hpt t y hy
        exact ENNReal.continuous_ofReal.comp_continuousOn
          (hc.comp (continuousOn_const.prodMk continuousOn_id) fun y hy => ⟨ht, hy⟩)
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (mul_le_mul_right
          (lintegral_mono_set (Ici_subset_Ici.2 zero_le_one)) _) _

end Norm

end Gauge.CylinderDecay

end

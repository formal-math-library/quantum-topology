/-
Bernstein's inequality for sums of eigenvectors of operators of Dirac type.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DiracOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.CylinderSymbol
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.CylinderNorm
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Frame

/-!
# Sums of eigenvectors

Let `T` be a symmetric operator of Dirac type on a closed three-manifold with a frame.  A sum of
eigenvectors of `T` whose eigenvalues are at most `Λ` in size is bounded by a constant times
`Λ ^ (3 / 2)` times its square mean.  It is the value at the time zero of a solution of an equation
of Dirac type on the cylinder, which is bounded by its values on a strip of width `1 / Λ`.

## Main results

* `FurtherProofs.InstantonKnot.exists_norm_le_strip`: bounds on strips of a cylinder.
* `FurtherProofs.InstantonKnot.exists_norm_sum_eigenvectors_le`: Bernstein's inequality.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology NNReal ENNReal
open Set Manifold Module MeasureTheory Metric
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (IsDiracSymbol)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Strip

/-- The square of the norm in square mean. -/
private theorem sq_eLpNorm_two {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    (μ : Measure X) (f : X → V) : eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {γ : Fin 4 → V →L[ℝ] W}

include he

omit [T2Space Y] [FiniteDimensional ℝ V] in
/-- The norm in square mean over a strip. -/
private theorem eLpNorm_smul_le {v : ℝ × Y → V} (hv : Continuous v) {χ : ℝ → ℝ}
    (hχ : Continuous χ) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hχ1 : ∀ t, ‖χ t‖ ≤ 1)
    (hχr : ∀ t, r ≤ |t| → χ t = 0)
    (h : ∀ t, |t| < r → eLpNorm (fun y => v (t, y)) 2 (frameVolume e) ≤ ENNReal.ofReal M) :
    eLpNorm (fun p : ℝ × Y => χ p.1 • v p) 2 (frameVolume (InstantonFloer.cylinderFrame e)) ≤
      ENNReal.ofReal (√(2 * r) * M) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hf : Continuous fun p : ℝ × Y => χ p.1 • v p := (hχ.comp continuous_fst).smul hv
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [sq_eLpNorm_two, MonopoleKnot.frameVolume_cylinderFrame he,
    lintegral_prod _ (hf.enorm.measurable.pow_const 2).aemeasurable]
  calc ∫⁻ t, ∫⁻ y, ‖χ t • v (t, y)‖ₑ ^ 2 ∂frameVolume e
      ≤ ∫⁻ t, (Ioo (-r) r).indicator (fun _ => ENNReal.ofReal M ^ 2) t := by
        refine lintegral_mono fun t => ?_
        by_cases ht : |t| < r
        · rw [indicator_of_mem (show t ∈ Ioo (-r) r from abs_lt.1 ht)]
          refine le_trans (lintegral_mono fun y => ?_)
            ((sq_eLpNorm_two _ _).symm.trans_le (pow_le_pow_left' (h t ht) 2))
          refine pow_le_pow_left' ?_ 2
          rw [enorm_smul]
          refine mul_le_of_le_one_left' ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_one.2 (hχ1 t)
        · simp [hχr t (not_lt.1 ht)]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_pow hM, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      ring_nf

/-- The bound near a point of the slice. -/
private theorem exists_norm_le_near (h : IsDiracSymbol γ) (y₀ : Y) : ∃ U ∈ 𝓝 y₀, ∃ C : ℝ, 0 < C ∧
    ∀ (v : ℝ × Y → V) (r m M : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) 1 v → 0 < r → r ≤ 1 →
      0 ≤ M → (∀ p : ℝ × Y, |p.1| < r → ‖v p‖ ≤ m ∧
        ‖∑ i, γ i (frameDeriv (InstantonFloer.cylinderFrame e) i v p)‖ ≤ m) →
      (∀ t, |t| < r → eLpNorm (fun y => v (t, y)) 2 (frameVolume e) ≤ ENNReal.ofReal M) →
      ∀ y ∈ U, ‖v (0, y)‖ ≤ C * (r * m + (r ^ 2)⁻¹ * √r * M) := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · refine ⟨univ, Filter.univ_mem, 1, one_pos, fun v r m M hv hr hr1 hM hm _ y _ => ?_⟩
    rw [Subsingleton.elim (v (0, y)) 0, norm_zero]
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (0, y) (by simpa using hr)).1
    positivity
  obtain ⟨q, hq⟩ := exists_norm_eq V zero_le_one
  obtain ⟨a, R, c, Λ, C₀, X, ψ, hR, hR1, hc, hc1, hX, hN, -, hw⟩ :=
    PropertyP.exists_coordinateBall V (InstantonFloer.isLocalFrameOn_cylinderFrame he) isOpen_univ
      (mem_univ ((0 : ℝ), y₀)) (q := 2) ENNReal.ofNat_ne_top
  obtain ⟨C₁, hC₁, hC⟩ := h.exists_norm_centre_le hc hc1 Λ
  -- the time is Lipschitz
  have hq1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) 1 fun p : ℝ × Y => p.1 • q :=
    contMDiff_fst.smul contMDiff_const
  obtain ⟨τ, hτ, -, hτψ⟩ := hw _ hq1.contMDiffOn
  obtain ⟨L, hL⟩ := hτ.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall a R)
    (isCompact_closedBall a R)
  set κ : ℝ := min (R / 2) (1 / (2 * (L + 1)))
  have hκ : 0 < κ := lt_min (by positivity) (by positivity)
  have hκR : κ ≤ R / 2 := min_le_left _ _
  have hκL : κ * (2 * (L + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  set b := volume.real (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)
  refine ⟨_, (Continuous.prodMk_right (0 : ℝ)).continuousAt.preimage_mem_nhds hN,
    C₁ * (2 * κ + (κ ^ 2)⁻¹ * C₀ * √2 * √b), by positivity,
    fun v r m M hv hr hr1 hM hm hmean y ⟨z, hz, hzy⟩ => ?_⟩
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (0, y) (by simpa using hr)).1
  have hρ : κ * r ≤ κ := mul_le_of_le_one_right hκ.le hr1
  have hsub : ball z (κ * r) ⊆ ball a R := ball_subset_ball' (by
    rw [mem_closedBall] at hz
    linarith)
  have hzR : z ∈ ball a R := hsub (mem_ball_self (by positivity))
  have ht {x} (hx : x ∈ ball z (κ * r)) : |(ψ x).1| ≤ r / 2 := by
    have h1 := hL.dist_le_mul x (ball_subset_closedBall (hsub hx)) z (ball_subset_closedBall hzR)
    rw [(hτψ x (hsub hx)).1, (hτψ z hzR).1, hzy, zero_smul, dist_zero_right, norm_smul, hq,
      mul_one, Real.norm_eq_abs] at h1
    have h2 := mul_le_mul_of_nonneg_left (mem_ball.1 hx).le L.coe_nonneg
    nlinarith
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 2, r, by positivity, by linarith⟩
  have hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) 1 fun p : ℝ × Y => χ p.1 • v p :=
    (χ.contDiff.contMDiff.comp contMDiff_fst).smul hv
  obtain ⟨w, hwc, -, hwv⟩ := hw v hv.contMDiffOn
  obtain ⟨u, huc, hu, huv⟩ := hw _ hχ.contMDiffOn
  have huw {x} (hx : x ∈ ball z (κ * r)) : ‖w x‖ = ‖u x‖ := by
    rw [(hwv x (hsub hx)).1, (huv x (hsub hx)).1,
      χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (ht hx)), one_smul]
  have hint : ∫ x in ball z (κ * r), ‖w x‖ ≤ C₀ * (√(2 * r) * M) * (√b * (κ * r) ^ 2) := by
    have hi : Integrable u (volume.restrict (ball z (κ * r))) :=
      (huc.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall z (κ * r))).mono_set ball_subset_closedBall
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two hi.aestronglyMeasurable
    have h2 : eLpNorm u 2 (volume.restrict (ball z (κ * r))) ≤
        C₀ * ENNReal.ofReal (√(2 * r) * M) := by
      refine (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans
        (hu.trans (mul_le_mul_right ?_ _))
      rw [Measure.restrict_univ]
      exact eLpNorm_smul_le he hv.continuous χ.continuous hr hM
        (fun t => (Real.norm_of_nonneg χ.nonneg).trans_le χ.le_one)
        (fun t ht => χ.zero_of_le_dist (by simpa using ht)) hmean
    have h3 : volume (ball z (κ * r)) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
        ENNReal.ofReal (√b * (κ * r) ^ 2) := by
      have h4 : volume (ball z (κ * r)) = ENNReal.ofReal (b * (κ * r) ^ 4) := by
        rw [Measure.addHaar_ball_of_pos _ _ (by positivity), finrank_euclideanSpace_fin, mul_comm,
          ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
      rw [h4, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        show 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity),
        show (κ * r) ^ 4 = ((κ * r) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [Measure.restrict_apply_univ, h3] at h1
    have h5 := h1.trans (mul_le_mul_left h2 _)
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
    rwa [setIntegral_congr_fun measurableSet_ball fun x hx => huw hx]
  have key := hC X w z (κ * r) (by positivity) (by linarith) hX.contDiff hwc
    (fun j x hx => hX.norm_fderiv_le j x (hsub hx))
    (fun x => ⟨hX.le_norm_sum z hzR x, hX.norm_sum_le z hzR x⟩) m m hm0 hm0
    (fun x hx => by
      rw [(hwv x (hsub hx)).1]
      exact (hm _ ((ht hx).trans_lt (by linarith))).1) fun x hx => by
      simp only [(hwv x (hsub hx)).2]
      exact (hm _ ((ht hx).trans_lt (by linarith))).2
  rw [(hwv z hzR).1, hzy] at key
  refine key.trans ((mul_le_mul_of_nonneg_left ?_ hC₁.le).trans_eq (mul_assoc _ _ _).symm)
  set D := (κ ^ 2)⁻¹ * C₀ * √2 * √b with hD
  have h1 : ((κ * r) ^ 4)⁻¹ * ∫ x in ball z (κ * r), ‖w x‖ ≤ D * ((r ^ 2)⁻¹ * √r * M) := by
    refine (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq ?_
    rw [hD, Real.sqrt_mul zero_le_two]
    field_simp
  have h2 : 0 ≤ D * (r * m) := by positivity
  have h3 : 0 ≤ 2 * κ * ((r ^ 2)⁻¹ * √r * M) := by positivity
  linarith

/-- **Bounds on strips** for operators of Dirac type on a cylinder. -/
theorem exists_norm_le_strip (h : IsDiracSymbol γ) : ∃ C : ℝ, 0 < C ∧
    ∀ (v : ℝ × Y → V) (r m M : ℝ), ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) 1 v → 0 < r → r ≤ 1 →
      0 ≤ M → (∀ p : ℝ × Y, |p.1| < r → ‖v p‖ ≤ m ∧
        ‖∑ i, γ i (frameDeriv (InstantonFloer.cylinderFrame e) i v p)‖ ≤ m) →
      (∀ t, |t| < r → eLpNorm (fun y => v (t, y)) 2 (frameVolume e) ≤ ENNReal.ofReal M) →
      ∀ y, ‖v (0, y)‖ ≤ C * (r * m + (r ^ 2)⁻¹ * √r * M) := by
  choose U hU C hC hmain using exists_norm_le_near he h
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover U fun x _ => hU x
  refine ⟨1 + ∑ x ∈ s, C x, ?_, fun v r m M hv hr hr1 hM hm hmean y => ?_⟩
  · have := Finset.sum_nonneg fun x (_ : x ∈ s) => (hC x).le
    positivity
  obtain ⟨x, hx, hy⟩ : ∃ x ∈ s, y ∈ U x := by simpa using hs (mem_univ y)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm (0, y) (by simpa using hr)).1
  refine (hmain x v r m M hv hr hr1 hM hm hmean y hy).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [Finset.single_le_sum (f := C) (fun y _ => (hC y).le) hx]

end Strip

/-- Sums of eigenvectors with factors which depend on the eigenvalue. -/
private theorem norm_sum_smul_le {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T : End ℝ S} (hT : T.IsSymmetric) {ι : Type*} {F : Finset ι} {w : ι → S} {lam : ι → ℝ}
    (hw : ∀ i ∈ F, T (w i) = lam i • w i) {c : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i ∈ F, |c (lam i)| ≤ C) : ‖∑ i ∈ F, c (lam i) • w i‖ ≤ C * ‖∑ i ∈ F, w i‖ := by
  classical
  let u (μ : ℝ) : End.eigenspace T μ :=
    ⟨∑ i ∈ F with lam i = μ, w i, Submodule.sum_mem _ fun i hi => End.mem_eigenspace_iff.2 (by
      obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hi
      exact hw i h1)⟩
  have key (c : ℝ → ℝ) : ‖∑ i ∈ F, c (lam i) • w i‖ ^ 2 =
      ∑ μ ∈ F.image lam, c μ ^ 2 * ‖u μ‖ ^ 2 := by
    have h1 : ∑ i ∈ F, c (lam i) • w i =
        ∑ μ ∈ F.image lam, ((c μ • u μ : End.eigenspace T μ) : S) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := F.image lam) (g := lam)
        fun i hi => Finset.mem_image_of_mem _ hi]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Submodule.coe_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [h1]
    refine (hT.orthogonalFamily_eigenspaces.norm_sum (fun μ => c μ • u μ) _).trans
      (Finset.sum_congr rfl fun μ _ => ?_)
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h1 := key fun _ => 1
  simp only [one_smul, one_pow, one_mul] at h1
  rw [mul_pow, key, h1, Finset.mul_sum]
  refine Finset.sum_le_sum fun μ hμ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hμ
  exact sq_le_sq' (abs_le.1 (hc i hi)).1 (abs_le.1 (hc i hi)).2

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {P : Type}
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

section Evolution

variable {ι : Type} (F : Finset ι) (w : ι → FrameFields e.isFrame P) (lam : ι → ℝ)

/-- The value of a field at a point. -/
private def evalAt (y : Y) : FrameFields e.isFrame P →ₗ[ℝ] P where
  toFun u := u y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The sum of the fields `exp (-(lam i * t)) • w i` at the time `t`. -/
private def evolution (t : ℝ) : FrameFields e.isFrame P :=
  ∑ i ∈ F, Real.exp (-(lam i * t)) • w i

private theorem evolution_apply (t : ℝ) (y : Y) :
    evolution F w lam t y = ∑ i ∈ F, Real.exp (-(lam i * t)) • w i y :=
  map_sum (evalAt y) _ _

private theorem evolution_add (t s : ℝ) : evolution F w lam (t + s) =
    evolution F (fun i => Real.exp (-(lam i * t)) • w i) lam s :=
  Finset.sum_congr rfl fun i _ => by
    rw [smul_smul, ← Real.exp_add]
    ring_nf

private theorem contMDiff_evolution : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, P) ∞
    fun p : ℝ × Y => evolution F w lam p.1 p.2 := by
  simp only [evolution_apply]
  refine contMDiff_finsetSum fun i _ => ?_
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => Real.exp (-(lam i * p.1)) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id).neg).contMDiff.comp contMDiff_fst
  exact h1.smul ((w i).contMDiff.comp contMDiff_snd)

end Evolution

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ P]
  {σ : Fin 3 → P →L[ℝ] P} (hσ : IsCliffordSystem σ) {A : Y → P →L[ℝ] P}
  (hA : ContMDiff (𝓡 3) 𝓘(ℝ, P →L[ℝ] P) ∞ A) {T : End ℝ (FrameFields e.isFrame P)}
  (hD : ∀ v, ⇑(T v) = systemApply σ A e.toFun ⇑v) (hT : SolvableOperator T)

include hD

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y] [FiniteDimensional ℝ P] in
private theorem sum_frameDeriv_evolution {ι : Type} {F : Finset ι} {w : ι → FrameFields e.isFrame P}
    {lam : ι → ℝ} (hw : ∀ i ∈ F, T (w i) = lam i • w i) (p : ℝ × Y) :
    ∑ i, cylinderSymbol σ i (frameDeriv (InstantonFloer.cylinderFrame e.toFun) i
      (fun p => evolution F w lam p.1 p.2) p) = -A p.2 (evolution F w lam p.1 p.2) := by
  have h1 := (contMDiff_evolution F w lam).mdifferentiableAt (x := p) (by simp)
  have h2 : HasDerivAt (fun t => evolution F w lam t p.2) (-T (evolution F w lam p.1) p.2)
      p.1 := by
    have h3 : T (evolution F w lam p.1) p.2 =
        ∑ i ∈ F, (Real.exp (-(lam i * p.1)) * lam i) • w i p.2 := by
      rw [evolution, map_sum]
      refine (map_sum (evalAt p.2) _ _).trans (Finset.sum_congr rfl fun i hi => ?_)
      rw [map_smul, hw i hi, smul_smul]
      rfl
    simp only [evolution_apply, h3, ← Finset.sum_neg_distrib, ← neg_smul, ← mul_neg]
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.smul_const ?_ _
    simpa using ((hasDerivAt_id p.1).const_mul (lam i)).neg.exp
  rw [Fin.sum_univ_succ, cylinderSymbol_zero, PropertyP.frameDeriv_cylinderFrame_zero h1, h2.deriv,
    hD, systemApply]
  simp only [cylinderSymbol_succ, PropertyP.frameDeriv_cylinderFrame_succ h1,
    ContinuousLinearMap.id_apply]
  abel

include hσ hA hT

/-- **Bernstein's inequality.** Sums of eigenvectors are bounded by their square means; the power
is half the dimension. -/
theorem exists_norm_sum_eigenvectors_le : ∃ C : ℝ, ∀ (Λ : ℝ) (ι : Type) (F : Finset ι)
    (w : ι → FrameFields e.isFrame P) (lam : ι → ℝ), 1 ≤ Λ →
      (∀ i ∈ F, T (w i) = lam i • w i ∧ |lam i| ≤ Λ) →
      ∀ y, ‖(∑ i ∈ F, w i) y‖ ≤ C * Λ ^ (3 / 2 : ℝ) * ‖∑ i ∈ F, w i‖ := by
  obtain ⟨C, hC, hstrip⟩ := exists_norm_le_strip e.isFrame
    (isDiracSymbol_cylinderSymbol hσ.skew hσ.clifford)
  obtain ⟨B, hB⟩ := (isCompact_univ (X := Y)).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  set D := C * Real.exp 2 * (1 + |B|) with hDC
  have hD0 : 0 < D := by positivity
  set c := min 1 (1 / (2 * D))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hcD : c * (2 * D) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨2 * C * Real.exp 2 * c ^ (-(3 / 2) : ℝ), fun Λ ι F w lam hΛ hw y => ?_⟩
  have hΛ0 : 0 < Λ := by linarith
  set r := c / Λ with hrc
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := div_le_one_of_le₀ (hc1.trans hΛ) hΛ0.le
  set x := evolution F w lam
  have hx0 : x 0 = ∑ i ∈ F, w i := Finset.sum_congr rfl fun i _ => by simp
  have hexp (i) (hi : i ∈ F) (t : ℝ) : Real.exp (-(lam i * t)) ≤ Real.exp (2 * Λ * |t|) := by
    refine Real.exp_le_exp.2 ((neg_le_abs _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ((hw i hi).2.trans (by linarith)) (abs_nonneg t)
  have hx (t : ℝ) : ‖x t‖ ≤ Real.exp (2 * Λ * |t|) * ‖x 0‖ := by
    rw [hx0]
    refine norm_sum_smul_le hT.isSymmetric (c := fun μ => Real.exp (-(μ * t)))
      (fun i hi => (hw i hi).1) (Real.exp_pos _).le fun i hi => ?_
    rw [Real.abs_exp]
    exact hexp i hi t
  let f (p : ℝ × Y) : ℝ := (Real.exp (2 * Λ * |p.1|))⁻¹ * ‖x p.1 p.2‖
  have hf : BddAbove (range f) := by
    choose R hR using fun i =>
      (isCompact_univ (X := Y)).exists_bound_of_continuousOn (w i).contMDiff.continuous.continuousOn
    refine ⟨∑ i ∈ F, R i, ?_⟩
    rintro _ ⟨p, rfl⟩
    refine (inv_mul_le_iff₀ (Real.exp_pos _)).2 ?_
    rw [evolution_apply, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    exact mul_le_mul (hexp i hi p.1) (hR i p.2 (mem_univ _)) (norm_nonneg _) (Real.exp_pos _).le
  set N := ⨆ p, f p
  have hN (p : ℝ × Y) : ‖x p.1 p.2‖ ≤ Real.exp (2 * Λ * |p.1|) * N :=
    (inv_mul_le_iff₀ (Real.exp_pos _)).1 (le_ciSup hf p)
  have hN0 : 0 ≤ N := Real.iSup_nonneg fun p => by positivity
  set Q := C * Real.exp 2 * ((r ^ 2)⁻¹ * √r * ‖x 0‖)
  have key (p : ℝ × Y) : f p ≤ N / 2 + Q := by
    obtain ⟨t, z⟩ := p
    have hE {s : ℝ} (hs : |s| < r) :
        Real.exp (2 * Λ * |t + s|) ≤ Real.exp (2 * Λ * |t|) * Real.exp 2 := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : Λ * r = c := by
        rw [hrc]
        field_simp
      nlinarith [abs_add_le t s]
    have h1 := hstrip (fun q => x (t + q.1) q.2) r
      ((1 + |B|) * (Real.exp (2 * Λ * |t|) * Real.exp 2 * N))
      (Real.exp (2 * Λ * |t|) * Real.exp 2 * ‖x 0‖) ?_ hr hr1 (by positivity) (fun q hq => ?_)
      (fun s hs => ?_) z
    · refine (inv_mul_le_iff₀ (Real.exp_pos _)).2 ?_
      simp only [add_zero] at h1
      refine h1.trans ?_
      have h2 : r * D ≤ 1 / 2 := by
        have : r ≤ c := div_le_self hc.le hΛ
        nlinarith
      calc _ = Real.exp (2 * Λ * |t|) * (r * D * N + Q) := by ring
        _ ≤ Real.exp (2 * Λ * |t|) * (N / 2 + Q) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_right h2 hN0]
    · simp only [x, evolution_add]
      exact (contMDiff_evolution F _ lam).of_le (by simp)
    · have h1 : ‖x (t + q.1) q.2‖ ≤ Real.exp (2 * Λ * |t|) * Real.exp 2 * N :=
        (hN (t + q.1, q.2)).trans (mul_le_mul_of_nonneg_right (hE hq) hN0)
      have h2 := sum_frameDeriv_evolution hD (F := F) (lam := lam)
        (w := fun i => Real.exp (-(lam i * t)) • w i) (fun i hi => by
          rw [map_smul, (hw i hi).1, smul_comm]) q
      simp only [← evolution_add] at h2
      have h3 : 0 ≤ |B| := abs_nonneg B
      refine ⟨h1.trans (le_mul_of_one_le_left (by positivity) (by linarith)), ?_⟩
      rw [h2, norm_neg]
      refine ((A q.2).le_opNorm _).trans (mul_le_mul ?_ h1 (norm_nonneg _) (by positivity))
      linarith [hB q.2 (mem_univ _), le_abs_self B]
    · have h1 := memLp_two_of_continuous e.isFrame (x (t + s)).contMDiff.continuous
      rw [← ENNReal.ofReal_toReal h1.eLpNorm_ne_top]
      refine ENNReal.ofReal_le_ofReal ?_
      refine (FrameFields.norm_eq (x (t + s))).symm.trans_le ((hx (t + s)).trans ?_)
      exact mul_le_mul_of_nonneg_right (hE hs) (norm_nonneg _)
  have hNQ : N ≤ 2 * Q := by
    have : Nonempty (ℝ × Y) := ⟨(0, y)⟩
    have := ciSup_le key
    linarith
  have h1 := hN (0, y)
  have h2 : (r ^ 2)⁻¹ * √r = c ^ (-(3 / 2) : ℝ) * Λ ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hr.le, ← Real.rpow_add hr, hrc,
      Real.div_rpow hc.le hΛ0.le]
    norm_num [Real.rpow_neg hΛ0.le]
  simp only [abs_zero, mul_zero, Real.exp_zero, one_mul, hx0] at h1
  refine (h1.trans hNQ).trans_eq ?_
  rw [← hx0]
  linear_combination 2 * C * Real.exp 2 * ‖x 0‖ * h2

end FurtherProofs.InstantonKnot

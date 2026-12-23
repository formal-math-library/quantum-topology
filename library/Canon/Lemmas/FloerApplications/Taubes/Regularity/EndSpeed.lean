/-
The speed of a holomorphic curve at its ends.
-/
import Canon.Lemmas.EmbeddedContact.Ends.EndCylinder
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes
import Canon.Lemmas.FloerApplications.Taubes.Frames.Potential
import Canon.Lemmas.FloerApplications.Taubes.Surface.Area
import Canon.Lemmas.FloerApplications.Taubes.Surface.SmoothField
import Canon.Lemmas.FloerApplications.Taubes.Surface.SobolevSolutions

/-!
# The speed of a curve at its ends

Near a puncture a holomorphic curve in a symplectisation is exponentially close to the cylinder over
a closed orbit, so its derivative in the direction of the coordinate of the end is exponentially
close to a constant multiple of the vertical vector.

## Main results

* `FarFloer.Taubes.exists_end_estimates`: the height and the derivative near a puncture.
* `FarFloer.Taubes.exists_metricLength_curveDeriv_le`: curves have bounded speed.
-/

universe u

open Complex EmbeddedContact Filter Manifold3 Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M}

section Length

theorem metricLength_smul (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M) (c : ℝ)
    (w : ℝ × Space) : metricLength α J x (c • w) = |c| * metricLength α J x w := by
  rw [metricLength, metricLength, map_smul, metricForm_comm hα hJ, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self_eq_abs]

theorem metricForm_self_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    (w w' : ℝ × Space) : metricForm α J x w w ≤
      2 * (metricForm α J x (w - w') (w - w') + metricForm α J x w' w') := by
  have h0 (u : ℝ × Space) : 0 ≤ metricForm α J x u u := by
    obtain rfl | h := eq_or_ne u 0
    · rw [map_zero]
    · exact (metricForm_self_pos hα hJ x h).le
  have h1 (u : ℝ × Space) (c : ℝ) : metricForm α J x (w - c • w') u =
      metricForm α J x w u - c * metricForm α J x w' u := by
    rw [metricForm_comm hα hJ, map_sub, map_smul, metricForm_comm hα hJ,
      metricForm_comm hα hJ x u w', smul_eq_mul]
  have h2 := h0 (w - (2 : ℝ) • w')
  have h3 := h1 (w - (1 : ℝ) • w') 1
  rw [one_smul] at h3
  rw [h1, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  rw [h3, map_sub, map_sub]
  linarith

theorem metricForm_complexLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    (w : ℝ × Space) (c : ℂ) : metricForm α J x (complexLine α J x w c) (complexLine α J x w c) =
      ‖c‖ ^ 2 * metricForm α J x w w := by
  nth_rw 2 [complexLine_apply]
  rw [map_add, map_smul, map_smul, metricForm_comm hα hJ, complexLine_apply,
    metricForm_comm hα hJ _ _ (complexStructure α J x w), map_add, map_add, map_smul, map_smul,
    map_smul, map_smul, metricForm_complexStructure_self hα hJ, metricForm_complexStructure hα hJ,
    metricForm_comm hα hJ x (complexStructure α J x w), metricForm_complexStructure_self hα hJ,
    ← normSq_eq_norm_sq, normSq_apply]
  simp only [smul_eq_mul]
  ring

theorem metricLength_complexLine (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M)
    (w : ℝ × Space) (c : ℂ) :
    metricLength α J x (complexLine α J x w c) = ‖c‖ * metricLength α J x w := by
  rw [metricLength, metricForm_complexLine hα hJ, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg c), metricLength]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On compact sets the vectors of a smooth map are bounded. -/
theorem exists_metricLength_mfderiv_le (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {Ψ : E → M} (hΨ : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ Ψ) {K : Set E} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ K, ∀ w : ℝ × E, metricLength α J (Ψ q)
      (w.1, (show E →L[ℝ] Space from mfderiv 𝓘(ℝ, E) (𝓡 3) Ψ q) w.2) ≤ C * ‖w‖ := by
  have hp : ProperSpace E := FiniteDimensional.proper_real E
  let D (q : E) : E →L[ℝ] Space := mfderiv 𝓘(ℝ, E) (𝓡 3) Ψ q
  have hf : ContMDiff 𝓘(ℝ, E × ℝ × E) (𝓡 3) ∞ fun q : E × ℝ × E => Ψ q.1 :=
    hΨ.comp contDiff_fst.contMDiff
  have h1 : ContMDiff 𝓘(ℝ, E × ℝ × E) (𝓡 3).tangent ∞
      fun q : E × ℝ × E => (⟨Ψ q.1, D q.1 q.2.2⟩ : TangentBundle (𝓡 3) M) := by
    have h2 : ContMDiff 𝓘(ℝ, E × ℝ × E) 𝓘(ℝ, E × ℝ × E).tangent ∞
        fun q : E × ℝ × E => (⟨q, (q.2.2, 0, 0)⟩ : TangentBundle 𝓘(ℝ, E × ℝ × E) (E × ℝ × E)) :=
      contMDiff_vectorSpace_iff_contDiff.2 (by fun_prop)
    have h3 := Manifold.contMDiffOn_mfderiv_along isOpen_univ hf.contMDiffOn h2.contMDiffOn
    refine (contMDiffOn_univ.1 h3).congr fun q => ?_
    have h4 : mfderiv 𝓘(ℝ, E × ℝ × E) (𝓡 3) (fun q : E × ℝ × E => Ψ q.1) q =
        (D q.1).comp (.fst ℝ E (ℝ × E)) :=
      ((hΨ.mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hasFDerivAt_fst (𝕜 := ℝ)).hasMFDerivAt).mfderiv
    rw [h4]
    rfl
  have h2 : Continuous fun q : E × ℝ × E => metricForm α J (Ψ q.1) (q.2.1, D q.1 q.2.2)
      (q.2.1, D q.1 q.2.2) := by
    have h3 := fun q => IsSmoothEndomorphism.contMDiffAt_along hJ.1 (h1 q)
    have h4 : ContMDiff 𝓘(ℝ, E × ℝ × E) 𝓘(ℝ, ℝ) ∞ fun q : E × ℝ × E =>
      α (Ψ q.1) (fun _ => D q.1 q.2.2) := fun q => hα.1.contMDiffAt_along (hf q) fun _ => h1 q
    have h5 : ContMDiff 𝓘(ℝ, E × ℝ × E) 𝓘(ℝ, ℝ) ∞ fun q : E × ℝ × E =>
      Manifold.extDeriv (𝓡 3) α (Ψ q.1) ![D q.1 q.2.2, J (Ψ q.1) (D q.1 q.2.2)] := fun q =>
        hα.1.extDeriv.contMDiffAt_along (hf q) fun i => by
          fin_cases i
          exacts [h1 q, h3 q]
    refine ((continuous_fst.comp continuous_snd).mul (continuous_fst.comp continuous_snd)).add
      ((h4.continuous.mul h4.continuous).add h5.continuous) |>.congr fun q => ?_
    refine Eq.symm ((metricForm_apply _ _ _).trans ?_)
    rw [contactCovector_apply]
    rfl
  obtain ⟨C, hC⟩ := ((hK.prod (isCompact_closedBall (0 : ℝ × E) 1)).image h2).bddAbove
  refine ⟨√C, Real.sqrt_nonneg C, fun q hq w => ?_⟩
  obtain rfl | hw := eq_or_ne w 0
  · have h3 := metricLength_smul hα hJ (Ψ q) 0 0
    simp only [zero_smul, abs_zero, zero_mul] at h3
    have h4 : ((0 : ℝ × E).1, D q (0 : ℝ × E).2) = (0 : ℝ × Space) := Prod.ext rfl (map_zero _)
    rw [norm_zero, mul_zero]
    exact (congrArg _ h4).trans_le h3.le
  · have h3 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have h4 : (w.1, D q w.2) = ‖w‖ • ((‖w‖⁻¹ • w).1, D q (‖w‖⁻¹ • w).2) := by
      refine Prod.ext ?_ ?_ <;> simp [h3]
    have h5 := metricLength_smul hα hJ (Ψ q) ‖w‖ ((‖w‖⁻¹ • w).1, D q (‖w‖⁻¹ • w).2)
    rw [← h4, abs_norm, mul_comm] at h5
    refine h5.trans_le (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hC ?_)) (norm_nonneg _))
    exact ⟨(q, ‖w‖⁻¹ • w), ⟨hq, by simp [norm_smul, h3]⟩, rfl⟩

end Length

variable {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {X : v.Domain → ℂ}
  {p : v.Domain}

/-- **The speed of a curve at its ends.**  At a puncture the height is nearly a multiple of the
coordinate of the end, and the derivative in the direction of that coordinate is nearly vertical. -/
theorem exists_end_estimates [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hX : IsSurfaceField v σ l X) (hp : p ∈ v.punctures) {C : Set M} {m : ℕ}
    (hC : v.IsEnd α p (σ p) C m) :
    ∃ T c δ K : ℝ, 0 < T ∧ 0 < δ ∧ ∀ᶠ z in 𝓝[≠] p,
      |(v.map z).1 - T * (endCoordinate v p (σ p) z).re| ≤ c ∧
      metricLength α J (v.map z).2
        (curveDeriv v z (conj (endTurn v p (σ p) (l p) z) * X z) - (T, 0)) ≤
          K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) := by
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  obtain ⟨Ψ, w, T, t₀, c, s₀, δ, hT, hδ, hΨ, -, hw, h⟩ :=
    Ends.exists_endCylinder hα hn hJ hv.2.2.2.2.1 hv.2.2.2.2.2.1 hC
  set s := σ p with hs
  have hss : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  let G (ζ : ℂ) : ℝ × ℝ := ((s : ℤ) * ζ.re, (s : ℤ) * ζ.im - t₀)
  let φ (ζ : ℂ) : ℝ × ℂ := ((G ζ).2, 0) + (w (G ζ)).2
  have hG (ζ : ℂ) : HasFDerivAt G ((((s : ℤ) : ℝ) • reCLM).prod (((s : ℤ) : ℝ) • imCLM)) ζ :=
    (reCLM.hasFDerivAt.const_mul _).prodMk ((imCLM.hasFDerivAt.const_mul _).sub_const _)
  have hmap (ζ : ℂ) (hζ : s₀ < (s : ℤ) * ζ.re) : v.map (endMap v p s ζ) =
      ((s : ℤ) * (T * ((G ζ).1 + c + (w (G ζ)).1)), Ψ (φ ζ)) := by
    refine Eq.trans (congrArg v.map ?_) (h (G ζ) hζ)
    have h1 : v.endPoint p 1 (Real.exp (-(2 * Real.pi * (G ζ).1)), (G ζ).2 + t₀) =
        endMap v p 1 ((s : ℤ) * ζ) := by
      rw [endMap]
      congr 2
      · simp [G]
      · simp [G]
    rw [h1, endMap_eq, endMap_eq]
    simp [mul_assoc]
  -- far out the error terms are small
  obtain ⟨C₁, hC₁0, hC₁⟩ := hw.fderiv.isBigO_zero.exists_nonneg
  obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 ((hw.eventually_contDiffAt.and
    (hC₁.bound)).and ((hw.tendsto hδ).norm.eventually_le_const
      (show ‖(0 : ℝ × ℝ × ℂ)‖ < 1 by simp))))
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_metricLength_mfderiv_le hα hJ hΨ
    (isCompact_closedBall (0 : ℝ × ℂ) (2 + |t₀|))
  obtain ⟨R', hκ, -⟩ := exists_isCoordinate_end hX hp (P := fun _ => True) (by simp)
  have key (ζ : ℂ) (h1 : R ≤ (s : ℤ) * ζ.re) (h2 : R' < (s : ℤ) * ζ.re)
      (h3 : s₀ < (s : ℤ) * ζ.re) (h4 : |ζ.im| ≤ 1) :
      |(v.map (endMap v p s ζ)).1 - T * ζ.re| ≤ T * (|c| + 1) ∧
      metricLength α J (v.map (endMap v p s ζ)).2 (curveDeriv v (endMap v p s ζ)
        (conj (exp (2 * Real.pi * l p * ζ.im * I)) * X (endMap v p s ζ)) - (T, 0)) ≤
          C₂ * ((T + 1) * C₁) * Real.exp (-δ * ((s : ℤ) * ζ.re)) := by
    obtain ⟨⟨hw1, hw2⟩, hw3⟩ := hR (G ζ).1 h1 (G ζ) rfl
    set κ := endMap v p s
    have hζ : κ ζ ∈ v.interior := hκ.mem_interior h2
    have hD := ((hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds h2)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    obtain ⟨D, hDe⟩ : ∃ D : ℂ →L[ℝ] ℂ, D = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ := ⟨_, rfl⟩
    have hD1 : D 1 = conj (exp (2 * Real.pi * l p * ζ.im * I)) * X (κ ζ) :=
      (congrArg (fun L : ℂ →L[ℝ] ℂ => L 1) hDe).trans ((hκ.mfderiv_apply h2 1).trans (one_mul _))
    have hvs := hv.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds hζ)
    have hev : ∀ᶠ ζ in 𝓝 ζ, s₀ < (s : ℤ) * ζ.re :=
      (isOpen_lt continuous_const (continuous_const.mul continuous_re)).mem_nhds h3
    -- the derivative of the error term
    obtain ⟨w', hw'⟩ : ∃ w', w' = fderiv ℝ w (G ζ) := ⟨_, rfl⟩
    have hwG : HasFDerivAt (fun ζ => w (G ζ)) (w'.comp _) ζ :=
      (hw' ▸ (hw1.differentiableAt (by simp)).hasFDerivAt).comp ζ (hG ζ)
    have h5 : v.heightDeriv (κ ζ) (D 1) = T + (s : ℤ) * (T * (w' ((s : ℤ), 0)).1) := by
      have e1 : HasFDerivAt (fun ζ => (v.map (κ ζ)).1) ((v.heightDeriv (κ ζ)).comp D) ζ :=
        hasMFDerivAt_iff_hasFDerivAt.1 (hDe ▸
          ((contMDiffAt_fst.comp _ hvs).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ hD)
      have e2 := (((((hG ζ).fst.add_const c).add hwG.fst).const_mul T).const_mul
        ((s : ℤ) : ℝ)).congr_of_eventuallyEq (hev.mono fun ζ hζ => congrArg Prod.fst (hmap ζ hζ))
      refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) (e1.unique e2)).trans ?_
      simp
      linear_combination T * hss
    have h6 : v.projDeriv (κ ζ) (D 1) =
        (show ℝ × ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (φ ζ)) (w' ((s : ℤ), 0)).2 := by
      have e1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun ζ => (v.map (κ ζ)).2) ζ
          ((v.projDeriv (κ ζ)).comp D) :=
        hDe ▸ ((contMDiffAt_snd.comp _ hvs).mdifferentiableAt (by simp)).hasMFDerivAt.comp ζ hD
      have e3 : HasFDerivAt φ _ ζ := ((hG ζ).snd.prodMk (hasFDerivAt_const (0 : ℂ) ζ)).add hwG.snd
      have e2 := ((hΨ.mdifferentiableAt (by simp) (x := φ ζ)).hasMFDerivAt.comp ζ
        e3.hasMFDerivAt).congr_of_eventuallyEq
          (hev.mono fun ζ hζ => congrArg Prod.snd (hmap ζ hζ))
      refine (congrArg (fun L : ℂ →L[ℝ] Space => L 1) (hasMFDerivAt_unique e1 e2)).trans ?_
      refine congrArg (show ℝ × ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Ψ (φ ζ)) ?_
      change (((s : ℤ) * (1 : ℂ).im, 0) : ℝ × ℂ) + (w' ((s : ℤ) * (1 : ℂ).re,
        (s : ℤ) * (1 : ℂ).im)).2 = _
      simp
    have hs1 : |((s : ℤ) : ℝ)| = 1 := by rcases Int.units_eq_one_or s with h | h <;> simp [h]
    refine ⟨?_, ?_⟩
    · have h7 : (v.map (κ ζ)).1 - T * ζ.re = (s : ℤ) * (T * (c + (w (G ζ)).1)) := by
        rw [hmap ζ h3]
        simp only [G]
        linear_combination T * ζ.re * hss
      rw [h7, abs_mul, hs1, one_mul, abs_mul, abs_of_pos hT]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
        (add_le_add_right ((norm_fst_le _).trans hw3) _)) hT.le
    · have h7 : φ ζ ∈ Metric.closedBall (0 : ℝ × ℂ) (2 + |t₀|) := by
        have h8 : ‖(((G ζ).2, 0) : ℝ × ℂ)‖ ≤ 1 + |t₀| := by
          rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          refine (abs_sub _ _).trans (add_le_add_left ?_ _)
          rwa [abs_mul, hs1, one_mul]
        rw [mem_closedBall_zero_iff]
        linarith [norm_add_le (((G ζ).2, 0) : ℝ × ℂ) (w (G ζ)).2, (norm_snd_le _).trans hw3]
      have h8 := hC₂ _ h7 ((s : ℤ) * (T * (w' ((s : ℤ), 0)).1), (w' ((s : ℤ), 0)).2)
      have h9 : ‖w' ((s : ℤ), 0)‖ ≤ C₁ * Real.exp (-δ * ((s : ℤ) * ζ.re)) := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← hw'] at hw2
        refine ((w'.le_opNorm _).trans_eq ?_).trans hw2
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, hs1, mul_one]
      have h10 : ‖((s : ℤ) * (T * (w' ((s : ℤ), 0)).1), (w' ((s : ℤ), 0)).2)‖ ≤
          (T + 1) * ‖w' ((s : ℤ), 0)‖ := by
        refine max_le ?_ ?_
        · rw [norm_mul, Real.norm_eq_abs, hs1, one_mul, norm_mul, Real.norm_of_nonneg hT.le]
          nlinarith [norm_fst_le (w' ((s : ℤ), 0)), norm_nonneg (w' ((s : ℤ), 0))]
        · nlinarith [norm_snd_le (w' ((s : ℤ), 0)), norm_nonneg (w' ((s : ℤ), 0))]
      rw [← hD1, congrArg Prod.snd (hmap ζ h3), mul_assoc, mul_assoc]
      refine (le_of_eq ?_).trans (h8.trans (mul_le_mul_of_nonneg_left (h10.trans
        (mul_le_mul_of_nonneg_left h9 (by positivity))) hC₂0))
      refine congrArg _ (Prod.ext ?_ ?_)
      · exact sub_eq_of_eq_add' h5
      · exact (sub_zero _).trans h6
  refine ⟨T, T * (|c| + 1), δ, C₂ * ((T + 1) * C₁), hT, hδ, ?_⟩
  have ht := tendsto_re_endCoordinate p s
  filter_upwards [ht.eventually_ge_atTop R, ht.eventually_gt_atTop R', ht.eventually_gt_atTop s₀,
    eventually_abs_re_endCoordinate p s, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (chart_source_mem_nhds ℂ p)] with z h1 h2 h3 h4 h5 h6
  have h7 := key (endCoordinate v p s z) h1 h2 h3 (abs_le.2 ?_)
  · rw [endMap_endCoordinate s h6 h5] at h7
    rw [h4]
    exact h7
  · have h8 := im_endCoordinate_mem v p s z
    exact ⟨by linarith [h8.1], by linarith [h8.2]⟩

/-- A curve has bounded speed. -/
theorem exists_metricLength_curveDeriv_le [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hv : v.IsCurve α J)
    (hX : IsSurfaceField v σ l X) (hC : ∀ p ∈ v.punctures, ∃ C m, v.IsEnd α p (σ p) C m) :
    ∃ K, ∀ z ∈ v.interior, metricLength α J (v.map z).2 (curveDeriv v z (X z)) ≤ K := by
  have : CompactSpace v.Domain := hv.1
  have : T2Space v.Domain := hv.2.1
  have : IsManifold 𝓘(ℂ) ω v.Domain := hv.2.2.2.1
  have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
  suffices h : ∃ K, ∀ z ∈ (univ : Set v.Domain), z ∈ v.interior →
      metricLength α J (v.map z).2 (curveDeriv v z (X z)) ≤ K from h.imp fun K h z => h z trivial
  refine isCompact_univ.induction_on ⟨0, fun z hz => hz.elim⟩
    (fun s t hst ⟨K, hK⟩ => ⟨K, fun z hz => hK z (hst hz)⟩)
    (fun s t ⟨K, hK⟩ ⟨K', hK'⟩ => ⟨max K K', fun z hz hzi => hz.elim
      (fun h => (hK z h hzi).trans (le_max_left _ _))
      fun h => (hK' z h hzi).trans (le_max_right _ _)⟩) fun p _ => ?_
  rw [nhdsWithin_univ]
  by_cases hp : p ∈ v.interior
  · have h1 := isSmoothAlong_curveDeriv isOpen_punctured hv.2.2.2.2.1 hX.contMDiffOn
    have h2 := (h1.contMDiffOn_metricForm hα hJ isOpen_punctured h1).continuousOn.continuousAt
      (isOpen_punctured.mem_nhds hp)
    exact ⟨_, h2.eventually_le_const (lt_add_one _), √_, fun z hz _ => Real.sqrt_le_sqrt hz⟩
  · obtain ⟨C, m, hC⟩ := hC p (not_not.1 hp)
    obtain ⟨T, c, δ, K, -, hδ, h⟩ := exists_end_estimates hα hn hJ hv hX (not_not.1 hp) hC
    refine ⟨{z | z ∈ v.interior → metricLength α J (v.map z).2 (curveDeriv v z (X z)) ≤
      √(2 * (|K| ^ 2 + T ^ 2))}, ?_, _, fun z hz => hz⟩
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz hzi
    have h1 : z ≠ p := fun h => hp (h ▸ hzi)
    obtain ⟨-, h2⟩ := hz h1
    set b := conj (endTurn v p (σ p) (l p) z)
    have h3 : ‖b‖ = 1 := by simp [b, norm_endTurn]
    have h4 : curveDeriv v z (b * X z) = complexLine α J (v.map z).2 (curveDeriv v z (X z)) b := by
      rw [curveDeriv_eq_complexLine hα hJ (hv.2.2.2.2.2.1 z hzi),
        curveDeriv_eq_complexLine hα hJ (hv.2.2.2.2.2.1 z hzi) (X z),
        complexLine_complexLine hα hJ]
    rw [← one_mul (metricLength _ _ _ _), ← h3, ← metricLength_complexLine hα hJ, ← h4]
    refine Real.sqrt_le_sqrt ((metricForm_self_le hα hJ _ _ (T, 0)).trans ?_)
    have h5 : metricForm α J (v.map z).2 (T, 0) (T, 0) = T ^ 2 := by
      rw [metricForm_apply, map_zero, mul_zero, zero_add, sq, add_eq_left]
      exact ContinuousAlternatingMap.map_coord_zero _ 0 rfl
    have h6 : K * Real.exp (-δ * |(endCoordinate v p (σ p) z).re|) ≤ |K| :=
      (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (by
        rw [Real.abs_exp, Real.exp_le_one_iff]
        nlinarith [abs_nonneg (endCoordinate v p (σ p) z).re])))
    rw [h5]
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      ((Real.sqrt_le_left (abs_nonneg K)).1 (h2.trans h6)) _) zero_le_two

end FarFloer.Taubes

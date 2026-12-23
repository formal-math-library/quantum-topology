/-
Small energy on small discs for maps of a part of the strip on which the taming form is exact.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.SmallDiscs

/-!
# Small discs in a part of the strip carry little energy

Let `u` be defined on the part of the closed strip in an open set `D`, let its derivative be bounded
by the values of `dθ₀` and of `dθ₁` on it, and let `θ₀` vanish on the velocities of the part of the
left edge in `D` and `θ₁` on those of the right one.  At a given distance from the boundary of `D`
the energy of `u` on discs tends to zero with their radius, uniformly in all such maps and sets.

## Main definitions

* `SeidelSmith.IsTamedOn θ B C D u`: the derivative of `u` is bounded by `curl θ` on `D`.

## Main results

* `SeidelSmith.IsTamedOn.exists_small_energy`: the uniform bound.
-/

open Set Filter MeasureTheory Metric FloerAnalysis FloerAnalysis.Cutoff
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The map `u` is twice continuously differentiable on the part of the closed strip in `D`, the
form `θ` has norm at most `B` on its values there, and the squares of its partial derivatives are at
most `C` times the value of the exterior derivative of `θ` on them. -/
structure IsTamedOn (θ : W → W →L[ℝ] ℝ) (B C : ℝ) (D : Set (ℝ × ℝ)) (u : ℝ × ℝ → W) : Prop where
  contDiffOn : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ ∩ D)
  norm_le : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D, ‖θ (u z)‖ ≤ B
  tamed : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ ∩ D,
    ‖fderiv ℝ u z (1, 0)‖ ^ 2 + ‖fderiv ℝ u z (0, 1)‖ ^ 2 ≤
      C * curl θ (u z) (fderiv ℝ u z (1, 0)) (fderiv ℝ u z (0, 1))

variable {θ : W → W →L[ℝ] ℝ} {B C : ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → W}

/-- The partial derivatives are continuous on the part of the closed strip. -/
theorem continuousOn_stripDeriv_inter (hD : IsOpen D)
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ ∩ D)) (ξ : ℝ × ℝ) :
    ContinuousOn (stripDeriv u ξ) (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :=
  ((hu.continuousOn_fderivWithin (uniqueDiffOn_Icc_prod_univ.inter hD) (by norm_num)).clm_apply
    (continuousOn_const (c := ξ))).congr fun z hz => by
      beta_reduce
      rw [stripDeriv, fderivWithin_inter (hD.mem_nhds hz.2)]

/-- The pullback of the exterior derivative of `θ` is continuous on the part of the closed strip. -/
theorem continuousOn_curl_inter (hD : IsOpen D) (hθ : ContDiff ℝ 1 θ)
    (hu : ContDiffOn ℝ 2 u (Icc (0 : ℝ) 1 ×ˢ univ ∩ D)) :
    ContinuousOn (fun z => curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z))
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) := by
  have h1 := (hθ.continuous_fderiv one_ne_zero).comp_continuousOn hu.continuousOn
  have hs := continuousOn_stripDeriv_inter hD hu (1, 0)
  have ht := continuousOn_stripDeriv_inter hD hu (0, 1)
  exact ((h1.clm_apply hs).clm_apply ht).sub ((h1.clm_apply ht).clm_apply hs)

/-- **Stokes' integrand** at a point of the open strip where the map is twice continuously
differentiable. -/
theorem curl_eq_of_contDiffAt (hθ : Differentiable ℝ θ) {z : ℝ × ℝ} (hu2 : ContDiffAt ℝ 2 u z)
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    (∀ ξ, DifferentiableAt ℝ (fun w => θ (u w) (stripDeriv u ξ w)) z) ∧
      curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) =
        fderiv ℝ (fun w => θ (u w) (stripDeriv u (0, 1) w)) z (1, 0) -
          fderiv ℝ (fun w => θ (u w) (stripDeriv u (1, 0) w)) z (0, 1) := by
  have hud : DifferentiableAt ℝ u z := hu2.differentiableAt (by norm_num)
  have hud2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev (ξ : ℝ × ℝ) : (fun w => θ (u w) (stripDeriv u ξ w)) =ᶠ[𝓝 z]
      fun w => θ (u w) (fderiv ℝ u w ξ) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hz] with w hw
    rw [stripDeriv_eq hw]
  have hder (ξ : ℝ × ℝ) : HasFDerivAt (fun w => θ (u w) (fderiv ℝ u w ξ))
      ((θ (u z)).comp ((fderiv ℝ (fderiv ℝ u) z).flip ξ) +
        ((fderiv ℝ θ (u z)).comp (fderiv ℝ u z)).flip (fderiv ℝ u z ξ)) z := by
    have h1 : HasFDerivAt (fun w => θ (u w)) ((fderiv ℝ θ (u z)).comp (fderiv ℝ u z)) z :=
      (hθ (u z)).hasFDerivAt.comp z hud.hasFDerivAt
    have h2 : HasFDerivAt (fun w => fderiv ℝ u w ξ) ((fderiv ℝ (fderiv ℝ u) z).flip ξ) z := by
      simpa using hud2.hasFDerivAt.clm_apply (hasFDerivAt_const ξ z)
    exact h1.clm_apply h2
  have hfd (ξ η : ℝ × ℝ) : fderiv ℝ (fun w => θ (u w) (stripDeriv u ξ w)) z η =
      θ (u z) (fderiv ℝ (fderiv ℝ u) z η ξ) +
        fderiv ℝ θ (u z) (fderiv ℝ u z η) (fderiv ℝ u z ξ) := by
    rw [(hev ξ).fderiv_eq, (hder ξ).fderiv]
    simp
  refine ⟨fun ξ => (hder ξ).differentiableAt.congr_of_eventuallyEq (hev ξ), ?_⟩
  rw [hfd, hfd, (hu2.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1), stripDeriv_eq hz,
    stripDeriv_eq hz, curl]
  ring

namespace IsTamedOn

/-- The bound on the partial derivatives holds up to the edges. -/
theorem sq_add_sq_le (h : IsTamedOn θ B C D u) (hD : IsOpen D) (hθ : ContDiff ℝ 1 θ) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :
    ‖stripDeriv u (1, 0) z‖ ^ 2 + ‖stripDeriv u (0, 1) z‖ ^ 2 ≤
      C * curl θ (u z) (stripDeriv u (1, 0) z) (stripDeriv u (0, 1) z) := by
  have hcl : z ∈ closure (Ioo (0 : ℝ) 1 ×ˢ univ ∩ D) := by
    rw [inter_comm]
    refine hD.inter_closure ⟨hz.2, ?_⟩
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact hz.1
  have hsub : Ioo (0 : ℝ) 1 ×ˢ univ ∩ D ⊆ Icc (0 : ℝ) 1 ×ˢ univ ∩ D :=
    inter_subset_inter_left _ (prod_mono Ioo_subset_Icc_self subset_rfl)
  refine ContinuousWithinAt.closure_le hcl
    ((((continuousOn_stripDeriv_inter hD h.contDiffOn _).norm.pow 2).add
      ((continuousOn_stripDeriv_inter hD h.contDiffOn _).norm.pow 2)) z hz |>.mono hsub)
    ((continuousOn_const.mul (continuousOn_curl_inter hD hθ h.contDiffOn)) z hz |>.mono hsub)
    fun w hw => ?_
  have := h.tamed w hw
  rwa [← stripDeriv_eq hw.1, ← stripDeriv_eq hw.1] at this

/-- The bound for discs about points of the left half of the strip. -/
theorem exists_small_energy_left {B C η δ : ℝ} (hB : 0 < B) (hC : 0 < C) (hη : 0 < η)
    (hδ : 0 < δ) :
    ∃ r > 0, ∀ {θ : W → W →L[ℝ] ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → W}, IsOpen D → ContDiff ℝ 1 θ →
      IsTamedOn θ B C D u →
      (∀ t : ℝ, (0, t) ∈ D → θ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0) →
      ∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D → ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨K, hK, hmain⟩ := exists_lintegral_le
  set A := 2 * C * (K * (B ^ 2 * C)) with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (A / η)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hA0 hη.le) hn
  have hAn : 2 * C * (K * (B ^ 2 * C) / n) ≤ η := by
    rw [← mul_div_assoc, ← hA, div_le_iff₀ hn0]
    rw [div_lt_iff₀ hη] at hn
    linarith
  set δ' := min δ (1 / 4) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by norm_num)
  set r : ℝ := δ' / 2 ^ n with hr
  have hr0 : 0 < r := by positivity
  have hrn : 2 ^ n * r = δ' := by rw [hr]; field_simp
  refine ⟨r / 2, by positivity, fun {θ D u} hD hθ hu hedge z hz hzD s hs => ?_⟩
  have hstrip : ∀ p ∈ halfDisc 0 z (2 ^ n * r),
      p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ D ∧ p.1 < 1 := by
    intro p hp
    rw [hrn] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := mem_Icc_of_distSq_le hδ0.le hp.2
    have h5 : p.1 ≤ 3 / 4 := by
      have := min_le_right δ (1 / 4)
      dsimp only at h3
      linarith [hz.1.2]
    refine ⟨⟨⟨⟨hp.1, by linarith⟩, mem_univ _⟩, hzD ?_⟩, by linarith⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    have := min_le_left δ (1 / 4)
    dsimp only at h1 h2 h3 h4
    constructor <;> constructor <;> linarith
  have hsub : halfDisc 0 z (2 ^ n * r) \ ∅ ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ D := fun p hp =>
    (hstrip p hp.1).1
  have hθu : ContinuousOn (fun w => θ (u w)) (Icc (0 : ℝ) 1 ×ˢ univ ∩ D) :=
    hθ.continuous.comp_continuousOn hu.contDiffOn.continuousOn
  have hcurl : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ D, ∀ ξ : ℝ × ℝ, ξ = (1, 0) ∨ ξ = (0, 1) →
      θ (u p) (stripDeriv u ξ p) ^ 2 ≤ B ^ 2 * C *
        curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p) := by
    intro p hp ξ hξ
    have h1 := hu.sq_add_sq_le hD hθ hp
    have h2 : ‖stripDeriv u ξ p‖ ^ 2 ≤
        C * curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p) := by
      rcases hξ with rfl | rfl <;>
        linarith [sq_nonneg ‖stripDeriv u (1, 0) p‖, sq_nonneg ‖stripDeriv u (0, 1) p‖]
    have h3 : |θ (u p) (stripDeriv u ξ p)| ≤ B * ‖stripDeriv u ξ p‖ :=
      ((θ (u p)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hu.norm_le p hp) (norm_nonneg _))
    calc θ (u p) (stripDeriv u ξ p) ^ 2 = |θ (u p) (stripDeriv u ξ p)| ^ 2 := (sq_abs _).symm
      _ ≤ (B * ‖stripDeriv u ξ p‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = B ^ 2 * ‖stripDeriv u ξ p‖ ^ 2 := by ring
      _ ≤ B ^ 2 * (C * curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hbound := hmain (a := 0) (C := B ^ 2 * C) (r := r) (c := z) (n := n) (Z := ∅)
    (e := fun p => curl θ (u p) (stripDeriv u (1, 0) p) (stripDeriv u (0, 1) p))
    (P := fun p => θ (u p) (stripDeriv u (1, 0) p)) (Q := fun p => θ (u p) (stripDeriv u (0, 1) p))
    (by positivity) hr0 (by exact_mod_cast hn0.ne') finite_empty
    ((hθu.clm_apply (continuousOn_stripDeriv_inter hD hu.contDiffOn _)).mono hsub)
    ((hθu.clm_apply (continuousOn_stripDeriv_inter hD hu.contDiffOn _)).mono hsub)
    ((continuousOn_curl_inter hD hθ hu.contDiffOn).mono hsub)
    (fun p hp hp0 => by
      obtain ⟨h1, h2⟩ := hstrip p hp.1
      have h3 : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨⟨hp0, h2⟩, mem_univ _⟩
      obtain ⟨h4, h5⟩ := curl_eq_of_contDiffAt (hθ.differentiable one_ne_zero)
        (hu.contDiffOn.contDiffAt (inter_mem (Icc_prod_univ_mem_nhds h3) (hD.mem_nhds h1.2))) h3
      exact ⟨h4 _, h4 _, h5⟩)
    (fun p hp => ⟨hcurl p (hsub hp) _ (Or.inl rfl), hcurl p (hsub hp) _ (Or.inr rfl)⟩)
    (fun p hp hp0 => by
      have hpD := (hsub hp).2
      obtain ⟨p1, p2⟩ := p
      obtain rfl : p1 = 0 := hp0
      exact hedge p2 hpD)
  have hsubset : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s ⊆
      halfDisc 0 z r ∩ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
    intro p hp
    refine ⟨⟨hp.1.1.1.le, ?_⟩, hp.1⟩
    have hd := (mem_closedBall.1 hp.2).trans hs
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hd
    have h1 := sq_le_sq' (by linarith [abs_nonneg (p.1 - z.1)]) hd.1
    have h2 := sq_le_sq' (by linarith [abs_nonneg (p.2 - z.2)]) hd.2
    rw [sq_abs] at h1 h2
    simp only [distSq]
    nlinarith
  have hrle : r ≤ 2 ^ n * r := le_mul_of_one_le_left hr0.le (one_le_pow₀ one_le_two)
  have hball : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s ⊆ D := fun p hp =>
    (hstrip p ⟨(hsubset hp).1.1, (hsubset hp).1.2.trans (pow_le_pow_left₀ hr0.le hrle 2)⟩).1.2
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∩ closedBall z s) :=
    (measurableSet_Ioo.prod MeasurableSet.univ).inter measurableSet_closedBall
  calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2)
      ≤ ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (2 * C) *
          ENNReal.ofReal (curl θ (u w) (stripDeriv u (1, 0) w) (stripDeriv u (0, 1) w)) := by
        refine setLIntegral_mono' hmeas fun w hw => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((sq_norm_le_of_plane _).trans ?_)
        have := hu.tamed w ⟨hw.1, hball hw⟩
        rw [← stripDeriv_eq hw.1, ← stripDeriv_eq hw.1] at this ⊢
        linarith
    _ ≤ ENNReal.ofReal (2 * C) * ∫⁻ w in halfDisc 0 z r,
          ENNReal.ofReal (curl θ (u w) (stripDeriv u (1, 0) w) (stripDeriv u (0, 1) w)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (lintegral_mono_set fun p hp => (hsubset hp).1) _
    _ ≤ ENNReal.ofReal (2 * C) * ENNReal.ofReal (K * (B ^ 2 * C) / n) :=
        mul_le_mul_right hbound _
    _ ≤ ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hAn

/-- The reversed map is tamed with the same constants. -/
theorem comp_stripReverse (h : IsTamedOn θ B C D u) :
    IsTamedOn θ B C (stripReverse ⁻¹' D) (u ∘ stripReverse) where
  contDiffOn := h.contDiffOn.comp (contDiff_const.sub contDiff_id).contDiffOn
    fun _ hz => ⟨stripReverse_mem hz.1, hz.2⟩
  norm_le z hz := h.norm_le _ ⟨stripReverse_mem hz.1, hz.2⟩
  tamed z hz := by
    have := h.tamed _ ⟨stripReverse_mem_interior hz.1, hz.2⟩
    simpa [fderiv_comp_stripReverse, curl] using this

/-- **Small discs carry little energy**, uniformly in the maps of parts of the strip, at a given
distance from the boundaries of these parts. -/
theorem exists_small_energy {B C η δ : ℝ} (hB : 0 < B) (hC : 0 < C) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ r > 0, ∀ {θ₀ θ₁ : W → W →L[ℝ] ℝ} {D : Set (ℝ × ℝ)} {u : ℝ × ℝ → W}, IsOpen D →
      ContDiff ℝ 1 θ₀ → ContDiff ℝ 1 θ₁ → IsTamedOn θ₀ B C D u → IsTamedOn θ₁ B C D u →
      (∀ t : ℝ, (0, t) ∈ D → θ₀ (u (0, t)) (stripDeriv u (0, 1) (0, t)) = 0) →
      (∀ t : ℝ, (1, t) ∈ D → θ₁ (u (1, t)) (stripDeriv u (0, 1) (1, t)) = 0) →
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D → ∀ s ≤ r,
        ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (‖fderiv ℝ u w‖ ^ 2) ≤
          ENNReal.ofReal η := by
  obtain ⟨r, hr, hmain⟩ := exists_small_energy_left (W := W) hB hC hη hδ
  refine ⟨r, hr, fun {θ₀ θ₁ D u} hD hθ₀ hθ₁ h₀ h₁ he₀ he₁ z hz hzD s hs => ?_⟩
  rcases le_or_gt z.1 (1 / 2) with hz1 | hz1
  · exact hmain hD hθ₀ h₀ he₀ z ⟨⟨hz.1.1, hz1⟩, hz.2⟩ hzD s hs
  have hσfst (w : ℝ × ℝ) : (stripReverse w).1 = 1 - w.1 := rfl
  have hdist (v w : ℝ × ℝ) : dist (stripReverse v) w = dist v (stripReverse w) := by
    rw [dist_eq_norm, dist_eq_norm, ← norm_neg]
    congr 1
    simp only [stripReverse]
    abel
  have hcont : Continuous stripReverse := continuous_const.sub continuous_id
  have hball : closedBall (stripReverse z) δ ⊆ stripReverse ⁻¹' D := fun w hw =>
    hzD (by rw [mem_closedBall, hdist]; exact hw)
  have key := hmain (hD.preimage hcont) hθ₁ h₁.comp_stripReverse (fun t ht => ?_) (stripReverse z)
    ⟨⟨by rw [hσfst]; linarith [hz.1.2], by rw [hσfst]; linarith⟩, mem_univ _⟩ hball s hs
  · have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hmp : MeasurePreserving stripReverse (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_sub_left volume _
    have hemb : MeasurableEmbedding stripReverse :=
      (Homeomorph.subLeft ((1 : ℝ), (0 : ℝ))).measurableEmbedding
    have hpre : stripReverse ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) =
        Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall (stripReverse z) s := by
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true,
        mem_closedBall, hdist, hσfst]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre]
    simpa only [fderiv_comp_stripReverse, norm_neg] using key
  · have hmem : ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by simp
    have hrev : stripReverse ((0 : ℝ), t) = ((1 : ℝ), -t) := by simp [stripReverse]
    have ht' : ((1 : ℝ), -t) ∈ D := by rwa [mem_preimage, hrev] at ht
    have hdu : DifferentiableWithinAt ℝ u (Icc (0 : ℝ) 1 ×ˢ univ) (stripReverse (0, t)) := by
      rw [← differentiableWithinAt_inter (hD.mem_nhds ht)]
      exact h₁.contDiffOn.differentiableOn (by norm_num) _ ⟨stripReverse_mem hmem, ht⟩
    have hd := (hdu.hasFDerivWithinAt.comp ((0 : ℝ), t)
        (hasFDerivAt_stripReverse _).hasFDerivWithinAt fun _ hw => stripReverse_mem hw).fderivWithin
      (uniqueDiffOn_Icc_prod_univ _ hmem)
    rw [stripDeriv, hd, Function.comp_apply, hrev]
    simpa [stripDeriv] using he₁ (-t) ht'

end IsTamedOn

end SeidelSmith

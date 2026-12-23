import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.RimField

/-!
# Moved paths arrive from the same side

A map that keeps orientations and carries the circle to itself forwards carries a path that
arrives from the left side of the drawing to one that does so as well: to first order it multiplies
the distance from the rim by a positive factor.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.eventually_side_map`: the arrival
  of the moved path. -/

noncomputable section

open Set Filter Complex FloerAnalysis HeegaardFloer HeegaardFloer.CurveFamily

open scoped Manifold ContDiff Topology ComplexConjugate

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- Two maps of positive determinant that carry one vector clockwise along two rims have
proportional radial parts. -/
theorem exists_re_conj_map_eq {L L' : ℂ →L[ℝ] ℂ} (hL : 0 < L.det) (hL' : 0 < L'.det) {v e e' : ℂ}
    (hv : v ≠ 0) {ρ ρ' : ℝ} (hρ : ρ < 0) (hρ' : ρ' < 0) (h : L v = ρ * I * e)
    (h' : L' v = ρ' * I * e') :
    ∃ κ > 0, ∀ w : ℂ, (conj e' * L' w).re = κ * (conj e * L w).re := by
  have key : ∀ (T : ℂ →L[ℝ] ℂ) (f : ℂ) (q : ℝ), T v = q * I * f →
      -(q * (conj f * T (v * I)).re) = T.det * normSq v ∧ q * (conj f * T v).re = 0 :=
    fun T f q hT => by
    have h1 := im_conj_map_mul_map T v (v * I)
    rw [hT, map_mul, map_mul, conj_ofReal, conj_I, mul_assoc, mul_assoc, im_ofReal_mul, neg_mul,
      neg_im, mul_neg, I_mul_im, ← mul_assoc (conj v), mul_comm (conj v) v, mul_conj, im_ofReal_mul,
      I_im, mul_one] at h1
    refine ⟨h1, ?_⟩
    rw [hT, show conj f * ((q : ℂ) * I * f) = (q : ℂ) * (I * (f * conj f)) by ring, mul_conj,
      re_ofReal_mul, I_mul_re, ofReal_im, neg_zero, mul_zero, mul_zero]
  obtain ⟨hW, hV⟩ := key L e ρ h
  obtain ⟨hW', hV'⟩ := key L' e' ρ' h'
  have hn : 0 < normSq v := normSq_pos.2 hv
  have hpos : ∀ {d q R : ℝ}, 0 < d → q < 0 → -(q * R) = d * normSq v → 0 < R :=
    fun {d q R} hd hq e => by nlinarith [mul_pos hd hn]
  have hR := hpos hL hρ hW
  have hR' := hpos hL' hρ' hW'
  refine ⟨(conj e' * L' (v * I)).re / (conj e * L (v * I)).re, div_pos hR' hR, fun w => ?_⟩
  have hsplit : ∀ (T : ℂ →L[ℝ] ℂ) (f : ℂ), (conj f * T w).re =
      (w / v).re * (conj f * T v).re + (w / v).im * (conj f * T (v * I)).re := fun T f => by
    conv_lhs => rw [show w = (w / v).re • v + (w / v).im • (v * I) by
      rw [real_smul, real_smul, show ((w / v).re : ℂ) * v + ((w / v).im : ℂ) * (v * I) =
        v * (((w / v).re : ℂ) + ((w / v).im : ℂ) * I) by ring, re_add_im, mul_div_cancel₀ _ hv]]
    rw [map_add, map_smul, map_smul, mul_add, add_re, mul_smul_comm, mul_smul_comm, smul_re,
      smul_re, smul_eq_mul, smul_eq_mul]
  rw [hsplit L' e', hsplit L e, (mul_eq_zero.1 hV).resolve_left hρ.ne,
    (mul_eq_zero.1 hV').resolve_left hρ'.ne]
  field_simp
  ring

/-- Two first order approximations along a radius: the second displacement points outwards. -/
private theorem radial_pos {L L' : ℂ →L[ℝ] ℂ} {e e' e₁ u Δ X : ℂ} {r κ k η lam : ℝ} (hr : 0 < r)
    (hκ : 0 < κ) (hk : 0 < k) (hlam : 0 < lam) (hη : 0 < η) (hη1 : η ≤ 1) (hηk : η * (2 * k) ≤ 1)
    (hB : η * (8 * k * (r * (κ + 1) + ‖L'‖ + 1)) ≤ κ * r) (her : ‖e‖ = r) (he'r : ‖e'‖ = r)
    (hprop : ∀ w, (conj e' * L' w).re = κ * (conj e * L w).re) (hKw : ∀ w, ‖w‖ ≤ k * ‖L w‖)
    (hu : ‖u‖ = 1) (hre : r / 2 ≤ (conj e * u).re) (s₁ : ‖lam • u - L Δ‖ ≤ η * ‖Δ‖)
    (s₂ : ‖X - L' Δ‖ ≤ η * ‖Δ‖) (he₁ : ‖e₁ - e'‖ ≤ η) :
    0 < (conj e₁ * X).re := by
  have h2 : ‖L Δ‖ ≤ lam + η * ‖Δ‖ := by
    refine (norm_le_norm_add_norm_sub' (L Δ) (lam • u)).trans ?_
    rw [norm_smul, hu, Real.norm_eq_abs, abs_of_pos hlam, mul_one, norm_sub_rev]
    exact add_le_add le_rfl s₁
  have hΔ : ‖Δ‖ ≤ 2 * k * lam := by
    nlinarith [hKw Δ, mul_le_mul_of_nonneg_left h2 hk.le, norm_nonneg Δ]
  have hD : ‖X‖ ≤ (‖L'‖ + 1) * ‖Δ‖ := by
    have := norm_le_norm_add_norm_sub' X (L' Δ)
    nlinarith [L'.le_opNorm Δ, mul_le_mul_of_nonneg_right hη1 (norm_nonneg Δ)]
  have hb : ∀ {f v : ℂ} {b c : ℝ}, ‖f‖ ≤ b → ‖v‖ ≤ c → |(conj f * v).re| ≤ b * c :=
    fun {f v b c} hf hv => by
      refine (abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_conj]
      exact mul_le_mul hf hv (norm_nonneg _) ((norm_nonneg _).trans hf)
  have h4 := hb her.le s₁
  rw [mul_sub, sub_re, mul_smul_comm, smul_re, smul_eq_mul] at h4
  have h3 : lam * (r / 2) - r * (η * ‖Δ‖) ≤ (conj e * L Δ).re := by
    linarith [(abs_le.1 h4).2, mul_le_mul_of_nonneg_left hre hlam.le]
  have h6 := hb he'r.le s₂
  rw [mul_sub, sub_re, hprop] at h6
  have h7 := hb he₁ hD
  rw [map_sub, sub_mul, sub_re] at h7
  have h8 := mul_le_mul_of_nonneg_left h3 hκ.le
  have h9 := mul_le_mul_of_nonneg_left hΔ
    (show 0 ≤ η * (r * (κ + 1) + ‖L'‖ + 1) by positivity)
  have h10 := mul_le_mul_of_nonneg_right hB hlam.le
  nlinarith [(abs_le.1 h6).1, (abs_le.1 h7).1, mul_pos (mul_pos hκ hr) hlam]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}

namespace CutDrawing

/-- **A moved path arrives from the same side.** -/
theorem eventually_side_map (C : CutDrawing z D a σ stem β) (ha : IsCurveFamily a) (i : Fin n)
    {φ : S → S} (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ) (hφo : IsOrientationPreservingOn φ univ)
    {H : ℝ → ℝ} {θ l : ℝ} (hH : ∀ x, φ (a i (Circle.exp x)) = a i (Circle.exp (H x)))
    (hd : HasDerivAt H l θ) (hl : 0 < l) {δ : ℝ → S} (hδ : Continuous δ)
    (h1 : δ 1 = a i (Circle.exp θ))
    (hside : ∀ᶠ t in 𝓝[<] (1 : ℝ), δ t ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (δ t) - C.centre (sideA i)‖) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), φ (δ t) ∈ C.sideSet (sideA i) ∧
      C.radius (sideA i) < ‖C.sideMap (sideA i) (φ (δ t)) - C.centre (sideA i)‖ := by
  set ψ := C.sideMap (sideA i)
  set P := C.centre (sideA i)
  set r := C.radius (sideA i)
  have hr0 : 0 < r := C.radius_pos _
  set p := a i (Circle.exp θ)
  have hmem : ∀ u, a i u ∈ C.sideSet (sideA i) := fun u => (C.range_subset i (mem_range_self u)).1
  have hrim : ∀ u, ‖ψ (a i u) - P‖ = r := fun u =>
    (C.sideA_rim i _ (hmem u)).2 (mem_range_self u)
  have hψat : ∀ u, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ (a i u) := fun u =>
    (C.sideMap_smooth _).contMDiffAt ((C.isOpen_sideSet _).mem_nhds (hmem u))
  set ψ' := ψ ∘ φ
  have hψ'at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ' p :=
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ (φ p) from by rw [hH θ]; exact hψat _).comp p (hφ p)
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ p with hLd
  set L' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ' p with hL'd
  set e := ψ p - P
  set e' := ψ' p - P
  set v := velocity (a i) (Circle.exp θ)
  have hdet : 0 < L.det := C.sideMap_preserves _ p (hmem _)
  have hdet' : 0 < L'.det := by
    rw [hL'd, mfderiv_comp p ((show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 ψ (φ p) from by
        rw [hH θ]; exact hψat _).mdifferentiableAt (by simp))
      ((hφ p).mdifferentiableAt (by simp))]
    refine lt_of_lt_of_eq (mul_pos (C.sideMap_preserves (sideA i) (φ p) (by rw [hH θ]; exact hmem _))
      (hφo p (mem_univ _))) ?_
    exact (LinearMap.det_comp _ _).symm
  obtain ⟨ρ, hρ, hLv⟩ := C.exists_rim_speed ha i θ
  obtain ⟨ρ₁, hρ₁, hLv₁⟩ := C.exists_rim_speed ha i (H θ)
  have hL'v : L' v = ((l * ρ₁ : ℝ) : ℂ) * I * e' := by
    have d₁ := hasDerivAt_comp_circle (ha.contMDiff i) θ hψ'at
    have d₂ : HasDerivAt (fun y => ψ' (a i (Circle.exp y))) _ θ :=
      ((hasDerivAt_comp_circle (ha.contMDiff i) (H θ) (hψat _)).scomp θ hd).congr_of_eventuallyEq
        (Eventually.of_forall fun y => congrArg ψ (hH y))
    refine (d₁.unique d₂).trans ?_
    rw [hLv₁, real_smul]
    simp only [e', ψ', Function.comp_apply, p, hH θ]
    push_cast
    ring
  obtain ⟨κ, hκ, hprop⟩ := exists_re_conj_map_eq hdet hdet' (ha.velocity_ne_zero i _) hρ
    (mul_neg_of_pos_of_neg hl hρ₁) hLv hL'v
  obtain ⟨K, hK0, hK⟩ := (L : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith
    (LinearMap.equivOfDetNeZero (L : ℂ →ₗ[ℝ] ℂ) hdet.ne').ker
  have hKw : ∀ w : ℂ, ‖w‖ ≤ K * ‖L w‖ := fun w => by simpa using hK.le_mul_dist w 0
  set κ' : ℝ := (K : ℝ) + 1
  have hK' : 0 < κ' := by positivity
  have hKw' : ∀ w : ℂ, ‖w‖ ≤ κ' * ‖L w‖ := fun w =>
    (hKw w).trans (mul_le_mul_of_nonneg_right (by simp [κ']) (norm_nonneg _))
  set η := min (min 1 (1 / (2 * κ'))) (κ * r / (8 * κ' * (r * (κ + 1) + ‖L'‖ + 1)))
  have hη : 0 < η := by positivity
  -- the point of the rim on the same radius
  have hexists : ∀ w : ℂ, r < ‖w - P‖ → ∃ u, ψ (a i u) = P + (r / ‖w - P‖ : ℝ) • (w - P) :=
    fun w hw => exists_eq_of_loopTurns_ne_zero (G := fun u => ψ (a i u))
      ((C.sideMap_smooth _).continuousOn.comp_continuous (ha.continuous i) hmem) hrim hr0
      (by rw [C.turns_sideA]; decide) (by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr0 (hr0.trans hw)),
          div_mul_cancel₀ _ (hr0.trans hw).ne'])
  choose g hg using hexists
  classical
  set y₀ : ℝ → Circle := fun t => if h : r < ‖ψ (δ t) - P‖ then g _ h else 1
  set F := 𝓝[<] (1 : ℝ)
  have hy : Tendsto δ F (𝓝 p) := h1 ▸ hδ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hψc : ContinuousAt ψ p := (hψat _).continuousAt
  have hw : Tendsto (fun t => ψ (δ t) - P) F (𝓝 e) := (hψc.tendsto.comp hy).sub_const P
  have her : ‖e‖ = r := hrim _
  have hnorm : Tendsto (fun t => ‖ψ (δ t) - P‖) F (𝓝 r) := her ▸ hw.norm
  have hg0 : Tendsto (fun t => ψ (a i (y₀ t))) F (𝓝 (ψ p)) := by
    have h2 : Tendsto (fun t => P + (r / ‖ψ (δ t) - P‖ : ℝ) • (ψ (δ t) - P)) F (𝓝 (ψ p)) := by
      have := ((tendsto_const_nhds (x := r)).div hnorm hr0.ne').smul hw
      simpa [e, div_self hr0.ne'] using this.const_add P
    refine h2.congr' (hside.mono fun t ht => ?_)
    simp only [y₀, dif_pos ht.2, hg]
  have hemb : Topology.IsInducing fun u => ψ (a i u) :=
    ((((C.sideMap_smooth _).continuousOn.comp_continuous (ha.continuous i) hmem)).isClosedEmbedding
      ((C.sideMap_injOn _).comp (ha.injective i).injOn (fun u _ => hmem u) |>.mono (subset_univ _)
        |> injOn_univ.1)).isEmbedding.isInducing
  have hy₀ : Tendsto y₀ F (𝓝 (Circle.exp θ)) := hemb.tendsto_nhds_iff.2 hg0
  have hq : Tendsto (fun t => a i (y₀ t)) F (𝓝 p) := ((ha.continuous i).tendsto _).comp hy₀
  -- first order
  set χ := chartAt ℂ p
  have hpχ : p ∈ χ.source := mem_chart_source ℂ p
  have strict : ∀ (f : S → ℂ), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f p →
      ∀ M : ℂ →L[ℝ] ℂ, M = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p →
      ∀ᶠ t in F, ‖f (δ t) - f (a i (y₀ t)) - M (χ (δ t) - χ (a i (y₀ t)))‖ ≤
          η * ‖χ (δ t) - χ (a i (y₀ t))‖ := fun f hf M hM => by
    have hh : ContDiffAt ℝ 1 (f ∘ χ.symm) (χ p) := by
      obtain ⟨-, e⟩ := contMDiffAt_iff.1 hf
      simpa [χ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using e
    have eD : fderiv ℝ (f ∘ χ.symm) (χ p) = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f p : ℂ →L[ℝ] ℂ) := by
      rw [(hf.mdifferentiableAt (by simp)).mfderiv]
      simp [χ, writtenInExtChartAt, Function.comp_def, chartAt_self_eq]
    have hp2 : Tendsto (fun t => (χ (δ t), χ (a i (y₀ t)))) F (𝓝 (χ p, χ p)) :=
      ((χ.continuousAt hpχ).tendsto.comp hy).prodMk_nhds ((χ.continuousAt hpχ).tendsto.comp hq)
    filter_upwards [hp2.eventually ((hh.hasStrictFDerivAt one_ne_zero).isLittleO.def hη),
      hy.eventually (χ.open_source.mem_nhds hpχ), hq.eventually (χ.open_source.mem_nhds hpχ)]
      with t ht h2 h3
    rw [eD.trans hM.symm] at ht
    simpa [χ, (chartAt ℂ p).left_inv h2, (chartAt ℂ p).left_inv h3] using ht
  have hrad : Tendsto (fun t => (conj e * ((‖ψ (δ t) - P‖⁻¹ : ℝ) • (ψ (δ t) - P))).re) F
      (𝓝 r) := by
    have h2 := (hnorm.inv₀ hr0.ne').smul hw
    have h3 : (conj e * ((r⁻¹ : ℝ) • e)).re = r := by
      rw [mul_smul_comm, smul_re, smul_eq_mul, ← normSq_eq_conj_mul_self, ofReal_re,
        normSq_eq_norm_sq, show ‖e‖ = r from hrim _]
      field_simp
    have h4 := (Complex.continuous_re.tendsto _).comp (h2.const_mul (conj e))
    rwa [h3] at h4
  have hψ'y₀ : Tendsto (fun t => ψ' (a i (y₀ t)) - P) F (𝓝 e') :=
    ((hψ'at.continuousAt).tendsto.comp hq).sub_const P
  have hin : ∀ᶠ t in F, φ (δ t) ∈ C.sideSet (sideA i) :=
    ((hφ.continuous.tendsto p).comp hy).eventually
      ((C.isOpen_sideSet _).mem_nhds (show φ p ∈ _ by rw [hH θ]; exact hmem _))
  filter_upwards [hside, hin, strict ψ (hψat _) L hLd, strict ψ' hψ'at L' hL'd,
    hrad.eventually_const_le (half_lt_self hr0),
    hψ'y₀.eventually (Metric.ball_mem_nhds _ hη)] with t ht hin' s₁ s₂ hre he₁
  refine ⟨hin', ?_⟩
  set lam := ‖ψ (δ t) - P‖ - r
  have hlam : 0 < lam := sub_pos.2 ht.2
  set Δ := χ (δ t) - χ (a i (y₀ t))
  set N := ‖ψ (δ t) - P‖
  have hN : N ≠ 0 := (hr0.trans ht.2).ne'
  have hdiff : ψ (δ t) - ψ (a i (y₀ t)) = lam • ((N⁻¹ : ℝ) • (ψ (δ t) - P)) := by
    simp only [y₀, dif_pos ht.2, hg, real_smul, lam, N]
    have hN' : (‖ψ (δ t) - P‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hN
    push_cast
    field_simp
    ring
  have hone : ‖(N⁻¹ : ℝ) • (ψ (δ t) - P)‖ = 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (hr0.trans ht.2), inv_mul_cancel₀ hN]
  rw [hdiff] at s₁
  set e₁ := ψ' (a i (y₀ t)) - P
  set Dd := ψ' (δ t) - ψ' (a i (y₀ t))
  have he₁r : ‖e₁‖ = r := by
    obtain ⟨x, hx⟩ := Circle.exp_surjective (y₀ t)
    simp only [e₁, ψ', Function.comp_apply, ← hx, hH x, hrim]
  have he'r : ‖e'‖ = r := by simp only [e', ψ', Function.comp_apply, p, hH θ, hrim]
  have hpos : 0 < (conj e₁ * Dd).re := radial_pos hr0 hκ hK' hlam hη
    ((min_le_left _ _).trans (min_le_left _ _))
    ((le_div_iff₀ (by positivity)).1 ((min_le_left _ _).trans (min_le_right _ _)))
    ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)) her he'r hprop hKw' hone hre s₁ s₂
    (mem_ball_iff_norm.1 he₁).le
  have hfin : r ^ 2 < ‖ψ (φ (δ t)) - P‖ ^ 2 := by
    rw [show ψ (φ (δ t)) - P = e₁ + Dd by simp only [e₁, Dd, ψ', Function.comp_apply]; ring,
      ← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq e₁, he₁r]
    have : (e₁ * conj Dd).re = (conj e₁ * Dd).re := by
      rw [← conj_re, map_mul, conj_conj, mul_comm]
    nlinarith [normSq_nonneg Dd]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hfin

end CutDrawing

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end

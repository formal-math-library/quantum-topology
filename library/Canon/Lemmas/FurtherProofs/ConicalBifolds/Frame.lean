/-
Conical charts of bifolds along smooth surfaces have two axes.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldCone
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Square
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Conical charts along smooth surfaces

In the coordinates of a chart the points with a local group are those where two axes vanish.  Across
three or four axes they are three or more half planes with a common edge, and a square carries them
to half planes with a common edge.  So if the singular set is a smooth surface, the local group
changes two axes only.

## Main definition

* `FurtherProofs.ConicalBifolds.IsFrame`: squares whose fibres are the orbits of a local group.

## Main result

* `FurtherProofs.ConicalBifolds.IsFrame.card_le_two`: there are two axes along smooth surfaces.
-/

open scoped ContDiff Topology
open Set Function Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.ConicalBifolds

/-- Two functions which start at zero and end on the same side of it have a common value in
between. -/
private theorem exists_eq_of_mul_pos {σ σ' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hσ : ContinuousOn σ (Icc 0 ε)) (hσ' : ContinuousOn σ' (Icc 0 ε)) (h0 : σ 0 = 0)
    (h0' : σ' 0 = 0) (h : 0 < σ ε * σ' ε) : ∃ t ∈ Ioc 0 ε, ∃ t' ∈ Ioc 0 ε, σ t = σ' t' := by
  wlog hp : 0 < σ ε generalizing σ σ'
  · have hn : σ ε < 0 := (not_lt.1 hp).lt_of_ne fun e => by simp [e] at h
    obtain ⟨t, ht, t', ht', e⟩ := this hσ.neg hσ'.neg (by simp [h0]) (by simp [h0'])
      (by simpa using h) (by simpa using hn)
    exact ⟨t, ht, t', ht', neg_injective e⟩
  have hp' : 0 < σ' ε := pos_of_mul_pos_right h hp.le
  wlog hle : σ ε ≤ σ' ε generalizing σ σ'
  · obtain ⟨t, ht, t', ht', e⟩ := this hσ' hσ h0' h0 (by rwa [mul_comm]) hp' hp (not_le.1 hle).le
    exact ⟨t', ht', t, ht, e.symm⟩
  obtain ⟨t, ht, e⟩ := intermediate_value_Icc hε.le hσ' ⟨h0'.trans_le hp.le, hle⟩
  refine ⟨ε, ⟨hε, le_rfl⟩, t, ⟨ht.1.lt_of_ne fun h1 => ?_, ht.2⟩, e.symm⟩
  rw [← h1, h0'] at e
  exact hp.ne e

/-- **There is no tripod in the plane** which meets each ray from the origin at most once. -/
private theorem false_of_tripod {z : Fin 3 → ℝ → ℂ} (hz : ∀ l, Continuous (z l))
    (h1 : ∀ l, z l 0 = 1) (h : ∀ l l' t t' (μ : ℝ), l ≠ l' → 0 < t → 0 ≤ t' → 0 < μ →
      z l t ≠ μ * z l' t') : False := by
  obtain ⟨ε, hε, hre⟩ : ∃ ε > 0, ∀ t ∈ Icc 0 ε, ∀ l, 0 < (z l t).re := by
    have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l, 0 < (z l t).re := eventually_all.2 fun l =>
      (Complex.continuous_re.comp (hz l)).continuousAt.eventually_const_lt (by simp [h1])
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨ε / 2, half_pos hε, fun t ht => h3 ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  let σ (l : Fin 3) (t : ℝ) : ℝ := (z l t).im / (z l t).re
  have hσ (l) : ContinuousOn (σ l) (Icc 0 ε) :=
    (Complex.continuous_im.comp (hz l)).continuousOn.div
      (Complex.continuous_re.comp (hz l)).continuousOn fun t ht => (hre t ht l).ne'
  have hσ0 (l) : σ l 0 = 0 := by simp [σ, h1]
  -- equal slopes are on one ray
  have key {l l' t t'} (hl : l ≠ l') (ht : t ∈ Ioc 0 ε) (ht' : t' ∈ Icc 0 ε) :
      σ l t ≠ σ l' t' := fun e => by
    have h2 := hre t ⟨ht.1.le, ht.2⟩ l
    have h3 := hre t' ht' l'
    refine h l l' t t' ((z l t).re / (z l' t').re) hl ht.1 ht'.1 (div_pos h2 h3)
      (Complex.ext ?_ ?_)
    · rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ h3.ne']
    · rw [Complex.im_ofReal_mul, div_mul_eq_mul_div, mul_div_assoc]
      exact ((congrArg ((z l t).re * ·) e).symm.trans (mul_div_cancel₀ _ h2.ne')).symm
  have hneg {l l'} (hl : l ≠ l') : σ l ε * σ l' ε < 0 := by
    have h0 {l l' : Fin 3} (hl : l ≠ l') : σ l ε ≠ 0 := fun e =>
      key hl ⟨hε, le_rfl⟩ ⟨le_rfl, hε.le⟩ (e.trans (hσ0 l').symm)
    refine (not_lt.1 fun h2 => ?_).lt_of_ne (mul_ne_zero (h0 hl) (h0 hl.symm))
    obtain ⟨t, ht, t', ht', e⟩ := exists_eq_of_mul_pos hε (hσ l) (hσ l') (hσ0 l) (hσ0 l') h2
    exact key hl ht ⟨ht'.1.le, ht'.2⟩ e
  have h2 := hneg (l := 0) (l' := 1) (by decide)
  have h3 := hneg (l := 1) (l' := 2) (by decide)
  have h4 := hneg (l := 0) (l' := 2) (by decide)
  nlinarith [mul_pos_of_neg_of_neg h2 h3, sq_nonneg (σ 1 ε), mul_nonneg (sq_nonneg (σ 1 ε))
    (neg_nonneg.2 h4.le)]

variable {n : ℕ} {J : Finset (Fin n)}

/-- The half turn of the axes `k` and `l`. -/
private def halfTurn (k l : Fin n) : Fin n → ℤˣ := Pi.mulSingle k (-1) * Pi.mulSingle l (-1)

private theorem halfTurn_mem {k l : Fin n} (hk : k ∈ J) (hl : l ∈ J) :
    halfTurn k l ∈ signGroup J := by
  refine ⟨fun m hm => ?_, by simp [halfTurn, Finset.prod_mul_distrib]⟩
  have hmk : m ≠ k := fun e => hm (e ▸ hk)
  have hml : m ≠ l := fun e => hm (e ▸ hl)
  simp [halfTurn, hmk, hml]

private theorem signAct_halfTurn {k l : Fin n} (hkl : k ≠ l) {x : Coord n} (hk : x k = 0)
    (hl : x l = 0) (t : ℝ) : signAct (halfTurn k l) (x + t • EuclideanSpace.single k 1) =
      x + -t • EuclideanSpace.single k 1 := by
  ext m
  by_cases hmk : m = k
  · subst hmk
    simp [signAct, halfTurn, hkl, hk]
  · by_cases hml : m = l
    · subst hml
      simp [signAct, halfTurn, hmk, hl]
    · simp [signAct, halfTurn, hmk, hml]

/-- Coordinates on the vectors across the axes on which a map to the complex numbers vanishes. -/
private theorem exists_coordinates {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] {L : Coord n →L[ℝ] ℂ} (hL : Surjective L)
    (h : ∀ v, L (along J v) = 0) (hJ : J.card = Module.finrank ℝ T + 2) :
    ∃ Θ : Coord n →L[ℝ] T, ∀ v, along J v = 0 → L v = 0 → Θ v = 0 → v = 0 := by
  let ι : (J → ℝ) →ₗ[ℝ] Coord n :=
    { toFun := fun a => WithLp.toLp 2 fun k => if hk : k ∈ J then a ⟨k, hk⟩ else 0
      map_add' := fun a b => by
        ext k
        by_cases hk : k ∈ J <;> simp [hk]
      map_smul' := fun r a => by
        ext k
        by_cases hk : k ∈ J <;> simp [hk] }
  let ρ : Coord n →ₗ[ℝ] J → ℝ := LinearMap.pi fun k => (EuclideanSpace.proj k.1).toLinearMap
  have hι (v) : ι (ρ v) = v - along J v := by
    ext k
    by_cases hk : k ∈ J <;> simp [ι, ρ, along_apply, stretch, hk]
  let N : (J → ℝ) →ₗ[ℝ] ℂ := L.toLinearMap.comp ι
  have hN (v) : N (ρ v) = L v := by
    change L (ι (ρ v)) = L v
    rw [hι, map_sub, h, sub_zero]
  have h1 : Module.finrank ℝ (LinearMap.ker N) = Module.finrank ℝ T := by
    have h2 := N.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 fun c => (hL c).imp' ρ fun v hv => (hN v).trans hv, finrank_top,
      Complex.finrank_real_complex, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hJ,
      add_comm] at h2
    exact add_right_cancel h2
  obtain ⟨Θ, hΘ⟩ := (LinearEquiv.ofFinrankEq _ _ h1).toLinearMap.exists_extend
  refine ⟨(Θ.comp ρ).toContinuousLinearMap, fun v hv hLv hΘv => ?_⟩
  have h2 : Θ (ρ v) = LinearEquiv.ofFinrankEq _ _ h1 ⟨ρ v, (hN v).trans hLv⟩ :=
    LinearMap.congr_fun hΘ (⟨ρ v, (hN v).trans hLv⟩ : LinearMap.ker N)
  have h3 : ρ v = 0 := congrArg Subtype.val
    ((LinearEquiv.map_eq_zero_iff _).1 (h2.symm.trans hΘv))
  have h4 := hι v
  rw [h3, map_zero, hv, sub_zero] at h4
  exact h4.symm

/-- Taylor's formula of the first order. -/
private theorem exists_taylor {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {f : E → E'} (hf : ContDiffAt ℝ 2 f 0) :
    ∃ C, ∀ᶠ y in 𝓝 0, ‖f y - f 0 - fderiv ℝ f 0 y‖ ≤ C * ‖y‖ ^ 2 := by
  obtain ⟨K, t, ht, hK⟩ := (hf.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hf.eventually (by simp)))
  refine ⟨K, Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun y hy => ?_⟩⟩
  have h0 : (0 : E) ∈ Metric.ball 0 δ := Metric.mem_ball_self hδ
  have hseg := (convex_ball (0 : E) δ).segment_subset h0 hy
  have h := (convex_segment (0 : E) y).norm_image_sub_le_of_norm_fderiv_le' (f := f)
    (φ := fderiv ℝ f 0) (C := K * ‖y‖)
    (fun z hz => (show ContDiffAt ℝ 2 f z from (hb (hseg hz)).2).differentiableAt two_ne_zero)
    (fun z hz => (hK.norm_sub_le (hb (hseg hz)).1 (hb h0).1).trans (by
      gcongr
      simpa using norm_sub_le_of_mem_segment hz))
    (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
  rwa [sub_zero, mul_assoc, ← pow_two] at h

/-- The map `q` is a square across the axes in `J`, and in the coordinates `φ`, with the inverse
`g`, its fibres are the orbits of the even sign changes of these axes. -/
structure IsFrame (J : Finset (Fin n)) (q φ g : Coord n → Coord n) (D : Coord n ≃L[ℝ] Coord n) :
    Prop where
  square : IsSquareAcross J q
  continuousAt : ∀ᶠ v in 𝓝 0, ContinuousAt q v
  hasFDerivAt : HasFDerivAt φ (D : Coord n →L[ℝ] Coord n) 0
  hasFDerivAt_inverse : HasFDerivAt g (D.symm : Coord n →L[ℝ] Coord n) (φ 0)
  inverse_apply : g (φ 0) = 0
  apply_zero : ∀ k ∈ J, φ 0 k = 0
  eventually_signAct : ∀ᶠ y in 𝓝 (φ 0), ∀ s ∈ signGroup J, q (g (signAct s y)) = q (g y)
  exists_signAct : ∃ U ∈ 𝓝 (0 : Coord n), ∀ v ∈ U, ∀ v' ∈ U, q v = q v' →
    ∃ s : Fin n → ℤˣ, φ v' = signAct s (φ v)

namespace IsFrame

variable {q φ g : Coord n → Coord n} {D : Coord n ≃L[ℝ] Coord n} (h : IsFrame J q φ g D)
include h

/-- The derivative of the square in the first coordinates. -/
theorem hasFDerivAt_comp :
    HasFDerivAt (q ∘ g) ((along J).comp (D.symm : Coord n →L[ℝ] Coord n)) (φ 0) :=
  HasFDerivAt.comp (φ 0) (h.inverse_apply.symm ▸ hasFDerivAt_square h.square)
    h.hasFDerivAt_inverse

/-- The axes in `J` are across the singular points. -/
theorem along_symm_single (hJ : 1 < J.card) {k : Fin n} (hk : k ∈ J) :
    along J (D.symm (EuclideanSpace.single k 1)) = 0 := by
  obtain ⟨l, hl, hlk⟩ := Finset.exists_mem_ne hJ k
  set e : Coord n := EuclideanSpace.single k 1
  have h1 (c : ℝ) : HasDerivAt (fun t : ℝ => q (g (φ 0 + (c * t) • e)))
      (c • along J (D.symm e)) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => φ 0 + (c * t) • e) (c • e) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul c).smul_const e).const_add (φ 0)
    have h3 := h.hasFDerivAt_comp
    rw [show φ 0 = φ 0 + (c * 0) • e by simp] at h3
    exact (h3.comp_hasDerivAt (0 : ℝ) h2).congr_deriv
      (by simp : _ = c • along J (D.symm e))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), q (g (φ 0 + (-1 * t) • e)) = q (g (φ 0 + (1 * t) • e)) := by
    have hc : Continuous fun t : ℝ => φ 0 + (1 * t) • e := by fun_prop
    filter_upwards [(hc.tendsto' 0 (φ 0) (by simp)).eventually h.eventually_signAct] with t ht
    rw [← ht _ (halfTurn_mem hk hl), signAct_halfTurn hlk.symm (h.apply_zero k hk)
      (h.apply_zero l hl), one_mul, neg_one_mul]
  have h3 := ((h1 (-1)).congr_of_eventuallyEq (h2.mono fun _ h => h.symm)).unique (h1 1)
  ext m
  have h4 := congrArg (fun v : Coord n => v m) h3
  simp only [neg_smul, one_smul, PiLp.neg_apply] at h4
  rw [PiLp.zero_apply]
  linarith

/-- The axes in `J` are across the singular points. -/
theorem along_symm (hJ : 1 < J.card) {v : Coord n} (hv : along J v = 0) :
    along J (D.symm v) = 0 := by
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_smul, map_smul]
  by_cases hk : k ∈ J
  · rw [h.along_symm_single hJ hk, smul_zero]
  · rw [along_eq_zero_iff.1 hv k hk, zero_smul]

/-- Two vectors across the axes with the same square differ by a change of signs. -/
theorem exists_signAct_of_eq {v v' : Coord n} (hv : along J v = 0) (hv' : along J v' = 0)
    (e : q v = q v') : ∃ s : Fin n → ℤˣ, D v' = signAct s (D v) := by
  obtain ⟨U, hU, hφ⟩ := h.exists_signAct
  have hd (v : Coord n) : HasDerivAt (fun t : ℝ => φ (t • v)) (D v) 0 := by
    have h1 := h.hasFDerivAt
    rw [← zero_smul ℝ v] at h1
    exact (h1.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
      (by simp : _ = D v)
  have hc (v : Coord n) : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
      nhdsWithin_le_nhds
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ s : Fin n → ℤˣ, φ (t • v') = signAct s (φ (t • v)) := by
    filter_upwards [hc v hU, hc v' hU, self_mem_nhdsWithin] with t ht ht' ht0
    refine hφ _ ht _ ht' ?_
    rw [square_smul h.square hv (le_of_lt ht0), square_smul h.square hv' (le_of_lt ht0), e]
  obtain ⟨s, hs⟩ : ∃ s : Fin n → ℤˣ, ∃ᶠ t : ℝ in 𝓝[>] 0, φ (t • v') = signAct s (φ (t • v)) := by
    by_contra! h2
    obtain ⟨t, ht, s, hs⟩ := ((eventually_all.2 h2).and h1).exists
    exact ht s hs
  refine ⟨s, by_contra fun hne => hs ?_⟩
  have h2 : HasDerivAt (fun t : ℝ => φ (t • v') - BifoldCone.signMap s (φ (t • v)))
      (D v' - BifoldCone.signMap s (D v)) 0 :=
    (hd v').sub ((BifoldCone.signMap s).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd v))
  rw [← BifoldCone.coe_signMap, ← sub_eq_zero] at hne
  filter_upwards [(h2.eventually_ne hne (c := 0)).filter_mono (nhdsGT_le_nhdsNE 0)] with t ht ht'
  rw [ht', ← BifoldCone.coe_signMap, sub_self] at ht
  exact ht rfl

/-- A square is continuous at the vectors across the axes. -/
theorem continuousAt_of_along {v : Coord n} (hv : along J v = 0) : ContinuousAt q v := by
  have hc (r : ℝ) : Continuous (stretch J r) := by
    simp only [funext (stretch_eq J r)]
    fun_prop
  have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨r, h2, hr⟩ := ((h1.eventually h.continuousAt).and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  have h3 : q = stretch J (r ^ 2)⁻¹ ∘ q ∘ stretch J r := funext fun w => by
    rw [comp_apply, comp_apply, h.square.2.1 r hr0.le]
    ext k
    by_cases hk : k ∈ J <;> simp [stretch, hk, hr0.ne']
  rw [← stretch_eq_smul hv] at h2
  rw [h3]
  exact (hc _).continuousAt.comp (h2.comp (hc r).continuousAt)

variable {F : Coord n → ℂ} (hF : ContDiffAt ℝ 2 F 0) (hJ : 1 < J.card)
  (hF0 : ∀ᶠ y in 𝓝 (φ 0), ∀ k ∈ J, ∀ l ∈ J, k ≠ l → y k = 0 → y l = 0 → F (q (g y)) = 0)
include hF hJ hF0

/-- The derivative of an equation of the singular points vanishes along them. -/
theorem fderiv_along (v : Coord n) : fderiv ℝ F 0 (along J v) = 0 := by
  have h0 : (q ∘ g) (φ 0) = 0 := by rw [comp_apply, h.inverse_apply, square_zero h.square]
  have h1 : HasFDerivAt (F ∘ q ∘ g)
      ((fderiv ℝ F 0).comp ((along J).comp (D.symm : Coord n →L[ℝ] Coord n))) (φ 0) :=
    HasFDerivAt.comp (φ 0) (h0.symm ▸ (hF.differentiableAt two_ne_zero).hasFDerivAt)
      h.hasFDerivAt_comp
  have h2 (k : Fin n) : fderiv ℝ F 0 (along J (D.symm (EuclideanSpace.single k 1))) = 0 := by
    by_cases hk : k ∈ J
    · rw [h.along_symm_single hJ hk, map_zero]
    set e : Coord n := EuclideanSpace.single k 1
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hJ
    rw [show φ 0 = φ 0 + (0 : ℝ) • e by simp] at h1
    have h3 := (h1.comp_hasDerivAt (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (φ 0))).congr_deriv
        (by simp : _ = fderiv ℝ F 0 (along J (D.symm e)))
    refine h3.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    have hc : Continuous fun t : ℝ => φ 0 + t • e := by fun_prop
    filter_upwards [(hc.tendsto' 0 (φ 0) (by simp)).eventually hF0] with t ht
    have h4 {m} (hm : m ∈ J) : (φ 0 + t • e) m = 0 := by
      have : m ≠ k := fun h => hk (h ▸ hm)
      simp [e, h.apply_zero m hm, this]
    exact ht a ha b hb hab (h4 ha) (h4 hb)
  have h3 (w : Coord n) : fderiv ℝ F 0 (along J (D.symm w)) = 0 := by
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [h2]
  simpa using h3 (D v)

/-- The derivative of an equation of the singular points vanishes on their squares. -/
theorem fderiv_square {v : Coord n} (hv : along J v = 0) {k l : Fin n} (hk : k ∈ J) (hl : l ∈ J)
    (hkl : k ≠ l) (hk0 : v k = 0) (hl0 : v l = 0) : fderiv ℝ F 0 (q (D.symm v)) = 0 := by
  let c (r : ℝ) : Coord n := φ 0 + r • v
  have hc : HasDerivAt c v 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (φ 0)).congr_deriv (one_smul ℝ v)
  have hc0 : φ 0 = c 0 := by simp [c]
  -- the points of a curve of singular points, stretched to a fixed size
  let V (r : ℝ) : Coord n := stretch J r⁻¹ (g (c r))
  have h1 : Tendsto V (𝓝[>] 0) (𝓝 (D.symm v)) := by
    have h2 := (hc0 ▸ h.hasFDerivAt_inverse).comp_hasDerivAt (0 : ℝ) hc
    have h3 := h2.tendsto_slope_zero_right
    have h4 : Tendsto (g ∘ c) (𝓝[>] 0) (𝓝 0) := by
      have := h2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [comp_apply, ← hc0, h.inverse_apply] at this
    have h5 := (((along J).continuous.tendsto 0).comp h4).add
      (h3.sub (((along J).continuous.tendsto _).comp h3))
    simp only [ContinuousLinearEquiv.coe_coe, h.along_symm hJ hv, map_zero, zero_add,
      sub_zero] at h5
    refine h5.congr fun r => ?_
    simp [V, stretch_eq, ← hc0, h.inverse_apply, smul_sub]
  have h2 : Tendsto (fun r => r⁻¹ • q (g (c r))) (𝓝[>] 0) (𝓝 0) := by
    have h3 := ((hc0 ▸ h.hasFDerivAt_comp).comp_hasDerivAt (0 : ℝ) hc).tendsto_slope_zero_right
    simpa [h.along_symm hJ hv, ← hc0, h.inverse_apply, square_zero h.square] using h3
  obtain ⟨C, hC⟩ := exists_taylor hF
  have h3 : F 0 = 0 := by
    have := hF0.self_of_nhds k hk l hl hkl (h.apply_zero k hk) (h.apply_zero l hl)
    rwa [h.inverse_apply, square_zero h.square] at this
  have h4 : Tendsto ((q ∘ g) ∘ c) (𝓝[>] 0) (𝓝 0) := by
    have := ((hc0 ▸ h.hasFDerivAt_comp).comp_hasDerivAt (0 : ℝ) hc).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [← hc0, h.inverse_apply, square_zero h.square] using this
  have h5 : ∀ᶠ r in 𝓝[>] 0, ‖fderiv ℝ F 0 (q (V r))‖ ≤ C * ‖r⁻¹ • q (g (c r))‖ ^ 2 := by
    have h6 := hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rw [← hc0] at h6
    filter_upwards [h4.eventually hC, h6.eventually hF0, self_mem_nhdsWithin] with r h7 h8 hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    have h9 : q (g (c r)) = stretch J (r ^ 2) (q (V r)) := by
      rw [← h.square.2.1 r (le_of_lt hr)]
      congr 1
      ext m
      by_cases hm : m ∈ J <;> simp [V, stretch, hm, hr0]
    rw [comp_apply, comp_apply, h8 k hk l hl hkl (by simp [c, h.apply_zero k hk, hk0])
      (by simp [c, h.apply_zero l hl, hl0]), h3, sub_zero, zero_sub, norm_neg] at h7
    have h10 : fderiv ℝ F 0 (q (g (c r))) = r ^ 2 • fderiv ℝ F 0 (q (V r)) := by
      rw [h9, stretch_eq, map_add, map_smul, map_sub, h.fderiv_along hF hJ hF0, zero_add, sub_zero]
    rw [h10, norm_smul, norm_pow, mul_comm] at h7
    rw [norm_smul, norm_inv, mul_pow, inv_pow, mul_left_comm, ← div_eq_inv_mul]
    exact (le_div_iff₀ (by positivity)).2 h7
  have h6 := ((h2.norm.pow 2).const_mul C)
  rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h6
  exact tendsto_nhds_unique (((fderiv ℝ F 0).continuous.continuousAt.comp
    (h.continuousAt_of_along (h.along_symm hJ hv))).tendsto.comp h1) (squeeze_zero_norm' h5 h6)

/-- There are no three axes. -/
private theorem false_of_three {b : Coord n} {a : Fin 3 → Fin n} (ha : Injective a)
    (haJ : ∀ l, a l ∈ J) (hb : along J b = 0) (hba : ∀ l, b (a l) = 0) {H : Coord n → ℂ}
    (hH : Continuous H) (h1 : H (q (D.symm b)) = 1) (hH' : ∀ u u', along J u = 0 → along J u' = 0 →
      fderiv ℝ F 0 u = 0 → fderiv ℝ F 0 u' = 0 → ∀ μ : ℝ, 0 < μ → H u = μ * H u' →
        ∃ ν : ℝ, 0 ≤ ν ∧ u = ν ^ 2 • u') : False := by
  let c (l : Fin 3) (t : ℝ) : Coord n := b + t • EuclideanSpace.single (a l) 1
  have hc (l t) : along J (c l t) = 0 := along_eq_zero_iff.2 fun k hk => by
    have h2 : k ≠ a l := fun e => hk (e ▸ haJ l)
    simp [c, along_eq_zero_iff.1 hb k hk, h2]
  have hca {l l'} (hl : l' ≠ l) (t) : c l t (a l') = 0 := by
    simp [c, hba, ha.ne hl]
  have hs (l t) : fderiv ℝ F 0 (q (D.symm (c l t))) = 0 :=
    h.fderiv_square hF hJ hF0 (hc l t) (haJ (l + 1)) (haJ (l + 2))
      (ha.ne (by revert l; decide)) (hca (by revert l; decide) t) (hca (by revert l; decide) t)
  refine false_of_tripod (z := fun l t => H (q (D.symm (c l t)))) (fun l => ?_) (fun l => ?_)
    fun l l' t t' μ hl ht ht' hμ e => ?_
  · refine continuous_iff_continuousAt.2 fun t => hH.continuousAt.comp
      (ContinuousAt.comp (h.continuousAt_of_along (h.along_symm hJ (hc l t))) ?_)
    fun_prop
  · simpa [c] using h1
  · have h2 (l t) : along J (q (D.symm (c l t))) = 0 :=
      (along_square h.square _).trans (h.along_symm hJ (hc l t))
    obtain ⟨ν, hν, h3⟩ := hH' _ _ (h2 l t) (h2 l' t') (hs l t) (hs l' t') μ hμ e
    rw [← square_smul h.square (h.along_symm hJ (hc l' t')) hν] at h3
    obtain ⟨s, h4⟩ := h.exists_signAct_of_eq (h.along_symm hJ (hc l t))
      (by rw [map_smul, h.along_symm hJ (hc l' t'), smul_zero]) h3
    have h5 := congrArg (fun v : Coord n => v (a l)) h4
    rw [map_smul, D.apply_symm_apply, D.apply_symm_apply] at h5
    simp [signAct, c, hba, ha.eq_iff, hl, ht.ne'] at h5

/-- **Along a smooth surface there are two axes.** -/
theorem card_le_two (hs : Surjective (fderiv ℝ F 0)) (h4 : J.card ≤ 4) : J.card ≤ 2 := by
  have hF' := h.fderiv_along hF hJ hF0
  by_contra! h3
  obtain h3 | h3 : J.card = 3 ∨ J.card = 4 := by omega
  · obtain ⟨Θ, hΘ⟩ := exists_coordinates (T := ℝ) hs hF' (by simpa using h3)
    let e := J.equivFinOfCardEq h3
    refine h.false_of_three hF hJ hF0 (b := 0) (a := fun l => e.symm l)
      (Subtype.val_injective.comp e.symm.injective) (fun l => (e.symm l).2) (map_zero _)
      (fun l => rfl) (H := fun u => 1 + Complex.I * Θ u) (by fun_prop)
      (by simp [square_zero h.square]) fun u u' hu hu' hLu hLu' μ hμ e => ⟨1, zero_le_one, ?_⟩
    have h5 : 1 = μ := by simpa using congrArg Complex.re e
    have h6 : Θ u = μ * Θ u' := by simpa using congrArg Complex.im e
    rw [← h5, one_mul] at h6
    rw [one_pow, one_smul, ← sub_eq_zero]
    exact hΘ _ (by rw [map_sub, hu, hu', sub_zero]) (by rw [map_sub, hLu, hLu', sub_zero])
      (by rw [map_sub, h6, sub_self])
  · obtain ⟨Θ, hΘ⟩ := exists_coordinates (T := ℂ) hs hF'
      (by rw [Complex.finrank_real_complex, h3])
    let e := J.equivFinOfCardEq h3
    let b : Coord n := EuclideanSpace.single (e.symm 0 : Fin n) 1
    have he {l l'} (hl : l ≠ l') : (e.symm l : Fin n) ≠ e.symm l' :=
      Subtype.val_injective.ne (e.symm.injective.ne hl)
    have hb : along J b = 0 := along_eq_zero_iff.2 fun k hk => by
      have h5 : k ≠ e.symm 0 := fun h => hk (h ▸ (e.symm 0).2)
      simp [b, h5]
    have hb' {l} (hl : l ≠ 0) : b (e.symm l) = 0 := by simp [b, he hl]
    have h5 : Θ (q (D.symm b)) ≠ 0 := fun h5 => by
      have h6 := hΘ _ ((along_square h.square _).trans (h.along_symm hJ hb))
        (h.fderiv_square hF hJ hF0 hb (e.symm 1).2 (e.symm 2).2 (he (by decide))
          (hb' (by decide)) (hb' (by decide))) h5
      have h7 := h.square.2.2.1 (D.symm b)
      rw [← along_apply, h.along_symm hJ hb, h6, sub_zero, sub_zero, norm_zero, eq_comm,
        pow_eq_zero_iff two_ne_zero, norm_eq_zero, ContinuousLinearEquiv.map_eq_zero_iff] at h7
      simp [b] at h7
    refine h.false_of_three hF hJ hF0 (b := b) (a := fun l => e.symm l.succ)
      (fun l l' hl => Fin.succ_injective _ (not_not.1 fun h => he h hl))
      (fun l => (e.symm l.succ).2) hb (fun l => hb' (Fin.succ_ne_zero l))
      (H := fun u => Θ u / Θ (q (D.symm b))) (by fun_prop) (div_self h5)
      fun u u' hu hu' hLu hLu' μ hμ e => ⟨√μ, Real.sqrt_nonneg _, ?_⟩
    rw [mul_div_assoc', div_left_inj' h5, ← Complex.real_smul, ← map_smul] at e
    rw [Real.sq_sqrt hμ.le, ← sub_eq_zero]
    exact hΘ _ (by rw [map_sub, map_smul, hu, hu', smul_zero, sub_zero])
      (by rw [map_sub, map_smul, hLu, hLu', smul_zero, sub_zero]) (by rw [map_sub, e, sub_self])

end IsFrame

end FurtherProofs.ConicalBifolds

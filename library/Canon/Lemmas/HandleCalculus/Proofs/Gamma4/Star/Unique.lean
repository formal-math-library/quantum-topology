/-
Two star-like values of one ball are equivalent.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Star.Existence

/-!
# Star-like values are unique

A loop of star-like balls at the round ball, lifted to diffeomorphisms from the identity, ends in
a marking equivalent to the identity: the slices are normalised by a motion of the disc, and a
contraction turns the loop into one of balls crossed outwards by the rays, which are carried
radially. So the star-like value does not depend on the path that gives it.

## Main results

* `HandleCalculus.Gamma4.markingEquiv_of_starLoop`
* `HandleCalculus.Gamma4.IsStarValue.markingEquiv`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm)

/-- The homothety of space with centre `c` and nonzero factor `r`. -/
def homothety (c : ℂ × ℝ) {r : ℝ} (hr : r ≠ 0) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toFun p := c + r • p
  invFun p := r⁻¹ • (p - c)
  left_inv p := by beta_reduce; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_inv p := by beta_reduce; rw [smul_smul, mul_inv_cancel₀ hr, one_smul, add_sub_cancel]
  contMDiff_toFun := (contDiff_const.add (contDiff_id.const_smul r)).contMDiff
  contMDiff_invFun := ((contDiff_id.sub contDiff_const).const_smul r⁻¹).contMDiff

/-- A point moved by a homothety. -/
@[simp] theorem homothety_apply (c : ℂ × ℝ) {r : ℝ} (hr : r ≠ 0) (p : ℂ × ℝ) :
    homothety c hr p = c + r • p := rfl

/-- A point moved back by a homothety. -/
@[simp] theorem homothety_symm_apply (c : ℂ × ℝ) {r : ℝ} (hr : r ≠ 0) (p : ℂ × ℝ) :
    (homothety c hr).symm p = r⁻¹ • (p - c) := rfl

/-- Smooth centres and factors give paths of homotheties. -/
theorem isDiffeoPath_homothety {c : ℝ → ℂ × ℝ} {r : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hr : ContDiff ℝ ∞ r) (hr0 : ∀ t, r t ≠ 0) :
    IsDiffeoPath fun t => homothety (c t) (hr0 t) :=
  ⟨(hc.comp contDiff_fst).add ((hr.comp contDiff_fst).smul contDiff_snd),
    ((hr.inv hr0).comp contDiff_fst).smul (contDiff_snd.sub (hc.comp contDiff_fst))⟩

/-- The round ball is star-like from height `0`. -/
theorem isStarAt_unitBall : IsStarAt unitBall 0 := by
  have h := isStarAt_of_radial (φ := Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞)
    (fun p _ => ⟨1, one_pos, (one_smul ℝ p).symm⟩) fun q hq => ?_
  · simpa using h
  · have h1 := hasDerivAt_ballFun_exp_smul (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) q 0
    rw [Real.exp_zero, one_smul] at h1
    have hq' : sqNorm q = 1 := sub_eq_zero.1 hq
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (2 * s) - 1) 2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).exp.sub_const 1)
    rw [h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      show sqNorm (Real.exp s • q) - 1 = _
      rw [sqNorm_smul, hq', mul_one, ← Real.exp_nat_mul]
      norm_num))]
    exact two_pos

/-- Along a path of balls whose frame at time `0` is the identity and which at both ends is the
round ball, there is a path of maps of the plane, the identity at time `0` and on the closed disc
at time `1`, carrying the unit circle to the slices. -/
theorem exists_sliceMotion {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hst : ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ t '' unitBall) 0)
    (h0 : Φ 0 '' unitBall = unitBall) (h1 : Φ 1 '' unitBall = unitBall) :
    ∃ χ : ℝ → ℂ ≃ₘ[ℝ] ℂ, ContDiff ℝ ∞ (fun q : ℝ × ℂ => χ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => (χ q.1).symm q.2) ∧ (∀ x, χ 0 x = x) ∧
      (∀ x : ℂ, ‖x‖ ≤ 1 → χ 1 x = x) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ballFun (Φ t) (χ t x, 0) = 0 ↔ ‖x‖ = 1 := by
  obtain ⟨Θ, hΘ, hΘ0, -, hlev, himg⟩ := exists_levels_diffeoPath hΦ (A := {(0 : ℝ)})
    fun t ht a ha => Finset.mem_singleton.1 ha ▸ (hst t ht).isRegularLevel
  have hplane : ∀ t p, (Θ t p).2 = 0 ↔ p.2 = 0 := fun t p =>
    (hlev t p 0 (Finset.mem_singleton_self 0)).1
  have hplane' : ∀ t p, ((Θ t).symm p).2 = 0 ↔ p.2 = 0 := fun t p => by
    rw [← hplane t, Diffeomorph.apply_symm_apply]
  have hslice : ∀ t (x : ℂ), Θ t (x, 0) = ((Θ t (x, 0)).1, 0) := fun t x =>
    Prod.ext rfl ((hplane t _).2 rfl)
  have hslice' : ∀ t (x : ℂ), (Θ t).symm (x, 0) = (((Θ t).symm (x, 0)).1, 0) := fun t x =>
    Prod.ext rfl ((hplane' t _).2 rfl)
  -- the motion of the plane by the isotopy which keeps it
  let θ : ℝ → ℂ ≃ₘ[ℝ] ℂ := fun t =>
    { toFun := fun x => (Θ t (x, 0)).1
      invFun := fun x => ((Θ t).symm (x, 0)).1
      left_inv := fun x => by beta_reduce; rw [← hslice, Diffeomorph.symm_apply_apply]
      right_inv := fun x => by beta_reduce; rw [← hslice', Diffeomorph.apply_symm_apply]
      contMDiff_toFun :=
        (contDiff_fst.comp ((Θ t).contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff
      contMDiff_invFun := (contDiff_fst.comp
        ((Θ t).symm.contDiff.comp (contDiff_id.prodMk contDiff_const))).contMDiff }
  have hθ : ContDiff ℝ ∞ fun q : ℝ × ℂ => θ q.1 q.2 :=
    contDiff_fst.comp (hΘ.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hθi : ContDiff ℝ ∞ fun q : ℝ × ℂ => (θ q.1).symm q.2 :=
    contDiff_fst.comp
      (hΘ.contDiff_symm.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hθ0 : ∀ x, θ 0 x = x := fun x => congrArg Prod.fst (hΘ0 (x, 0))
  have hθe : ∀ t (x : ℂ), Θ t (x, 0) = (θ t x, 0) := hslice
  have hiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ,
      (ballFun (Φ t) (θ t x, 0) = 0 ↔ ‖x‖ = 1) ∧ (ballFun (Φ t) (θ t x, 0) ≤ 0 ↔ ‖x‖ ≤ 1) := by
    intro t ht x
    obtain ⟨hf, hb⟩ := himg t ht
    rw [h0] at hf hb
    have hi : Injective ⇑(Θ t) := (Θ t).injective
    have hf' : ballFun (Φ t) (Θ t (x, 0)) = 0 ↔ ((x, 0) : ℂ × ℝ) ∈ frontier unitBall := by
      rw [← hi.mem_set_image (s := frontier unitBall), hf, frontier_image_unitBall]
      exact Iff.rfl
    have hb' : ballFun (Φ t) (Θ t (x, 0)) ≤ 0 ↔ ((x, 0) : ℂ × ℝ) ∈ unitBall := by
      rw [← hi.mem_set_image (s := unitBall), hb, image_unitBall_eq]
      exact Iff.rfl
    rw [hθe, frontier_unitBall] at hf'
    rw [hθe] at hb'
    constructor
    · rw [hf']
      show ‖x‖ ^ 2 + (0 : ℝ) ^ 2 = 1 ↔ _
      simp
      intro h
      linarith [norm_nonneg x]
    · rw [hb']
      show ‖x‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ↔ _
      simp
  have hdisc : θ 1 '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    ext y
    obtain ⟨x, rfl⟩ : ∃ x, θ 1 x = y := (θ 1).surjective y
    have hi : Injective ⇑(θ 1) := (θ 1).injective
    rw [hi.mem_set_image, mem_closedBall_zero_iff, mem_closedBall_zero_iff,
      ← ((hiff 1 (right_mem_Icc.2 zero_le_one)) x).2]
    have hb : ballFun (Φ 1) (θ 1 x, 0) ≤ 0 ↔ ((θ 1 x, 0) : ℂ × ℝ) ∈ unitBall := by
      rw [← h1, image_unitBall_eq]
      exact Iff.rfl
    rw [hb]
    show ‖θ 1 x‖ ^ 2 + (0 : ℝ) ^ 2 ≤ 1 ↔ _
    simp
  have hdisc' : (θ 1).symm '' Metric.closedBall 0 1 = Metric.closedBall 0 1 := by
    conv_lhs => rw [← hdisc]
    exact (θ 1).toEquiv.symm_image_image _
  obtain ⟨f, hf, hfi, hf0, hfc, -, hf1⟩ := exists_circle_motion (θ 1).symm
    (fun x => det_pos_of_plane_path (Θ := fun t => (θ t).symm) hθi (fun x => by
      conv_lhs => rw [← hθ0 x]
      exact (θ 0).symm_apply_apply x) 1 x) hdisc' (one_lt_two (α := ℝ))
  refine ⟨fun t => (f t).trans (θ t), hθ.comp (contDiff_fst.prodMk hf),
    hfi.comp (contDiff_fst.prodMk hθi), fun x => ?_, fun x hx => ?_, fun t ht x => ?_⟩
  · show θ 0 (f 0 x) = x
    rw [hf0, hθ0]
  · show θ 1 (f 1 x) = x
    rw [hf1.self_of_nhdsSet x (mem_closedBall_zero_iff.2 hx), Diffeomorph.apply_symm_apply]
  · show ballFun (Φ t) (θ t (f t x), 0) = 0 ↔ _
    rw [(hiff t ht _).1, hfc]

/-- A loop of balls crossed outwards by the rays gives equivalent markings at its two ends. -/
theorem markingEquiv_of_radialLoop {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, IsBall (Φ t '' unitBall))
    (hrad : ∀ t ∈ Icc (0 : ℝ) 1, ballFun (Φ t) 0 < 0 ∧
      ∀ q, ballFun (Φ t) q = 0 → 0 < fderiv ℝ (ballFun (Φ t)) q q)
    (hloop : Φ 0 '' unitBall = Φ 1 '' unitBall) : MarkingEquiv (Φ 0) (Φ 1) := by
  set σ := Real.smoothTransition
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set Λ := fun t => Φ (σ t) with hΛdef
  have hΛ : IsDiffeoPath Λ := hΦ.reparam Real.smoothTransition.contDiff
  obtain ⟨R, -, hR, -, hR1, -, -, -, hRe⟩ := exists_radialMotion hΛ (fun t => hball _ (hσ t))
    (fun t => (hrad _ (hσ t)).1) (fun t => (hrad _ (hσ t)).2)
  have he : R 1 0 = R 1 1 :=
    hRe 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one) (by
      simpa [hΛdef, σ] using hloop)
  set Ψ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => ((Λ 0).trans (R 1 0).symm).trans (R 1 t)
  have h := markingEquiv_of_paths hΛ (Ψ := Ψ) ((hR 1).const_trans _) (fun t ht => ?_)
    (MarkingEquiv.of_eqOn fun p _ => ((R 1 0).apply_symm_apply _).symm)
  · have e1 : Φ 1 = Λ 1 := by simp [hΛdef, σ]
    have e0 : Φ 0 = Λ 0 := by simp [hΛdef, σ]
    rw [e0, e1]
    refine (h.trans (MarkingEquiv.of_eqOn fun p _ => ?_)).symm
    show R 1 1 ((R 1 0).symm (Λ 0 p)) = Λ 0 p
    rw [he, Diffeomorph.apply_symm_apply]
  · simp only [Ψ, image_trans]
    rw [← hR1 0 (left_mem_Icc.2 zero_le_one), symm_image_image, hR1 t ht]

/-- **Loops of star-like balls.** A path of diffeomorphisms from the identity through star-like
balls which ends with the round ball ends with a marking equivalent to the identity. -/
theorem markingEquiv_of_starLoop {Φ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hΦ : IsDiffeoPath Φ)
    (hst : ∀ t ∈ Icc (0 : ℝ) 1, IsStar (Φ t '' unitBall)) (h0 : ∀ p, Φ 0 p = p)
    (h1 : Φ 1 '' unitBall = unitBall) :
    MarkingEquiv (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞) (Φ 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have h0' : Φ 0 '' unitBall = unitBall := by rw [show ⇑(Φ 0) = id from funext h0, image_id]
  obtain ⟨z, hz, hz0, hz1, hzst⟩ := exists_levelPath hΦ (fun t ht => (hst t ht).2)
    (h0'.symm ▸ isStarAt_unitBall) (h1.symm ▸ isStarAt_unitBall)
  -- the levels moved to height zero
  set Φ₁ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Φ t).trans (raise (-z t))
  have hΦ₁ : IsDiffeoPath Φ₁ := hΦ.trans_raise hz.neg
  have hst₁ : ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ₁ t '' unitBall) 0 := fun t ht => by
    have := (hzst t ht).image (Q := raise (-z t)) one_pos (c := -z t) fun p => by simp [add_comm]
    rwa [one_mul, neg_add_cancel] at this
  have hr0 : ∀ p, raise (-z 0) p = p := fun p => by simp [hz0]
  have hr1 : ∀ p, raise (-z 1) p = p := fun p => by simp [hz1]
  have hi₀ : Φ₁ 0 '' unitBall = unitBall := by
    rw [image_trans, h0', show ⇑(raise (-z 0)) = id from funext hr0, image_id]
  have hi₁ : Φ₁ 1 '' unitBall = unitBall := by
    rw [image_trans, h1, show ⇑(raise (-z 1)) = id from funext hr1, image_id]
  obtain ⟨χ, hχ, hχi, hχ0, hχ1, hχc⟩ := exists_sliceMotion hΦ₁ hst₁ hi₀ hi₁
  -- the slices straightened
  set Φ₂ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Φ₁ t).trans (planeMap (χ t)).symm
  have hΦ₂ : IsDiffeoPath Φ₂ := hΦ₁.trans (isDiffeoPath_planeMap hχ hχi).symm
  have hst₂ : ∀ t ∈ Icc (0 : ℝ) 1, IsStarAt (Φ₂ t '' unitBall) 0 := fun t ht => by
    have := (hst₁ t ht).image (Q := (planeMap (χ t)).symm) one_pos (c := 0)
      fun p => by simp
    rwa [one_mul, add_zero] at this
  have hplane₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℂ, ballFun (Φ₂ t) (x, 0) = 0 ↔ ‖x‖ = 1 :=
    fun t ht x => hχc t ht x
  have hΦ₂0 : ∀ p, Φ₂ 0 p = p := fun p => by
    show (planeMap (χ 0)).symm (raise (-z 0) (Φ 0 p)) = p
    rw [hr0, h0]
    conv_lhs => rw [show p = planeMap (χ 0) p from Prod.ext (hχ0 p.1).symm rfl]
    exact (planeMap (χ 0)).symm_apply_apply p
  have hdisc : ∀ p ∈ unitBall, ‖p.1‖ ≤ 1 := fun p (hp : ‖p.1‖ ^ 2 + p.2 ^ 2 ≤ 1) => by
    nlinarith [norm_nonneg p.1, sq_nonneg p.2]
  have hΦ₂1 : EqOn (Φ₂ 1) (Φ 1) unitBall := fun p hp => by
    show (planeMap (χ 1)).symm (raise (-z 1) (Φ 1 p)) = Φ 1 p
    rw [hr1]
    have hm : Φ 1 p ∈ unitBall := h1.subset (mem_image_of_mem _ hp)
    conv_lhs => rw [show Φ 1 p = planeMap (χ 1) (Φ 1 p) from
      Prod.ext (hχ1 _ (hdisc _ hm)).symm rfl]
    exact (planeMap (χ 1)).symm_apply_apply _
  have hi₂ : ∀ e ∈ ({0, 1} : Set ℝ), Φ₂ e '' unitBall = unitBall := by
    rintro e (rfl | rfl)
    · rw [show ⇑(Φ₂ 0) = id from funext hΦ₂0, image_id]
    · rw [hΦ₂1.image_eq, h1]
  -- the contracted loop
  obtain ⟨S, C, hS, hC, hC0, -, hCrad, -, hCend⟩ := exists_contraction hΦ₂ hst₂ hplane₂
  set Φ₃ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun t => (Φ₂ t).trans (C S t)
  have hΦ₃ : IsDiffeoPath Φ₃ := hΦ₂.trans (hC (fun _ => S) (fun t => t) contDiff_const contDiff_id)
  have hpos₃ : ∀ t, IsPositive (Φ₃ t) := fun t => IsPositive.of_path hΦ₃ (s := 0) (by
    have hC' : IsPositive (C S 0) := isPositive_of_path_refl
      (hC (fun u => u) (fun _ => 0) contDiff_id contDiff_const) (hC0 0) S
    rw [show Φ₃ 0 = C S 0 from Diffeomorph.ext fun p => congrArg (C S 0) (hΦ₂0 p)]
    exact hC') t
  have hend : ∀ e ∈ ({0, 1} : Set ℝ), ∀ p ∈ unitBall,
      Φ₃ e p = Real.exp (-S) • Φ₂ e p := fun e he p hp =>
    hCend e he (hi₂ e he) S ⟨hS.le, le_rfl⟩ _ ((hi₂ e he).subset (mem_image_of_mem _ hp))
  have hloop : Φ₃ 0 '' unitBall = Φ₃ 1 '' unitBall := by
    have key : ∀ e ∈ ({0, 1} : Set ℝ),
        Φ₃ e '' unitBall = (fun p => Real.exp (-S) • p) '' unitBall := fun e he => by
      rw [EqOn.image_eq (hend e he), ← image_image (fun p => Real.exp (-S) • p) (Φ₂ e), hi₂ e he]
    rw [key 0 (Or.inl rfl), key 1 (Or.inr rfl)]
  have h := (markingEquiv_of_radialLoop hΦ₃ (fun t _ => ⟨_, hpos₃ t, rfl⟩) hCrad hloop).comp_left
    (homothety 0 (Real.exp_ne_zero S))
  have hback : ∀ q : ℂ × ℝ,
      homothety 0 (Real.exp_ne_zero S) (Real.exp (-S) • q) = q := fun q => by
    rw [homothety_apply, zero_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  refine (MarkingEquiv.of_eqOn fun p hp => ?_).trans (h.trans (MarkingEquiv.of_eqOn fun p hp => ?_))
  · show p = homothety 0 (Real.exp_ne_zero S) (Φ₃ 0 p)
    rw [hend 0 (Or.inl rfl) p hp, hback, hΦ₂0]
  · show homothety 0 (Real.exp_ne_zero S) (Φ₃ 1 p) = Φ 1 p
    rw [hend 1 (Or.inr rfl) p hp, hback, hΦ₂1 hp]

/-- The star-like value of a round ball is given by its homothety. -/
theorem IsStarValue.markingEquiv_homothety {φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {c : ℂ × ℝ} {r : ℝ}
    (hr : 0 < r) (h : IsStarValue (homothety c hr.ne' '' unitBall) φ) :
    MarkingEquiv (homothety c hr.ne') φ := by
  obtain ⟨Φ, hΦ, hst, ⟨c₀, r₀, hr₀, hΦ0⟩, himg, h1⟩ := h
  set σ := Real.smoothTransition
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set ru : ℝ → ℝ := fun u => (1 - σ u) * r₀ + σ u * r
  have hru : ∀ u, 0 < ru u := fun u => by
    rcases (hσ u).2.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) hr₀) (mul_nonneg (hσ u).1 hr.le)
    · simp [ru, h, hr]
  set cu : ℝ → ℂ × ℝ := fun u => (1 - σ u) • c₀ + σ u • c
  set H : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => homothety (cu u) (hru u).ne'
  have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hH : IsDiffeoPath H := isDiffeoPath_homothety
    (((contDiff_const.sub hσs).smul contDiff_const).add (hσs.smul contDiff_const))
    (((contDiff_const.sub hσs).mul contDiff_const).add (hσs.mul contDiff_const))
    fun u => (hru u).ne'
  have hH0 : ∀ p, H 0 p = c₀ + r₀ • p := fun p => by simp [H, ru, cu, σ]
  have hH1 : ∀ p, H 1 p = c + r • p := fun p => by simp [H, ru, cu, σ]
  set Λ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => (Φ u).trans (H u).symm
  have hΛ0 : ∀ p, Λ 0 p = p := fun p => by
    show (H 0).symm (Φ 0 p) = p
    rw [hΦ0, ← hH0, Diffeomorph.symm_apply_apply]
  have hH1' : H 1 = homothety c hr.ne' := Diffeomorph.ext hH1
  have hΛ1 : Λ 1 '' unitBall = unitBall := by
    rw [image_trans, h1.image_eq, himg, ← hH1', symm_image_image]
  have hloop := markingEquiv_of_starLoop (hΦ.trans hH.symm) (fun u hu => ?_) hΛ0 hΛ1
  · refine (MarkingEquiv.of_eqOn fun p _ => ?_).trans
      ((hloop.comp_left (H 1)).trans ((MarkingEquiv.of_eqOn fun p _ => ?_).trans h1))
    · exact (hH1 p).symm
    · exact (H 1).apply_symm_apply (Φ 1 p)
  · obtain ⟨-, z₀, hz₀⟩ := hst u hu
    have hball' : IsBall (Λ u '' unitBall) :=
      IsBall.of_path (hΦ.trans hH.symm) (t₀ := 0) ⟨Diffeomorph.refl _ _ _, IsPositive.refl, by
        rw [Diffeomorph.coe_refl, show ⇑((Φ 0).trans (H 0).symm) = id from funext hΛ0]⟩ u
    refine ⟨hball', _, (show IsStarAt _ z₀ from hz₀).image (Q := (H u).symm) (c := -(cu u).2 / ru u)
      (inv_pos.2 (hru u)) fun p => ?_⟩
    simp [H]
    ring

/-- **Star-like values are unique.** -/
theorem IsStarValue.markingEquiv {B : Set (ℂ × ℝ)} {φ φ' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (h : IsStarValue B φ) (h' : IsStarValue B φ') : MarkingEquiv φ φ' := by
  obtain ⟨Φ, hΦ, hst, ⟨c, r, hr, hΦ0⟩, himg, h1⟩ := h'
  have himgφ : φ '' unitBall = B := by
    obtain ⟨Ψ, -, -, -, hB, -⟩ := h
    exact hB
  set Θ : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) := fun u => (φ.trans (Φ 1).symm).trans (Φ (1 - u))
  have hΘimg : ∀ u, Θ u '' unitBall = Φ (1 - u) '' unitBall := fun u => by
    simp only [Θ, image_trans]
    rw [himgφ, ← himg, ← h1.image_eq, symm_image_image]
  have hback := IsStarValue.transport (Φ := Θ) (φ := φ)
    ((hΦ.reparam (contDiff_const.sub contDiff_id)).const_trans _)
    (fun u hu => by
      rw [hΘimg]
      exact hst _ ⟨sub_nonneg.2 hu.2, sub_le_self _ hu.1⟩)
    (by rwa [hΘimg, sub_zero, h1.image_eq, himg])
    (.of_eqOn fun p _ => by simp [Θ])
  have hA : Φ 0 = homothety c hr.ne' := Diffeomorph.ext hΦ0
  rw [hΘimg, sub_self, hA] at hback
  have h2 := (hback.markingEquiv_homothety hr).comp_left ((Φ 0).symm.trans (Φ 1))
  refine (MarkingEquiv.of_eqOn fun p _ => ?_).trans ((h2.symm).trans
    ((MarkingEquiv.of_eqOn fun p _ => ?_).trans h1))
  · show φ p = Φ 1 ((Φ 0).symm (Φ (1 - 1) ((Φ 1).symm (φ p))))
    simp
  · show Φ 1 ((Φ 0).symm (homothety c hr.ne' p)) = Φ 1 p
    rw [← hA, Diffeomorph.symm_apply_apply]

end HandleCalculus.Gamma4

end

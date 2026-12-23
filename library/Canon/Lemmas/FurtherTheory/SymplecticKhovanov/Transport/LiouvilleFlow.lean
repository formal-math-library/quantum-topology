/-
The Liouville flow of a member of a tame family.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Primitive
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled

/-!
# The Liouville flow of a fibre

The Liouville flow of a member of a tame family multiplies the Liouville form by `exp t`, and
backwards it carries every bounded set into each ball that contains the critical points of the
norm.

## Main results

* `SeidelSmith.Transport.IsTameFamily.liouvilleForm_flow`
* `SeidelSmith.Transport.IsTameFamily.exists_norm_flow_lt`
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {b : B} {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {l : Q → ℝ → ℝ → E → E}

/-- **The Liouville flow scales the Liouville form.** -/
theorem IsTameFamily.liouvilleForm_flow (h : IsTameFamily G O) (hb : b ∈ O)
    (hl : IsEvolution G (fun _ : Q × ℝ => b) (fun _ => -1) univ univ l) (q : Q) (r s : ℝ) {y : E}
    (hy : y ∈ level G b) {v : E} (hv : slope G (b, y) v = 0) :
    Real.exp (-1 * (s - r)) * liouvilleForm (l q r s y) (fderiv ℝ (l q r s) y v) =
      liouvilleForm y v := by
  obtain ⟨κ, hκ, hκl, hκi⟩ := hl.exists_primitive_integral contDiff_const ordConnected_univ
  have h1 : ∀ y ∈ level G b, κ q r s y = 0 := fun y hy => by
    rw [hκi]
    refine intervalIntegral.integral_zero_ae (Eventually.of_forall fun t _ => ?_)
    obtain ⟨-, V, hVt, hV, ho⟩ := h.isLiouvilleLine hb hl q r hy univ t (mem_univ t)
    have h2 := ho V hVt
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero] at h2
    have h3 : (⟪l q r t y, V⟫_ℂ).im = 0 := by
      have h4 := congrArg Complex.im h2
      rw [Complex.im_ofReal_mul, show (⟪V, V⟫_ℂ).im = 0 from inner_self_im (𝕜 := ℂ) V] at h4
      linarith
    rw [(hasDerivWithinAt_univ.1 hV).deriv, h3, zero_div, mul_zero]
  have h2 := hκl q (mem_univ _) r (mem_univ _) s (mem_univ _) y hy v hv
  have h3 := (h.isRegularFibre hb).fderiv_apply_congr (F := κ q r s) (F' := fun _ => 0) (v := v)
    ((hκ.comp (f := fun y : E => (q, r, s, y)) (by fun_prop)).differentiable (by simp) y)
    (differentiableAt_const _) (eventually_nhdsWithin_of_forall h1) hy hv
  rw [h3, fderiv_const_apply, zero_apply, sub_eq_zero] at h2
  exact h2

variable [FiniteDimensional ℝ B]

/-- **Backwards the Liouville flow contracts** every bounded subset of the fibre into each ball that
is larger than that of the critical points. -/
theorem IsTameFamily.exists_norm_flow_lt (h : IsTameFamily G O) (hb : b ∈ O)
    (hl : IsEvolution G (fun _ : Q × ℝ => b) (fun _ => -1) univ univ l) (q : Q) :
    ∃ R₀, ∀ R > R₀, ∀ M, ∃ T, ∀ t ≥ T, ∀ y ∈ level G b, ‖y‖ ≤ M → ‖l q 0 (-t) y‖ < R := by
  have hbO := singleton_subset_iff.2 hb
  obtain ⟨R₀, hR₀⟩ := h.exists_bound {b} hbO isCompact_singleton
  obtain ⟨Λ, Z, N, C, hL, -, -, -, hN⟩ := h.exists_isLift isCompact_singleton hbO
  have hZ : Continuous fun y : E => ‖Z (b, y)‖ ^ 2 :=
    (hL.contDiff_radial.continuous.comp (by fun_prop)).norm.pow 2
  -- the norm along the flow
  have hder : ∀ y ∈ level G b, ∀ t, HasDerivAt (fun t => ‖l q 0 (-t) y‖ ^ 2)
      (-4 * ‖Z (b, l q 0 (-t) y)‖ ^ 2) t := fun y hy t => by
    obtain ⟨hm, V, hVt, hV, -⟩ := h.isLiouvilleLine hb hl q 0 hy univ (-t) (mem_univ _)
    obtain ⟨V', hV', ho⟩ := hl.velocity q (mem_univ _) 0 (mem_univ _) (-t) (mem_univ _) y hy
    obtain rfl : V = V' := (hasDerivWithinAt_univ.1 hV).unique hV'
    have hp := hN b rfl _ hm
    have h1 : V = Z (b, l q 0 (-t) y) := by
      have h2 := hL.eq_drive h.contDiff h.differentiable hp (w := 0) (by
        rw [fderiv_inr h.contDiff h.differentiable]
        exact (h.mem_tangent_iff hb hm V).1 hVt) ho
      rwa [drive, map_zero, zero_sub, neg_smul, neg_neg, one_smul] at h2
    have h2 : HasDerivAt (fun t => l q 0 (-t) y) (-Z (b, l q 0 (-t) y)) t := by
      simpa [h1, comp_def] using hV'.scomp t (hasDerivAt_neg t)
    have h3 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.inner ℂ h2 h2)
    have h4 : (⟪l q 0 (-t) y, Z (b, l q 0 (-t) y)⟫_ℂ).re = 2 * ‖Z (b, l q 0 (-t) y)‖ ^ 2 := by
      rw [show ⟪l q 0 (-t) y, Z (b, l q 0 (-t) y)⟫_ℂ = _ from hL.inner_self_radial hp]
      norm_cast
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    · rw [Complex.reCLM_apply, Complex.add_re, inner_neg_right, inner_neg_left, Complex.neg_re,
        Complex.neg_re, h4, ← inner_conj_symm, Complex.conj_re, h4]
      ring
  refine ⟨max R₀ 0, fun R hR M => ?_⟩
  let S : Set E := {y | y ∈ level G b ∧ R ≤ ‖y‖ ∧ ‖y‖ ≤ M}
  have hS : IsCompact S := by
    have := FiniteDimensional.proper ℂ E
    refine (isCompact_closedBall (0 : E) M).of_isClosed_subset
      ((h.isRegularFibre hb).isClosed.inter ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))) fun y hy => by simpa using hy.2.2
  obtain ⟨δ, hδ, hδS⟩ := hS.exists_forall_le' (f := fun y => ‖Z (b, y)‖ ^ 2) (a := 0)
    hZ.continuousOn fun y hy => by
      refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
      have h1 := hR₀ b rfl y hy.1 fun v hv => by
        have h2 := hL.inner_radial _ (hN b rfl y hy.1) v hv
        rw [h0, zero_sub, inner_neg_left, inner_smul_left, neg_eq_zero, mul_eq_zero] at h2
        exact h2.resolve_left (by norm_num)
      exact absurd (hy.2.1.trans h1) (not_le.2 ((le_max_left _ _).trans_lt hR))
  refine ⟨(M ^ 2 + 1) / (4 * δ), fun t ht y hy hyM => not_le.1 fun hRt => ?_⟩
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hanti : Antitone fun t => ‖l q 0 (-t) y‖ ^ 2 := antitone_of_deriv_nonpos
    (fun t => (hder y hy t).differentiableAt) fun t => by
      rw [(hder y hy t).deriv]
      nlinarith [sq_nonneg ‖Z (b, l q 0 (-t) y)‖]
  have hR0 : 0 < R := (le_max_right _ _).trans_lt hR
  have hSt : ∀ s ∈ Icc 0 t, l q 0 (-s) y ∈ S := fun s hs => by
    refine ⟨hl.mem q (mem_univ _) 0 (mem_univ _) _ (mem_univ _) y hy, ?_, ?_⟩
    · have h1 := hanti hs.2
      exact hRt.trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1)
    · have h1 := hanti hs.1
      simp only [neg_zero, hl.self] at h1
      exact ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1).trans hyM
  have h1 := (convex_Icc 0 t).image_sub_le_mul_sub_of_deriv_le
    (f := fun t => ‖l q 0 (-t) y‖ ^ 2) (C := -4 * δ)
    (fun s _ => (hder y hy s).continuousAt.continuousWithinAt)
    (fun s _ => (hder y hy s).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [(hder y hy s).deriv]
      have h2 := hδS _ (hSt s (interior_subset hs))
      linarith) 0 (left_mem_Icc.2 ht0) t (right_mem_Icc.2 ht0) ht0
  have h2 : M ^ 2 + 1 ≤ t * (4 * δ) := (div_le_iff₀ (by positivity)).1 ht
  have h3 := pow_le_pow_left₀ (norm_nonneg y) hyM 2
  simp only [neg_zero, hl.self] at h1
  nlinarith [sq_nonneg ‖l q 0 (-t) y‖]

end SeidelSmith.Transport

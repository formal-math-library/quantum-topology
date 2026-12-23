/-
Rescaled parallel transport in tame families.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.SmoothFamily

/-!
# Rescaled transport in tame families

High levels of a tame family are above the critical values of the norm, and the rescaled field
points inwards there.  Rescaled transport is an evolution followed by a Liouville flow.  So it exists
at high levels, and is unique.

## Main results

* `SeidelSmith.Transport.IsTameFamily.exists_isInwardAtLevel`: levels for the rescaled transport.
* `SeidelSmith.Transport.IsTameFamily.isRescaledTransport`: existence.
* `SeidelSmith.Transport.IsTameFamily.eq_of_isRescaledTransport`: uniqueness.
-/

open EmbeddedKahler Function Set Filter Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ W] in
/-- The product of the position with the Liouville field. -/
theorem IsLift.inner_self_radial {N : Set (B × E)} {Λ : B × E → B →L[ℝ] E} {Z : B × E → E}
    (h : IsLift G N Λ Z) {p : B × E} (hp : p ∈ N) : ⟪p.2, Z p⟫_ℂ = 2 * (‖Z p‖ : ℂ) ^ 2 := by
  have h1 := h.inner_radial p hp _ (h.slope_radial p hp)
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, sub_eq_zero,
    inner_self_eq_norm_sq_to_K] at h1
  push_cast at h1
  linear_combination -2 * h1

namespace IsTameFamily

variable (h : IsTameFamily G O)
include h

/-- The orbits of the Liouville flow are Liouville lines. -/
theorem isLiouvilleLine {b : B} (hb : b ∈ O) {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {l : Q → ℝ → ℝ → E → E} (hl : IsEvolution G (fun _ => b) (fun _ => -1) univ univ l) (q : Q)
    (r : ℝ) {y : E} (hy : y ∈ level G b) (I : Set ℝ) : IsLiouvilleLine (level G b) (l q r · y) I :=
  fun s _ => by
    have hm : ∀ t, l q r t y ∈ level G b := fun t =>
      hl.mem q (mem_univ _) r (mem_univ _) t (mem_univ _) y hy
    obtain ⟨V, hV, ho⟩ := hl.velocity q (mem_univ _) r (mem_univ _) s (mem_univ _) y hy
    refine ⟨hm s, V, (h.mem_tangent_iff hb (hm s) V).2 ?_, hV.hasDerivWithinAt, fun v hv => ?_⟩
    · rw [← fderiv_inr h.contDiff h.differentiable]
      exact fderiv_velocity h.contDiff uniqueDiffWithinAt_univ (mem_univ s) (fun t _ => hm t)
        (hasDerivWithinAt_const s univ b) hV.hasDerivWithinAt
    · rw [← ho v ((h.mem_tangent_iff hb (hm s) v).1 hv)]
      congr 1
      push_cast
      module

/-- **Levels.**  Outside a compact set of each member there are no critical points of the norm and
the rescaled field points inwards, if the rescaling is large. -/
theorem exists_isInwardAtLevel [FiniteDimensional ℝ B] {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) (R : ℝ) :
    ∃ c σ₀ : ℝ, 0 < c ∧ R ^ 2 / 4 ≤ c ∧ 0 < σ₀ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ level G (β s),
        (∀ w ∈ tangent (level G (β s)) y, RCLike.re ⟪y, w⟫_ℂ = 0) → ‖y‖ ^ 2 / 4 < c) ∧
      ∀ σ ≥ σ₀, IsInwardAtLevel (fun s => level G (β s)) c σ := by
  have hK : IsCompact (β '' Icc 0 1) := isCompact_Icc.image hβ.continuous
  have hKO : β '' Icc 0 1 ⊆ O := image_subset_iff.2 hβO
  obtain ⟨R₀, hR₀⟩ := h.exists_bound _ hKO hK
  obtain ⟨Λ, Z, N, C, hL, -, -, -, hN⟩ := h.exists_isLift hK hKO
  have hdβ : ∀ s, HasDerivAt β (deriv β s) s := fun s =>
    (hβ.differentiable (by simp) s).hasDerivAt
  have hβ' : Continuous (deriv β) := hβ.continuous_deriv (by simp)
  let ρ : ℝ := |R| + |R₀| + 1
  have hρ : 0 < ρ := by positivity
  let S : Set (ℝ × E) := {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ ‖p.2‖ = ρ ∧ G (β p.1, p.2) = 0}
  have hcβ : Continuous fun p : ℝ × E => (β p.1, p.2) := by fun_prop
  have hS : IsCompact S := by
    have := FiniteDimensional.proper ℂ E
    refine (isCompact_Icc.prod (isCompact_sphere (0 : E) ρ)).of_isClosed_subset ?_
      fun p hp => ⟨hp.1, by simpa using hp.2.1⟩
    exact (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_eq (h.contDiff.continuous.comp hcβ) continuous_const))
  have hSN : ∀ p ∈ S, (β p.1, p.2) ∈ N := fun p hp => hN _ (mem_image_of_mem β hp.1) _ hp.2.2
  -- the Liouville field is not zero on the level
  obtain ⟨δ, hδ, hδS⟩ := hS.exists_forall_le' (f := fun p => ‖Z (β p.1, p.2)‖ ^ 2) (a := 0)
    ((hL.contDiff_radial.continuous.comp hcβ).norm.pow 2).continuousOn fun p hp => by
      refine pow_pos (norm_pos_iff.2 fun h0 => ?_) 2
      have h1 := hR₀ (β p.1) (mem_image_of_mem β hp.1) p.2 hp.2.2 fun v hv => by
        have h2 := hL.inner_radial _ (hSN p hp) v hv
        rw [h0, zero_sub, inner_neg_left, inner_smul_left, neg_eq_zero, mul_eq_zero] at h2
        exact h2.resolve_left (by norm_num)
      rw [hp.2.1] at h1
      have h3 := le_abs_self R₀
      have h4 := abs_nonneg R
      simp only [ρ] at h1
      linarith
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn
    (f := fun p => ⟪p.2, Λ (β p.1, p.2) (deriv β p.1)⟫_ℂ)
    (continuous_snd.inner ((hL.contDiff_lift.continuous.comp hcβ).clm_apply
      (hβ'.comp continuous_fst))).continuousOn
  refine ⟨ρ ^ 2 / 4, (|M| + 1) / δ, by positivity, ?_, by positivity, fun s hs y hy hc => ?_, ?_⟩
  · have h1 : R ^ 2 ≤ ρ ^ 2 := by
      rw [← sq_abs R]
      exact pow_le_pow_left₀ (abs_nonneg R) (by simp only [ρ]; linarith [abs_nonneg R₀]) 2
    linarith
  · have h1 : ‖y‖ ≤ R₀ := hR₀ _ (mem_image_of_mem β hs) y hy fun v hv => by
      have h2 : ∀ w, slope G (β s, y) w = 0 → RCLike.re ⟪y, w⟫_ℂ = 0 := fun w hw =>
        hc w ((h.mem_tangent_iff (hβO s hs) hy w).2 hw)
      have h3 := h2 (Complex.I • v) (by rw [map_smul, hv, smul_zero])
      rw [inner_smul_right] at h3
      exact Complex.ext (h2 v hv) (by simpa using h3)
    have h2 : ‖y‖ < ρ := h1.trans_lt (by simp only [ρ]; linarith [le_abs_self R₀, abs_nonneg R])
    have h3 := pow_lt_pow_left₀ h2 (norm_nonneg y) two_ne_zero
    linarith
  intro σ hσ u hu s hs hus V hV ho
  have hp : (s, u s) ∈ S := ⟨hs, by
    have h1 : ‖u s‖ ^ 2 = ρ ^ 2 := by linarith
    exact (pow_left_inj₀ (norm_nonneg _) hρ.le two_ne_zero).1 h1, hu s hs⟩
  have hpN := hSN _ hp
  have h1 := hL.eq_drive h.contDiff h.differentiable hpN
    (fderiv_velocity h.contDiff (uniqueDiffOn_Icc zero_lt_one s hs) hs hu (hdβ s).hasDerivWithinAt
      hV) fun v hv => ho v ((h.mem_tangent_iff (hβO s hs) (hu s hs) v).2 hv)
  have h2 : ⟪u s, Z (β s, u s)⟫_ℂ = 2 * (‖Z (β s, u s)‖ : ℂ) ^ 2 := hL.inner_self_radial hpN
  have h3 : RCLike.re ⟪u s, V⟫_ℂ =
      RCLike.re ⟪u s, Λ (β s, u s) (deriv β s)⟫_ℂ - σ * (2 * ‖Z (β s, u s)‖ ^ 2) := by
    rw [h1, drive, inner_sub_right, map_sub, ← Complex.coe_smul, inner_smul_right, h2]
    norm_cast
  have h4 := (Complex.abs_re_le_norm _).trans (hM _ hp)
  have h5 := hδS _ hp
  have h6 : |M| + 1 ≤ σ * δ := (div_le_iff₀ hδ).1 hσ
  have h7 : 0 ≤ σ := (by positivity : 0 ≤ (|M| + 1) / δ).trans hσ
  have h8 := mul_le_mul_of_nonneg_left h5 h7
  rw [h3]
  have h9 := (abs_le.1 h4).2
  have h10 := le_abs_self M
  have h11 := abs_nonneg M
  change (⟪u s, Λ (β s, u s) (deriv β s)⟫_ℂ).re - σ * (2 * ‖Z (β s, u s)‖ ^ 2) < 0
  simp only at h8 h9
  nlinarith

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : Q × ℝ → B} {b₁ : B} {σ : Q → ℝ}
  {S : Set Q} {φ l : Q → ℝ → ℝ → E → E}

/-- **Rescaled transport is unique**: it is the evolution followed by the Liouville flow. -/
theorem eq_of_isRescaledTransport (hφ : IsEvolution G b σ S (Icc 0 1) φ)
    (hl : IsEvolution G (fun _ => b₁) (fun _ => -1) univ univ l) {q : Q} (hq : q ∈ S)
    (hbO : ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) ∈ O) (hb₁ : b (q, 1) = b₁) {c : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (b (q, s))) c (σ q) U) {y : E}
    (hy : y ∈ level G (b (q, 0))) (hyc : ‖y‖ ^ 2 / 4 ≤ c) :
    U y (1 + σ q) = l q 1 (1 + σ q) (φ q 0 1 y) := by
  have hσ := hU.rescaling_pos
  have h0 := hU.start y hy hyc
  have h3 := hφ.unique q hq 0 1 Subset.rfl (U y)
    ((h.isTransportLine_iff hbO).1 (hU.isTransportLine y hy hyc)) 1 (right_mem_Icc.2 zero_le_one)
  have h4 : IsLiouvilleLine (level G b₁) (U y) (Icc 1 (1 + σ q)) :=
    hb₁ ▸ hU.isLiouvilleLine y hy hyc
  have h5 : b₁ ∈ O := hb₁ ▸ hbO 1 (right_mem_Icc.2 zero_le_one)
  rw [hl.unique q (mem_univ _) 1 (1 + σ q) (subset_univ _) (U y) (h.isLine_of_isLiouvilleLine h5 h4)
    _ (right_mem_Icc.2 (by linarith)), h3, h0]

/-- **Rescaled transport exists.** -/
theorem isRescaledTransport (hφ : IsEvolution G b σ S (Icc 0 1) φ)
    (hl : IsEvolution G (fun _ => b₁) (fun _ => -1) univ univ l) {q : Q} (hq : q ∈ S)
    (hb : ContDiff ℝ ∞ fun s => b (q, s)) (hbO : ∀ s ∈ Icc (0 : ℝ) 1, b (q, s) ∈ O)
    (hb₁ : b (q, 1) = b₁) {c : ℝ} (hc : 0 < c) (hcrit : ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ level G (b (q, s)), (∀ w ∈ tangent (level G (b (q, s))) y, RCLike.re ⟪y, w⟫_ℂ = 0) →
        ‖y‖ ^ 2 / 4 < c)
    (hσ : 0 < σ q) (hin : IsInwardAtLevel (fun s => level G (b (q, s))) c (σ q)) :
    IsRescaledTransport (fun s => level G (b (q, s))) c (σ q)
      fun y s => l q 1 (max s 1) (φ q 0 (min s 1) y) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨fun s hs y hy => h.isSmoothFamilyAt hb (hbO s hs) hy _, h.isCompact_sublevel hb.continuous,
    hc, hcrit, hσ, hin, fun y _ _ => by simp [hφ.self, hl.self], fun y hy _ => ?_, fun y hy _ => ?_⟩
  · have h2 : ∀ s ∈ Icc (0 : ℝ) 1, l q 1 (max s 1) (φ q 0 (min s 1) y) = φ q 0 s y :=
      fun s hs => by rw [max_eq_right hs.2, min_eq_left hs.2, hl.self]
    rw [h.isTransportLine_iff hbO]
    exact ((hφ.isLine hq h0 hy)).congr h2
  · have h2 : ∀ s ∈ Icc 1 (1 + σ q), l q 1 (max s 1) (φ q 0 (min s 1) y) =
        l q 1 s (φ q 0 1 y) := fun s hs => by rw [max_eq_left hs.1, min_eq_right hs.1]
    have hb₁O : b₁ ∈ O := hb₁ ▸ hbO 1 h1
    have hm := hφ.mem q hq 0 h0 1 h1 y hy
    intro s hs
    obtain ⟨h3, V, hVt, hV, ho⟩ := h.isLiouvilleLine hb₁O hl q 1 (hb₁ ▸ hm) (Icc 1 (1 + σ q)) s hs
    simp only [h2 s hs, hb₁]
    exact ⟨h3, V, hVt, hV.congr h2 (h2 s hs), ho⟩

/-- The image of a rescaled transport lies in a compact subset of the last member. -/
theorem exists_isCompact_transport [FiniteDimensional ℝ B] {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c τ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (β s)) c τ U) :
    ∃ K ⊆ level G (β 1), IsCompact K ∧ ∀ y ∈ level G (β 0), ‖y‖ ^ 2 / 4 ≤ c → U y (1 + τ) ∈ K := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hβO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => τ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hβO 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have hf : Continuous fun y => l 0 1 (1 + τ) (φ 0 0 1 y) :=
    hl.contDiff.continuous.comp (f := fun y => (0, 1, 1 + τ, φ 0 0 1 y))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (hφ.contDiff.continuous.comp (f := fun y : E => (0, 0, 1, y)) (by fun_prop)))))
  have := FiniteDimensional.proper ℂ E
  refine ⟨_, ?_, ((isCompact_closedBall (0 : E) (c + 1)).inter_left
    (h.isRegularFibre (hβO 0 h0)).isClosed).image hf, fun y hy hyc =>
      ⟨y, ⟨hy, mem_closedBall_zero_iff.2 ?_⟩,
        (h.eq_of_isRescaledTransport hφ hl (mem_univ 0) hβO rfl hU hy hyc).symm⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hl.mem 0 (mem_univ _) 1 (mem_univ _) _ (mem_univ _) _
      (hφ.mem 0 (mem_univ _) 0 h0 1 h1 y hy.1)
  · nlinarith [sq_nonneg (‖y‖ - 2)]

end IsTameFamily

end SeidelSmith.Transport

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural

/-!
# Rescaled transport of the fibres of the slice

Along every path of configurations the fibres of the slice have rescaled transport.  It is a
symplectic embedding, and it depends on the level, the rescaling and the path in its homotopy class
only up to a Hamiltonian isotopy.

## Main results

* `EmbeddedKahler.exists_isRescaledTransport_fibre`.
* `EmbeddedKahler.IsRescaledTransport.exists_symplectic_fibre`.
* `EmbeddedKahler.IsRescaledTransport.exists_isHamiltonianFlow_fibre`.
-/

open Function Set SeidelSmith SeidelSmith.Transport SymplecticKhovanov
open FurtherProofs.SeidelSmith
open scoped ContDiff

noncomputable section

namespace EmbeddedKahler

variable {n : ℕ}

/-- **Rescaled transport of the fibres of the slice** exists along every path of configurations, on
arbitrarily large balls and for all large rescalings. -/
theorem exists_isRescaledTransport_fibre (hn : 1 ≤ n) {β : ℝ → Fin (2 * n) → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s)) (R : ℝ) :
    ∃ c σ₀ : ℝ, R ^ 2 / 4 ≤ c ∧
      ∀ σ ≥ σ₀, ∃ U, IsRescaledTransport (fun s => fibre n (β s)) c σ U := by
  have h := isTameFamily_fibreEquation hn
  obtain ⟨c, σ₀, hc, hR, hσ₀, hcrit, hin⟩ := h.exists_isInwardAtLevel hβ hi R
  refine ⟨c, σ₀, hR, fun σ hσ => ?_⟩
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hi 1 (right_mem_Icc.2 zero_le_one))) (b := fun _ : ℝ × ℝ => β 1)
    contDiff_const (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ)
    fun _ _ _ _ => rfl
  have h2 := h.isRescaledTransport hφ hl (mem_univ 0) hβ hi rfl hc hcrit (hσ₀.trans_le hσ)
    (hin σ hσ)
  simp only [level_fibreEquation hn] at h2
  exact ⟨_, h2⟩

/-- **Rescaled transport is unique up to Hamiltonian isotopy.**  Let the paths of the homotopy `b`
of configurations have the same ends.  Rescaled transports along the first and the last path, with
any levels and rescalings, differ by a Hamiltonian flow where both are defined. -/
theorem IsRescaledTransport.exists_isHamiltonianFlow_fibre (hn : 1 ≤ n)
    {b : ℝ × ℝ → Fin (2 * n) → ℂ} (hb : ContDiff ℝ ∞ b)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, Injective (b (r, s))) {μ ν : Fin (2 * n) → ℂ}
    (hμ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = μ) (hν : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = ν)
    {c c' σ σ' : ℝ} {U U' : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun s => fibre n (b (0, s))) c σ U)
    (hU' : IsRescaledTransport (fun s => fibre n (b (1, s))) c' σ' U') :
    ∃ H Ψ, IsHamiltonianFlow (fibre n ν) H Ψ ∧ ∀ y ∈ fibre n μ,
      ‖y‖ ^ 2 / 4 ≤ c → ‖y‖ ^ 2 / 4 ≤ c' → Ψ 1 (U y (1 + σ)) = U' y (1 + σ') := by
  simp only [← level_fibreEquation hn] at hU hU' ⊢
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hT := isTameFamily_fibreEquation hn
  obtain ⟨H, χ, hχ, hUχ⟩ := hT.exists_isotopy_transport hb hi hμ hν hU hU'
  obtain ⟨K, hKY, hK, hUK⟩ :=
    hT.exists_isCompact_transport (hb.comp (contDiff_prodMk_right 0)) (hi 0 h0) hU
  simp only [Function.comp_apply, hμ 0 h0, hν 0 h0] at hKY hUK
  obtain ⟨H', Φ', hΦ', hΦK⟩ :=
    (hT.isRegularFibre (hν 0 h0 ▸ hi 0 h0 1 h1)).exists_compact_flow hχ hK hKY
  exact ⟨H', Φ', hΦ', fun y hy hyc hyc' =>
    (hΦK _ (hUK y hy hyc) 1 h1).trans (hUχ y hy hyc hyc')⟩

/-- **Rescaled transport is a symplectic embedding**: it is the restriction of a diffeomorphism of
the fibres that keeps the symplectic form. -/
theorem IsRescaledTransport.exists_symplectic_fibre (hn : 1 ≤ n) {β : ℝ → Fin (2 * n) → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (β s)) {c σ : ℝ}
    {U : Slice n → ℝ → Slice n} (hU : IsRescaledTransport (fun s => fibre n (β s)) c σ U) :
    ∃ Φ Φ' : Slice n → Slice n, ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ' ∧ (∀ y, Φ' (Φ y) = y) ∧
      (∀ y, Φ (Φ' y) = y) ∧ BijOn Φ (fibre n (β 0)) (fibre n (β 1)) ∧
      (∀ y ∈ fibre n (β 0), ‖y‖ ^ 2 / 4 ≤ c → U y (1 + σ) = Φ y) ∧
      ∀ y ∈ fibre n (β 0), ∀ v ∈ tangent (fibre n (β 0)) y, ∀ w ∈ tangent (fibre n (β 0)) y,
        symplecticForm (fderiv ℝ Φ y v) (fderiv ℝ Φ y w) = symplecticForm v w := by
  have h := isTameFamily_fibreEquation hn
  simp only [← level_fibreEquation hn] at hU ⊢
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hi 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  have hc : ∀ {ψ : ℝ → ℝ → ℝ → Slice n → Slice n},
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ × Slice n => ψ p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ r s, ContDiff ℝ ∞ (ψ 0 r s) := fun hψ r s =>
    hψ.comp (f := fun y => (0, r, s, y)) (by fun_prop)
  have hm : ∀ y ∈ level (fibreEquation n) (β 0), φ 0 0 1 y ∈ level (fibreEquation n) (β 1) :=
    hφ.mem 0 (mem_univ _) 0 h0 1 h1
  have hgf : ∀ y, φ 0 1 0 (l 0 (1 + σ) 1 (l 0 1 (1 + σ) (φ 0 0 1 y))) = y := fun y => by
    rw [hl.comp, hl.self, hφ.comp, hφ.self]
  have hfg : ∀ y, l 0 1 (1 + σ) (φ 0 0 1 (φ 0 1 0 (l 0 (1 + σ) 1 y))) = y := fun y => by
    rw [hφ.comp, hφ.self, hl.comp, hl.self]
  refine ⟨fun y => l 0 1 (1 + σ) (φ 0 0 1 y), fun y => φ 0 1 0 (l 0 (1 + σ) 1 y),
    (hc hl.contDiff _ _).comp (hc hφ.contDiff _ _), (hc hφ.contDiff _ _).comp (hc hl.contDiff _ _),
    hgf, hfg, InvOn.bijOn ⟨fun y _ => hgf y, fun y _ => hfg y⟩
      (fun y hy => hl.mem 0 (mem_univ _) 1 (mem_univ _) _ (mem_univ _) _ (hm y hy))
      fun y hy => hφ.mem 0 (mem_univ _) 1 h1 0 h0 _
        (hl.mem 0 (mem_univ _) _ (mem_univ _) 1 (mem_univ _) _ hy),
    fun y hy hyc => h.eq_of_isRescaledTransport hφ hl (mem_univ 0) hi rfl hU hy hyc,
    fun y hy v hv w hw => ?_⟩
  have hd : ∀ v, fderiv ℝ (fun y => l 0 1 (1 + σ) (φ 0 0 1 y)) y v =
      fderiv ℝ (l 0 1 (1 + σ)) (φ 0 0 1 y) (fderiv ℝ (φ 0 0 1) y v) := fun v => by
    rw [fderiv_fun_comp y ((hc hl.contDiff _ _).differentiable (by simp) _)
      ((hc hφ.contDiff _ _).differentiable (by simp) y), ContinuousLinearMap.comp_apply]
  rw [h.mem_tangent_iff (hi 0 h0) hy] at hv hw
  have ht : ∀ v, slope (fibreEquation n) (β 0, y) v = 0 →
      slope (fibreEquation n) (β 1, φ 0 0 1 y) (fderiv ℝ (φ 0 0 1) y v) = 0 := fun v hv =>
    (hφ.slope_fderiv 0 (mem_univ _) 0 h0 1 h1 y hy v).trans hv
  have h2 := hφ.symplectic 0 (mem_univ _) 0 h0 1 h1 y hy v w hv hw
  have h3 := hl.symplectic 0 (mem_univ _) 1 (mem_univ _) (1 + σ) (mem_univ _) _ (hm y hy) _ _
    (ht v hv) (ht w hw)
  rw [hd, hd, symplecticForm, symplecticForm, ← h2, ← h3, ← mul_assoc, ← Real.exp_add]
  ring_nf
  simp

end EmbeddedKahler

end

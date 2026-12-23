/-
Naive transport in a tame family is a monodromy.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Monodromy exists

In a tame family parallel transport without rescaling is defined on whole members.  Along a path
that comes back to its first member it is an exact symplectomorphism, and it is isotopic to the
rescaled transports.

## Main result

* `SeidelSmith.Transport.IsTameFamily.exists_isMonodromy`
-/

open EmbeddedKahler Function Set SymplecticKhovanov
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {B W : Type*} {E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}

/-- **Naive transport is a monodromy.**  The map that carries each point to the end of the line of
parallel transport from it is a monodromy. -/
theorem IsTameFamily.exists_isMonodromy (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) (hF : level G (β 1) = level G (β 0)) :
    ∃ T, IsMonodromy (fun s => level G (β s)) T ∧ ∀ y ∈ level G (β 0), ∃ u,
      IsTransportLine (fun s => level G (β s)) 0 u (Icc 0 1) ∧ u 0 = y ∧ u 1 = T y := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hK := isCompact_Icc.image (f := β) (s := Icc (0 : ℝ) 1) hβ.continuous
  have hKO : β '' Icc 0 1 ⊆ O := image_subset_iff.2 hβO
  have hev : ∀ σ : ℝ → ℝ, ContDiff ℝ ∞ σ →
      ∃ φ, IsEvolution G (fun p : ℝ × ℝ => β p.2) σ (Icc 0 1) (Icc 0 1) φ := fun σ hσ =>
    h.exists_isEvolution hK hKO (hβ.comp contDiff_snd) hσ ordConnected_Icc
      fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨θ, hθ⟩ := hev (fun _ => 0) contDiff_const
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hβO 1 h1)) (b := fun _ : ℝ × ℝ => β 1) contDiff_const
    (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ) fun _ _ _ _ => rfl
  refine ⟨θ 0 0 1, ⟨hF, ?_, fun R => ?_⟩, fun y hy => ⟨fun s => θ 0 0 s y,
    (h.isTransportLine_iff hβO).2 (hθ.isLine h0 h0 hy), hθ.self _ _ _, rfl⟩⟩
  · obtain ⟨κ, hκ, hκθ⟩ := hθ.exists_primitive contDiff_const ordConnected_Icc
    have hY := h.isRegularFibre (hβO 0 h0)
    have h2 : ∀ r s, ContDiff ℝ ∞ (θ 0 r s) := fun r s =>
      hθ.contDiff.comp (f := fun y : E => (0, r, s, y)) (by fun_prop)
    have h3 : ContDiff ℝ ∞ (κ 0 0 1) := hκ.comp (f := fun y : E => (0, 0, 1, y)) (by fun_prop)
    refine hY.isExactSymplectomorphism_of_exact (g := θ 0 1 0) (k := κ 0 0 1) (h2 0 1).contDiffOn
      (h2 1 0).contDiffOn h3.contDiffOn (fun y hy => hF ▸ hθ.mem 0 h0 0 h0 1 h1 y hy)
      (fun y hy => hθ.mem 0 h0 1 h1 0 h0 y (hF.symm ▸ hy))
      ⟨fun y _ => by rw [hθ.comp, hθ.self], fun y _ => by rw [hθ.comp, hθ.self]⟩
      fun y hy v hv => ?_
    have hv' := (hY.mem_tangent_iff hy).1 hv
    have h4 := hκθ 0 h0 0 h0 1 h1 y hy v hv'
    rw [zero_mul, Real.exp_zero, one_mul] at h4
    rw [hY.fderivWithin_apply ((h2 0 1).differentiable (by simp) y)
        (Filter.Eventually.of_forall fun _ => rfl) hy hv',
      hY.fderivWithin_apply (h3.differentiable (by simp) y)
        (Filter.Eventually.of_forall fun _ => rfl) hy hv']
    exact h4
  · obtain ⟨c, σ, hc, hcR, hσ, hcr, hin⟩ := h.exists_isInwardAtLevel hβ hβO R
    have hσr : ContDiff ℝ ∞ fun r : ℝ => (1 - r) * σ := by fun_prop
    obtain ⟨φ, hφ⟩ := hev _ hσr
    have hU := h.isRescaledTransport hφ hl h0 hβ hβO rfl hc hcr (by simpa using hσ)
      (by simpa using hin σ le_rfl)
    obtain ⟨H, hH⟩ := h.exists_isotopy_evolution (hβO 0 h0) (hβO 1 h1) (fun _ _ => rfl)
      (fun _ _ => rfl) hσr hφ hl
    simp only [sub_zero, one_mul] at hU hH
    obtain ⟨K, hKY, hK, hUK⟩ := h.exists_isCompact_transport hβ hβO hU
    obtain ⟨H', Ψ, hΨ, hΨK⟩ := (h.isRegularFibre (hβO 1 h1)).exists_compact_flow hH hK hKY
    rw [hF] at hΨ
    refine ⟨c, σ, fun y s => l 0 1 (max s 1) (φ 0 0 (min s 1) y), H', Ψ, hcR, hU, hΨ,
      fun y hy => ?_⟩
    have hyR := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 hy.2) 2
    rw [hΨK _ (hUK y hy.1 (by linarith)) 1 h1]
    have h3 : φ 1 0 1 y = θ 0 0 1 y := hφ.eq_of_eqOn hθ h1 h0 (by simp) (by simp) (by simp)
      (fun _ _ => rfl) hy.1
    simp only [max_eq_left (by linarith : 1 ≤ 1 + σ), min_eq_right (by linarith : 1 ≤ 1 + σ),
      hl.comp, hl.self, hφ.comp, hφ.self, sub_self, zero_mul, add_zero, h3]

end SeidelSmith.Transport

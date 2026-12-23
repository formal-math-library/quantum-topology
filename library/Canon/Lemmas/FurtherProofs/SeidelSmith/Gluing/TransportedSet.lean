/-
Compact sets under rescaled transport.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Rescaled

/-!
# Compact sets under rescaled transport

## Main results

* `SeidelSmith.Transport.IsTameFamily.isCompact_image_transport`
-/

open EmbeddedKahler Set
open scoped ContDiff

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}

/-- The image of a compact set under rescaled transport in a tame family is compact. -/
theorem IsTameFamily.isCompact_image_transport (h : IsTameFamily G O) {β : ℝ → B}
    (hβ : ContDiff ℝ ∞ β) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c τ : ℝ} {L : Set E}
    {U : E → ℝ → E} (hL : IsCompact L) (hLG : L ⊆ level G (β 0))
    (hU : IsRescaledTransport (fun s => level G (β s)) c τ U) (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) :
    IsCompact ((fun y => U y (1 + τ)) '' L) := by
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hβO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => τ)
    contDiff_const (ordConnected_Icc (a := (0 : ℝ)) (b := 1)) (S := univ)
    fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨l, hl⟩ := h.exists_isEvolution (isCompact_singleton (x := β 1))
    (singleton_subset_iff.2 (hβO 1 (right_mem_Icc.2 zero_le_one))) (b := fun _ : ℝ × ℝ => β 1)
    contDiff_const (σ := fun _ => -1) contDiff_const (ordConnected_univ (α := ℝ)) (S := univ)
    fun _ _ _ _ => rfl
  have hf : Continuous fun y => l 0 1 (1 + τ) (φ 0 0 1 y) :=
    hl.contDiff.continuous.comp (f := fun y => (0, 1, 1 + τ, φ 0 0 1 y))
      (continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
        (hφ.contDiff.continuous.comp (f := fun y : E => (0, 0, 1, y)) (by fun_prop)))))
  rw [image_congr fun y hy =>
    h.eq_of_isRescaledTransport hφ hl (mem_univ 0) hβO rfl hU (hLG hy) (hc y hy)]
  exact hL.image hf

end SeidelSmith.Transport

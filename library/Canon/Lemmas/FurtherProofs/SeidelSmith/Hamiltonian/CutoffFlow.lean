/-
Flows of Hamiltonian fields on the levels of a holomorphic map, cut off outside a compact set.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.RegularFibre

/-!
# Flows of Hamiltonian fields that are cut off

The Hamiltonian field of a time-dependent function on the levels of a holomorphic map `G` is
defined where the derivative of `G` is onto.  Multiplied by a function of compact support there,
it has a global flow, which is smooth in all variables and preserves the levels.

## Main definitions

* `SeidelSmith.IsCutoffFlow G H χ Θ`: the flow of the field of `H` multiplied by `χ`.

## Main results

* `SeidelSmith.IsRegularFibre.exists_cutoffFlow`: existence, with parameters.
-/

open Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- The maps `Θ s t`, from the time `s` to the time `t`, are the flow of the Hamiltonian field of
`H` on the levels of `G`, multiplied by the function `χ`. -/
structure IsCutoffFlow (G : E → W) (H : ℝ → E → ℝ) (χ : E → ℝ) (Θ : ℝ → ℝ → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × E => Θ p.1 p.2.1 p.2.2
  self : ∀ s y, Θ s s y = y
  trans : ∀ r s t y, Θ s t (Θ r s y) = Θ r t y
  map_eq : ∀ s t y, G (Θ s t y) = G y
  hasDerivAt : ∀ s t y, HasDerivAt (fun r => Θ s r y)
    (χ (Θ s t y) • hamiltonianField G (Θ s t y) (fderiv ℝ (H t) (Θ s t y))) t

namespace IsRegularFibre

variable [FiniteDimensional ℂ W] {G : E → W} {Y : Set E} (h : IsRegularFibre G Y)
include h

/-- The Hamiltonian field of a family of functions is smooth in all variables where the derivative
of `G` is onto. -/
theorem contDiffOn_hamiltonianField_fderiv {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {H : Q → E → ℝ} {z : Q → E} (hH : ContDiff ℝ ∞ (uncurry H)) (hz : ContDiff ℝ ∞ z) :
    ContDiffOn ℝ ∞ (fun q => hamiltonianField G (z q) (fderiv ℝ (H q) (z q)))
      {q | Surjective (fderiv ℂ G (z q))} :=
  (h.contDiffOn_hamiltonianField.comp hz.contDiffOn fun _ hq => hq).clm_apply
    (hH.fderiv hz (by simp)).contDiffOn

/-- **Cut off flows exist**, with smooth dependence on parameters. -/
theorem exists_cutoffFlow {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {H : P → ℝ → E → ℝ}
    (hH : ContDiff ℝ ∞ fun p : P × ℝ × E => H p.1 p.2.1 p.2.2) {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ {y | Surjective (fderiv ℂ G y)}) :
    ∃ Θ : P → ℝ → ℝ → E → E,
      ContDiff ℝ ∞ (fun p : P × ℝ × ℝ × E => Θ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ a, IsCutoffFlow G (H a) χ (Θ a) := by
  let X : P × ℝ × E → E := fun p =>
    χ p.2.2 • hamiltonianField G p.2.2 (fderiv ℝ (H p.1 p.2.1) p.2.2)
  have hH' : ContDiff ℝ ∞ (uncurry fun p : P × ℝ × E => H p.1 p.2.1) :=
    hH.comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))
  have hXU := h.contDiffOn_hamiltonianField_fderiv hH' (contDiff_snd.comp contDiff_snd)
  have hU : IsOpen {p : P × ℝ × E | Surjective (fderiv ℂ G p.2.2)} :=
    h.isOpen_regular.preimage (continuous_snd.comp continuous_snd)
  have hX : ContDiff ℝ ∞ X := contDiff_smul_of_tsupport_subset hU
    (hχ.comp (contDiff_snd.comp contDiff_snd))
    ((tsupport_comp_subset_preimage χ (continuous_snd.comp continuous_snd)).trans
      (preimage_mono hs)) hXU
  obtain ⟨Θ, hΘ, h1, h2, h3⟩ := exists_familyEvolution hX hc fun a s y hy => by
    simp [X, image_eq_zero_of_notMem_tsupport hy]
  refine ⟨Θ, hΘ, fun a => ⟨hΘ.comp (contDiff_prodMk_right a), h1 a, h3 a, fun s t y => ?_, h2 a⟩⟩
  have hd : ∀ r, HasDerivAt (fun r => G (Θ a s r y)) 0 r := fun r => by
    have h4 := (h.contDiff.differentiable (by simp) (Θ a s r y)).hasFDerivAt.comp_hasDerivAt r
      (h2 a s r y)
    refine h4.congr_deriv ?_
    simp only [X]
    rw [map_smul, h.fderiv_real]
    simp [fderiv_hamiltonianField]
  have h4 := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt)
    (fun r => (hd r).deriv) t s
  rwa [h1] at h4

end IsRegularFibre

end SeidelSmith

/-
Monodromies of homotopic loops in a tame family are isotopic.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Alexander
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Isotopy
import Canon.SymplecticKhovanov.Invariant.Data

/-!
# Monodromy is unique up to isotopy

Two monodromies of homotopic loops differ on every ball by Hamiltonian flows.

## Main results

* `SeidelSmith.Transport.IsTameFamily.areHamiltonianIsotopic_transport`: rescaled transports of one
  set are isotopic.
* `SeidelSmith.Transport.IsTameFamily.areHamiltonianIsotopic_monodromy`: so is its image under a
  monodromy.
* `SeidelSmith.Transport.IsTameFamily.areHamiltonianIsotopicMaps_of_homotopy`
-/

open EmbeddedKahler Function Set SymplecticKhovanov Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {W : Type*} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {G : B × E → W}
  {O : Set B}

/-- A flow carries the image of a rescaled transport to an isotopic set. -/
theorem Transport.IsTameFamily.areHamiltonianIsotopic_flow_transport (h : IsTameFamily G O)
    {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c σ : ℝ} {L : Set E}
    {U : E → ℝ → E} (hU : IsRescaledTransport (fun s => level G (β s)) c σ U)
    (hL : ∀ y ∈ L, y ∈ level G (β 0) ∧ ‖y‖ ^ 2 / 4 ≤ c) {H : ℝ → E → ℝ}
    {Φ : ℝ → E → E} (hΦ : IsExactHamiltonianIsotopy (level G (β 1)) H Φ) :
    AreHamiltonianIsotopic (level G (β 1)) ((fun y => U y (1 + σ)) '' L)
      ((fun y => Φ 1 (U y (1 + σ))) '' L) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨K, hKY, hK, hUK⟩ := h.exists_isCompact_transport hβ hβO hU
  obtain ⟨H', Φ', hΦ', hΦK⟩ := (h.isRegularFibre (hβO 1 h1)).exists_compact_flow hΦ hK hKY
  have hUK' : ∀ y ∈ L, U y (1 + σ) ∈ K := fun y hy => hUK y (hL y hy).1 (hL y hy).2
  refine ⟨image_subset_iff.2 fun y hy => hKY (hUK' y hy), H', Φ', hΦ', ?_⟩
  rw [image_image]
  exact image_congr fun y hy => hΦK _ (hUK' y hy) 1 h1

/-- **Rescaled transports of one set** along homotopic paths are isotopic. -/
theorem Transport.IsTameFamily.areHamiltonianIsotopic_transport (h : IsTameFamily G O)
    {b : ℝ × ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {b₀ b₁ : B}
    (hb₀ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = b₀) (hb₁ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = b₁)
    {c c' σ σ' : ℝ} {L : Set E} {U U' : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (b (0, s))) c σ U)
    (hU' : IsRescaledTransport (fun s => level G (b (1, s))) c' σ' U')
    (hL : ∀ y ∈ L, y ∈ level G b₀ ∧ ‖y‖ ^ 2 / 4 ≤ c ∧ ‖y‖ ^ 2 / 4 ≤ c') :
    AreHamiltonianIsotopic (level G b₁) ((fun y => U y (1 + σ)) '' L)
      ((fun y => U' y (1 + σ')) '' L) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨H, χ, hχ, hUχ⟩ := h.exists_isotopy_transport hb hbO hb₀ hb₁ hU hU'
  have h1 := h.areHamiltonianIsotopic_flow_transport (hb.comp (contDiff_prodMk_right 0))
    (hbO 0 h0) hU (fun y hy =>
      ⟨by simpa only [comp_apply, hb₀ 0 h0] using (hL y hy).1, (hL y hy).2.1⟩)
    (by simpa only [comp_apply, hb₁ 0 h0] using hχ)
  rw [image_congr fun y hy => hUχ y (hL y hy).1 (hL y hy).2.1 (hL y hy).2.2] at h1
  simpa only [comp_apply, hb₁ 0 h0] using h1

/-- **A monodromy carries a set to its rescaled transport**, up to isotopy. -/
theorem Transport.IsTameFamily.areHamiltonianIsotopic_monodromy (h : IsTameFamily G O)
    {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) (hβO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c σ : ℝ} {L : Set E}
    {U : E → ℝ → E} (hU : IsRescaledTransport (fun s => level G (β s)) c σ U)
    (hL : ∀ y ∈ L, y ∈ level G (β 0) ∧ ‖y‖ ^ 2 / 4 ≤ c) {Φ : E → E}
    (hΦ : IsMonodromy (fun s => level G (β s)) Φ) :
    AreHamiltonianIsotopic (level G (β 0)) ((fun y => U y (1 + σ)) '' L) (Φ '' L) := by
  obtain ⟨hF, -, hΦR⟩ := hΦ
  obtain ⟨c', σ', U', H, Ψ, hc', hU', hΨ, hUΨ⟩ := hΦR (c + 1)
  obtain ⟨H₁, χ, hχ, hUχ⟩ := h.exists_isotopy_transport (b := fun p => β p.2)
    (b₀ := β 0) (b₁ := β 1) (hβ.comp contDiff_snd) (fun _ _ => hβO) (fun _ _ => rfl)
    (fun _ _ => rfl) hU hU'
  obtain ⟨H₂, hΨ₂, -⟩ := exists_concat_flow hχ (hF ▸ hΨ.toIsExactHamiltonianIsotopy)
  have h1 := h.areHamiltonianIsotopic_flow_transport hβ hβO hU hL hΨ₂
  have h3 : ∀ y ∈ L, Ψ 1 (χ 1 (U y (1 + σ))) = Φ y := fun y hy => by
    obtain ⟨hyY, hyc⟩ := hL y hy
    have hyR : ‖y‖ ≤ c + 1 := by nlinarith [sq_nonneg (‖y‖ - 2)]
    have hyc' := pow_le_pow_left₀ (norm_nonneg y) hyR 2
    rw [hUχ y hyY hyc (by linarith)]
    exact hUΨ y ⟨hyY, mem_closedBall_zero_iff.2 hyR⟩
  simp only [firstTime_one, secondTime_one, image_congr h3] at h1
  simpa only [hF] using h1

/-- **Monodromies of homotopic loops are isotopic.** -/
theorem Transport.IsTameFamily.areHamiltonianIsotopicMaps_of_homotopy (h : IsTameFamily G O)
    {b : ℝ × ℝ → B} (hb : ContDiff ℝ ∞ b)
    (hbO : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, b (r, s) ∈ O) {b₀ b₁ : B}
    (hb₀ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 0) = b₀) (hb₁ : ∀ r ∈ Icc (0 : ℝ) 1, b (r, 1) = b₁)
    {Φ Φ' : E → E} (hΦ : IsMonodromy (fun s => level G (b (0, s))) Φ)
    (hΦ' : IsMonodromy (fun s => level G (b (1, s))) Φ') :
    AreHamiltonianIsotopicMaps (level G b₀) Φ Φ' := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hF, hΦe, hΦR⟩ := hΦ
  obtain ⟨-, hΦe', hΦR'⟩ := hΦ'
  simp only [hb₀ 0 h0, hb₀ 1 h1, hb₁ 0 h0] at hF hΦe hΦe'
  refine ⟨hΦe, hΦe', fun K hKY hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨c, σ, U, H, Ψ, hc, hU, hΨ, hUΨ⟩ := hΦR R
  obtain ⟨c', σ', U', H', Ψ', hc', hU', hΨ', hUΨ'⟩ := hΦR' R
  obtain ⟨H₁, χ, hχ, hUχ⟩ := h.exists_isotopy_transport hb hbO hb₀ hb₁ hU hU'
  simp only [hb₀ 0 h0, hb₀ 1 h1] at hΨ hΨ' hUΨ hUΨ'
  rw [hF] at hχ
  -- the flows lead from the first monodromy to the second one
  obtain ⟨Ψ₀, hΨ₀, hΨ0⟩ := exists_reverse_flow hΨ.toIsExactHamiltonianIsotopy
  obtain ⟨H₂, hχ₂, -⟩ := exists_concat_flow hΨ₀ hχ
  obtain ⟨H₃, hχ₃, -⟩ := exists_concat_flow hχ₂ hΨ'.toIsExactHamiltonianIsotopy
  obtain ⟨H₄, Θ, hΘ, hΘ1⟩ := (h.isRegularFibre (hb₀ 0 h0 ▸ hbO 0 h0 0 h0)).exists_compact_flow hχ₃
    (hK.image_of_continuousOn (hΦe.contDiffOn.continuousOn.mono hKY))
    ((image_mono hKY).trans hΦe.bijOn.mapsTo.image_subset)
  refine ⟨H₄, Θ, hΘ, fun y hy => ?_⟩
  have hyc : ‖y‖ ^ 2 / 4 ≤ R ^ 2 / 4 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg y) (mem_closedBall_zero_iff.1 (hR hy)) 2
    linarith
  have hUY := (hU.isLiouvilleLine y (by simpa only [hb₀ 0 h0] using hKY hy) (hyc.trans hc) (1 + σ)
    (right_mem_Icc.2 (by linarith [hU.rescaling_pos]))).1
  simp only [hb₁ 0 h0, hF] at hUY
  rw [hΘ1 _ (mem_image_of_mem Φ hy) 1 h1]
  simp only [firstTime_one, secondTime_one]
  rw [← hUΨ y ⟨hKY hy, hR hy⟩, hΨ0 _ hUY, sub_self, hΨ.map_zero _ hUY,
    hUχ y (hKY hy) (hyc.trans hc) (hyc.trans hc'), hUΨ' y ⟨hKY hy, hR hy⟩]

end SeidelSmith

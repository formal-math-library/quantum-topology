import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Lagrangian

/-!
# Lagrangians of moving matchings

When the arcs of a crossingless matching move smoothly, and their endpoints with them, parallel
transport carries the Lagrangian of the matching along.  So the Lagrangians at the ends are joined,
with any gradings, up to the addition of an integer.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily.areHamiltonianIsotopic_transport`
* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily.exists_areJoined`
-/

open Set Function EmbeddedKahler SymplecticKhovanov SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

/-- **Transport along a path of exact Lagrangians** carries its start to its end, up to isotopy. -/
theorem IsExactPath.areExactIsotopic_transport {B E W : Type} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [FiniteDimensional ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {G : B × E → W} {O : Set B} {d : ℕ} {L : Set E} {β : ℝ → B} {f : ℝ → E → E}
    (hf : IsExactPath d (fun r => level G (β r)) L f) (h : IsTameFamily G O) (hβ : ContDiff ℝ ∞ β)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, β s ∈ O) {c σ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun s => level G (β s)) c σ U) (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) :
    AreExactIsotopic d (level G (β 1)) ((fun y => U y (1 + σ)) '' L) (f 1 '' L) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hY := h.isRegularFibre (hO 1 h1)
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hO) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd)
    (σ := fun _ => 0) contDiff_const (S := univ) (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    fun _ _ s hs => mem_image_of_mem β hs
  have h2 := hf.evolution (b := fun p => β p.2) (p := fun r => r) (q := fun _ => 1) h
    contDiff_const (subset_univ _) ordConnected_Icc hφ contDiff_id contDiff_const (fun _ hr => hr)
    (fun _ _ => h1) hO
  have h3 := carried_eq_image h hφ (q := 0) trivial rfl Subset.rfl hO
    (fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h0 hy)
  rw [← h3] at h2
  obtain ⟨g, hg, hg'⟩ := exists_isExactPath_rescaled h hβ hO hU hc hf.start
  refine AreExactIsotopic.trans hY (AreExactIsotopic.symm hY ⟨g, hg, hg'⟩) ⟨_, h2, ?_⟩
  rw [h3]
  simp only [image_image, hφ.comp, hφ.self]

namespace IsMatchingFamily

variable {n : ℕ} {ε : ℝ} {δ : ℝ → Fin n → ℝ → ℂ} (h : IsMatchingFamily ε δ) {L L' : Set (Slice n)}
include h

/-- A path between given Lagrangians of the matchings at the ends of the family. -/
theorem exists_isExactPath_between (hn : 1 ≤ n) (hL : IsMatchingLagrangian n (δ 0) L)
    (hL' : IsMatchingLagrangian n (δ 1) L') :
    ∃ f, IsExactPath (2 * n) (fun r => level (fibreEquation n) (endpoints (δ r))) L f ∧
      f 1 '' L = L' := by
  obtain ⟨f, hf, hf'⟩ := h.exists_isExactPath
  have h1 := areExactIsotopic_of_isMatching hL
  have h2 := areExactIsotopic_of_isMatching hL'
  rw [← hf' 1 (right_mem_Icc.2 zero_le_one)] at h2
  simp only [← level_fibreEquation hn] at hf h1 h2
  exact exists_isExactPath_of_isotopic (isTameFamily_fibreEquation hn) h.contDiff_endpoints
    (fun r hr => injective_endpoints (h.isCrossinglessMatching r hr)) hf h1 h2

/-- **Transport along moving arcs** carries the Lagrangian of the first matching to that of the
last, up to isotopy. -/
theorem areHamiltonianIsotopic_transport (hn : 1 ≤ n) (hL : IsMatchingLagrangian n (δ 0) L)
    {c σ : ℝ} {U : Slice n → ℝ → Slice n}
    (hU : IsRescaledTransport (fun r => fibre n (endpoints (δ r))) c σ U)
    (hc : ∀ y ∈ L, ‖y‖ ^ 2 / 4 ≤ c) (hL' : IsMatchingLagrangian n (δ 1) L') :
    AreHamiltonianIsotopic (fibre n (endpoints (δ 1))) ((fun y => U y (1 + σ)) '' L) L' := by
  obtain ⟨f, hf, rfl⟩ := h.exists_isExactPath_between hn hL hL'
  simp only [← level_fibreEquation hn] at hU ⊢
  have hO : ∀ r ∈ Icc (0 : ℝ) 1, endpoints (δ r) ∈ {μ : Fin (2 * n) → ℂ | Injective μ} :=
    fun r hr => injective_endpoints (h.isCrossinglessMatching r hr)
  exact (hf.areExactIsotopic_transport (isTameFamily_fibreEquation hn) h.contDiff_endpoints hO hU
    hc).areHamiltonianIsotopic ((isTameFamily_fibreEquation hn).isRegularFibre
      (hO 1 (right_mem_Icc.2 zero_le_one)))

/-- **Lagrangians of moving matchings are joined**, with any gradings, up to the addition of an
integer. -/
theorem exists_areJoined (hn : 1 ≤ n) (hL : IsMatchingLagrangian n (δ 0) L)
    (hL' : IsMatchingLagrangian n (δ 1) L') {a a' : Slice n → ℝ}
    (ha : IsGrading (fibreVolume n) L a) (ha' : IsGrading (fibreVolume n) L' a') :
    ∃ m : ℤ, AreJoined (fibreVolume n) (fun r => fibre n (endpoints (δ r))) L a L'
      fun y => a' y + m := by
  obtain ⟨f, hf, rfl⟩ := h.exists_isExactPath_between hn hL hL'
  simp only [← level_fibreEquation hn]
  have := (simplyConnected_of_isSpherePower (isSpherePower_of_isMatching hL)).1
  exact hf.exists_areJoined (isTameFamily_fibreEquation hn) (isVolumeFamily_fibreEquation hn)
    (fun r hr => injective_endpoints (h.isCrossinglessMatching r hr))
    (isPreconnected_iff_preconnectedSpace.2 inferInstance) ha ha'

end IsMatchingFamily

end FurtherTheory.SymplecticKhovanov

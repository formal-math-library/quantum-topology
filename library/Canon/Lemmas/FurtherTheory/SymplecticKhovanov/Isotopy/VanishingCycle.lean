import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactIsotopic

/-!
# Vanishing cycles carried back

A relative vanishing cycle at a late time of a path is carried back to the start by rescaled
transport along the reversed path.  If the vanishing cycle at the start is an exact Lagrangian, then
the result is isotopic to it.

## Main result

* `FurtherTheory.SymplecticKhovanov.areExactIsotopic_vanishingSet`
-/

open Set Function EmbeddedKahler SeidelSmith SeidelSmith.Transport
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {G : B × E → W} {O : Set B} {d : ℕ}

/-- **Rescaled transport back to the start carries a vanishing cycle to an isotopic one.** -/
theorem areExactIsotopic_vanishingSet (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β)
    (hO : ∀ s ∈ Ico (0 : ℝ) 1, β s ∈ O) {K : Set E}
    (hK : IsExactPath d (fun _ => level G (β 0)) (vanishingSet (fun s => level G (β s)) K 0)
      fun _ => id) {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) {c σ : ℝ} {U : E → ℝ → E}
    (hU : IsRescaledTransport (fun r => level G (β (e * (1 - r)))) c σ U)
    (hc : ∀ y ∈ vanishingSet (fun s => level G (β s)) K e, ‖y‖ ^ 2 / 4 ≤ c) :
    AreExactIsotopic d (level G (β 0)) (vanishingSet (fun s => level G (β s)) K 0)
      ((fun y => U y (1 + σ)) '' vanishingSet (fun s => level G (β s)) K e) := by
  have hOe : ∀ s ∈ Icc 0 e, β s ∈ O := fun s hs => hO s ⟨hs.1, hs.2.trans_lt h1⟩
  have he : ∀ r ∈ Icc (0 : ℝ) 1, e * (1 - r) ∈ Icc 0 e := fun r hr =>
    ⟨mul_nonneg h0 (sub_nonneg.2 hr.2), mul_le_of_le_one_right h0 (by linarith [hr.1])⟩
  have ha : ContDiff ℝ ∞ fun r : ℝ => e * (1 - r) := by fun_prop
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous)
    (image_subset_iff.2 hOe) (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => 0)
    contDiff_const (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem β hs
  obtain ⟨ψ, hψ⟩ := h.exists_isEvolution (isCompact_Icc.image (hβ.comp ha).continuous)
    (image_subset_iff.2 fun r hr => hOe _ (he r hr)) (b := fun p : ℝ × ℝ => β (e * (1 - p.2)))
    ((hβ.comp ha).comp contDiff_snd) (σ := fun _ => 0) contDiff_const (S := univ) ordConnected_Icc
    fun _ _ s hs => mem_image_of_mem _ hs
  have hV := hφ.image_vanishingSet h (q := 0) trivial rfl hβ h0 h1 Subset.rfl hO K
  have hA := (hK.evolution (b := fun p => β p.2) (p := fun _ => 0) (q := fun _ => e) h
    contDiff_const (subset_univ _) ordConnected_Icc hφ contDiff_const contDiff_const
    (fun _ _ => ⟨le_rfl, h0⟩) (fun _ _ => ⟨h0, le_rfl⟩) fun _ _ => hOe 0 ⟨le_rfl, h0⟩).start
  rw [hV] at hA
  obtain ⟨g, hg, hg'⟩ := exists_isExactPath_rescaled h (b := fun r => β (e * (1 - r)))
    (hβ.comp ha) (fun r hr => hOe _ (he r hr)) hU hc (hA.congr fun _ _ => by simp)
  have hback : carried (fun r => level G (β (e * (1 - r))))
      (vanishingSet (fun s => level G (β s)) K e) = vanishingSet (fun s => level G (β s)) K 0 := by
    rw [carried_eq_image h hψ (q := 0) trivial rfl Subset.rfl (fun r hr => hOe _ (he r hr))
      (fun y hy => by simpa using hA.mapsTo 0 (by simp) hy), ← hV, image_image]
    refine (image_congr fun y hy => ?_).trans (image_id' _)
    have hu := (hφ.isLine (q := 0) trivial ⟨le_rfl, h0⟩ (hK.mapsTo 0 (by simp) hy)).comp
      (ha.differentiable (by simp)) he
    have h2 := hψ.unique 0 trivial 0 1 Subset.rfl _ hu 1 (by simp)
    simp only [sub_self, mul_zero, hφ.self, sub_zero, mul_one] at h2
    exact h2.symm
  rw [hback] at hg hg'
  exact ⟨g, hg.congr fun _ _ => by simp, hg'⟩

end FurtherTheory.SymplecticKhovanov

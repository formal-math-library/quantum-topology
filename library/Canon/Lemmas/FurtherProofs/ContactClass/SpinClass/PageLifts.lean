/-
Spinors of two fields over both halves of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookLift

/-!
# Spinors of two fields

Two fields joined by segments without zeros on the closed page of angle `0` have lifts to spinors
over the two halves of the open book, equal on this page for each field, and equal for both where
the fields are.

## Main results

* `FurtherProofs.ContactClass.exists_halfBook_lifts`
-/

open Set Function PoleDegree HeegaardFloer FloerAnalysis.SpinClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {θ : M → ℂ}
  {H : ℝ → M ≃ₜ M}

/-- **Lifts of two fields over the halves of the book.** -/
theorem exists_halfBook_lifts (hH : IsContactDiagram.IsPageTurn L θ H)
    (hθ : ContinuousOn θ (⋃ i, range (L i))ᶜ) (hθ1 : ∀ x ∉ ⋃ i, range (L i), ‖θ x‖ = 1)
    {u v : M → ℝ × ℂ} (hu : Continuous u) (hv : Continuous v) (hu0 : ∀ q, u q ≠ 0)
    (hv0 : ∀ q, v q ≠ 0) (hseg : ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1},
      ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • u q + t • v q ≠ 0)
    {σ : M → ℂ × ℂ} (hσ : ContinuousOn σ ((⋃ i, range (L i)) ∪ {q | θ q = 1}))
    (hσu : ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}, IsSpinor (u q) (σ q) ∧ σ q ≠ 0) :
    ∃ s s' t t' : M → ℂ × ℂ,
      (ContinuousOn s {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0} ∧
        ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0}, IsSpinor (u q) (s q) ∧ s q ≠ 0) ∧
      (ContinuousOn s' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im} ∧
        ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im}, IsSpinor (u q) (s' q) ∧ s' q ≠ 0) ∧
      (ContinuousOn t {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0} ∧
        ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0}, IsSpinor (v q) (t q) ∧ t q ≠ 0) ∧
      (ContinuousOn t' {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im} ∧
        ∀ q ∈ {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im}, IsSpinor (v q) (t' q) ∧ t' q ≠ 0) ∧
      ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1},
        s' q = s q ∧ t' q = t q ∧ (u q = v q → t q = s q) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  obtain ⟨τ, hτ, hτv, hτσ⟩ := exists_lift_rel (isClosed_page hθ).isCompact
    (f := fun p : ℝ × M => (1 - p.1) • v p.2 + p.1 • u p.2) (by fun_prop)
    (fun p hp e => hseg p.2 hp.2 (1 - p.1) ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩ (by
      rw [sub_sub_cancel, add_comm]
      exact e)) hσ fun q hq => by simpa using hσu q hq
  have hτv' : ∀ q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}, IsSpinor (v q) (τ q) ∧ τ q ≠ 0 :=
    fun q hq => by simpa using hτv q hq
  have hlow : {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (-1 : ℝ) * (θ q).im} =
      {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0} := by simp
  have hup : {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (1 : ℝ) * (θ q).im} =
      {q | q ∈ ⋃ i, range (L i) ∨ 0 ≤ (θ q).im} := by simp
  obtain ⟨s, hs, hsu, hsσ⟩ := exists_lift_halfBook hH hθ hθ1 (Or.inr rfl) hu hu0 hσ hσu
  obtain ⟨s', hs', hsu', hsσ'⟩ := exists_lift_halfBook hH hθ hθ1 (Or.inl rfl) hu hu0 hσ hσu
  obtain ⟨t, ht, htv, htτ⟩ := exists_lift_halfBook hH hθ hθ1 (Or.inr rfl) hv hv0 hτ hτv'
  obtain ⟨t', ht', htv', htτ'⟩ := exists_lift_halfBook hH hθ hθ1 (Or.inl rfl) hv hv0 hτ hτv'
  rw [hlow] at hs hsu ht htv
  rw [hup] at hs' hsu' ht' htv'
  refine ⟨s, s', t, t', ⟨hs, hsu⟩, ⟨hs', hsu'⟩, ⟨ht, htv⟩, ⟨ht', htv'⟩, fun q hq => ⟨?_, ?_,
    fun e => ?_⟩⟩
  · rw [hsσ' q hq, hsσ q hq]
  · rw [htτ' q hq, htτ q hq]
  · rw [htτ q hq, hsσ q hq, hτσ q hq fun r _ => ?_]
    simp only [e, ← add_smul]
    simp

end FurtherProofs.ContactClass

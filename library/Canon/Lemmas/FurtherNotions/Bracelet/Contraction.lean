/-
The contraction of a trivial loop of a curve diagram.
-/
import Canon.Skein.Diagram.Curve

/-!
# Trivial loops contract

* `FurtherNotions.Bracelet.exists_contraction`: a trivial loop of a curve diagram is freely homotopic to
  a constant loop in the surface without the marked points.
-/

open Set Function

namespace FurtherNotions.Bracelet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- **A trivial loop contracts** off the marked points. -/
theorem exists_contraction {D : CurveDiagram I S P} {j : Fin D.nL}
    (h : D.IsTrivialComponent (.inr j)) :
    ∃ (F : C(ℝ × ℝ, ((P : Set S)ᶜ : Set S))) (x : ((P : Set S)ᶜ : Set S)),
      (∀ s, (F (0, s) : S) = D.path (.inr j) s) ∧ (∀ s, F (1, s) = x) ∧
        ∀ t, Periodic (fun s => F (t, s)) 1 := by
  obtain ⟨F, x, hF, hF', ⟨hP, hx⟩, hper⟩ := h
  have hFP : ∀ t : unitInterval, ∀ s, F (t, s) ∈ (P : Set S)ᶜ := fun t s => by
    rcases t.2.2.lt_or_eq with ht | ht
    · have h1 : F (t, Int.fract s) = F (t, s) := by
        rw [← Int.self_sub_floor, ← mul_one ((⌊s⌋ : ℤ) : ℝ)]
        exact (hper t).sub_int_mul_eq _
      rw [← h1]
      exact hP t ⟨t.2.1, ht⟩ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · rw [ht, (hF' s trivial).2]
      exact hx rfl
  let pr : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hprc : Continuous pr := continuous_projIcc
  refine ⟨⟨fun p => ⟨F (pr p.1, p.2), hFP _ _⟩, (hF.comp_continuous (by fun_prop) fun p =>
    ⟨(pr p.1).2, trivial⟩).subtype_mk _⟩, ⟨x, hx rfl⟩, fun s => ?_, fun s => Subtype.ext ?_,
    fun t s => Subtype.ext (hper _ s)⟩
  · change F (pr 0, s) = _
    rw [show pr 0 = 0 from projIcc_left zero_le_one]
    exact (hF' s trivial).1
  · change F (pr 1, s) = x
    rw [show pr 1 = 1 from projIcc_right zero_le_one]
    exact (hF' s trivial).2

end FurtherNotions.Bracelet

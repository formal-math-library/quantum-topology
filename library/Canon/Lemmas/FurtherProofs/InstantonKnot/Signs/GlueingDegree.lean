/-
Degrees modulo two of the limits of operators over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherOrder

/-!
# Degrees of limits

The parities of the indices of operators over a cylinder add up when cylinders are joined.  If some
limits have degrees whose sums are these parities, then all limits have.

## Main result

* `FurtherProofs.InstantonKnot.exists_degree_of_isGlueing`
-/

open Filter

namespace FurtherProofs.InstantonKnot

/-- Degrees of the limits in `A` extend to all limits, if the operators between other limits have an
even index. -/
theorem exists_degree_of_isGlueing {E F A C ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F] [Nonempty C]
    {l : Filter ι} [l.NeBot] {P : ι → Pieces E F (E × E) (F × F)}
    {𝒟 : A ⊕ C → A ⊕ C → Set (E →L[ℝ] F)} {d₀ : A → ZMod 2}
    (h : ∀ r s t, IsGlueing l P (𝒟 r t) (𝒟 r s) (𝒟 s t))
    (h₀ : ∀ s t, HasParity (𝒟 (.inl s) (.inl t)) (d₀ s + d₀ t))
    (h₁ : ∀ s t, HasParity (𝒟 (.inr s) (.inr t)) 0) :
    ∃ d : A ⊕ C → ZMod 2, (∀ s, d (.inl s) = d₀ s) ∧ (∀ s t, d (.inr s) = d (.inr t)) ∧
      ∀ s t, HasParity (𝒟 s t) (d s + d t) := by
  obtain ⟨c⟩ := (inferInstance : Nonempty C)
  have h2 : (2 : ZMod 2) = 0 := rfl
  choose π hπ using fun s t => (h s s t).second.exists_hasParity
  have h3 (r s t : A ⊕ C) : π r t = π r s + π s t :=
    (hπ r t).unique ((h r s t).hasParity (hπ r s) (hπ s t)) (h r s t).whole
  obtain ⟨e, he⟩ : ∃ e, ∀ s, π (.inl s) (.inr c) + e = d₀ s := by
    rcases isEmpty_or_nonempty A with _ | ⟨⟨a⟩⟩
    · exact ⟨0, isEmptyElim⟩
    · refine ⟨π (.inl a) (.inr c) + d₀ a, fun s => ?_⟩
      linear_combination h3 (.inl s) (.inl a) (.inr c) + (π (.inl a) (.inr c) + d₀ a) * h2 +
        (hπ _ _).unique (h₀ s a) (h (.inl s) (.inl s) (.inl a)).second
  refine ⟨fun s => π s (.inr c) + e, he, fun s t => ?_, fun s t => ?_⟩
  · have h4 (s : C) : π (.inr s) (.inr c) = 0 :=
      (hπ _ _).unique (h₁ s c) (h (.inr s) (.inr s) (.inr c)).second
    show π (.inr s) (.inr c) + e = π (.inr t) (.inr c) + e
    rw [h4, h4]
  · have h4 : π s (.inr c) + e + (π t (.inr c) + e) = π s t := by
      linear_combination h3 s t (.inr c) + (π t (.inr c) + e) * h2
    exact h4 ▸ hπ s t

end FurtherProofs.InstantonKnot

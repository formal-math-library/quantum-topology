/-
Special ribbon graphs with the same flags are isotopic.
-/
import Canon.Skein.Hecke.Basic

/-!
# Graphs with the same flags

A special ribbon graph enters isotopy, stacking and the local relations only through its flags.
We show that two graphs with the same flags are isotopic, by the motion that does not move, so
they have one class in the skein module, and that stacking sees only the flags.

## Main results

* `Homfly.SpecialRibbonGraph.isotopic_of_flags_eq`: equal flags give isotopic graphs.
* `Homfly.skeinClass_eq_of_flags_eq`: and one class.
* `Homfly.SpecialRibbonGraph.IsStacking.of_flags_eq`: stacking sees only the flags.
-/

open Set unitInterval

namespace Homfly

namespace SpecialRibbonGraph

variable {N : ℕ} {ℓ₀ ℓ₁ ℓ₂ : FramedPoints}

/-- Two graphs with the same flags are isotopic, by the motion that does not move. -/
theorem isotopic_of_flags_eq {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁} (h : R.flags = R'.flags) :
    Isotopic R R' :=
  ⟨⟨Prod.snd, continuous_snd⟩, fun _ => ⟨Homeomorph.refl _, rfl⟩, fun _ => rfl,
    fun _ => ⟨R, by simp⟩, by simp [h]⟩

/-- Stacking sees only the flags of the three graphs. -/
theorem IsStacking.of_flags_eq {R₁ R₁' : SpecialRibbonGraph N ℓ₀ ℓ₁}
    {R₂ R₂' : SpecialRibbonGraph N ℓ₁ ℓ₂} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₂}
    (h : R₁.IsStacking R₂ R) (h₁ : R₁.flags = R₁'.flags) (h₂ : R₂.flags = R₂'.flags)
    (h₃ : R.flags = R'.flags) : R₁'.IsStacking R₂' R' := by
  rw [IsStacking] at h ⊢
  rw [← h₁, ← h₂, ← h₃]
  exact h

end SpecialRibbonGraph

open SpecialRibbonGraph

/-- Two graphs with the same flags have one class in the skein module. -/
theorem skeinClass_eq_of_flags_eq {k : Type*} [Field k] (x : kˣ) {N : ℕ}
    {ℓ₀ ℓ₁ : FramedPoints} {R R' : SpecialRibbonGraph N ℓ₀ ℓ₁} (h : R.flags = R'.flags) :
    skeinClass x R = skeinClass x R' := by
  rw [skeinClass, skeinClass, Submodule.Quotient.eq]
  exact Submodule.subset_span
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨R, R', isotopic_of_flags_eq h, rfl⟩)))))

end Homfly

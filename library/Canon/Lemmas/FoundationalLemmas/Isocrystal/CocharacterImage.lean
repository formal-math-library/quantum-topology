import Canon.RingTheory.WittVector.Isocrystal.Kottwitz
import Mathlib.LinearAlgebra.RootSystem.OfBilinear

/-!
# The image of a cocharacter in the coinvariants of the fundamental group

`μ ↦ μ♭` kills the coroots and the differences `γ μ - μ`, and is injective for a torus with
trivial action.
-/

noncomputable section

namespace FoundationalLemmas.Isocrystal

variable {ι M N Γ : Type} [AddCommGroup M] [AddCommGroup N] [Group Γ]

/-- `μ♭` vanishes on every coroot. -/
theorem cocharacterImage_coroot (P : RootPairing ι ℤ M N) (ρ : Representation ℤ Γ N) (i : ι) :
    P.cocharacterImage ρ (P.coroot i) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2
    (Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩))

/-- `μ♭` is invariant under `Γ`. -/
theorem cocharacterImage_apply (P : RootPairing ι ℤ M N) (ρ : Representation ℤ Γ N) (γ : Γ)
    (μ : N) : P.cocharacterImage ρ (ρ γ μ) = P.cocharacterImage ρ μ :=
  (Submodule.Quotient.eq _).2
    (Submodule.mem_sup_right (Representation.Coinvariants.sub_mem_ker γ μ))

/-- For a torus, that is with no coroots, and a trivial action of `Γ`, `μ♭` determines `μ`. -/
theorem cocharacterImage_injective_of_torus (P : RootPairing ι ℤ M N) [IsEmpty ι]
    (ρ : Representation ℤ Γ N) (hρ : ∀ γ μ, ρ γ μ = μ) :
    Function.Injective (P.cocharacterImage ρ) := by
  intro μ μ' h
  have hker : Representation.Coinvariants.ker ρ = ⊥ := Submodule.span_eq_bot.2 fun x hx => by
    obtain ⟨⟨γ, v⟩, rfl⟩ := hx
    simp [hρ]
  have h' := (Submodule.Quotient.eq _).1 h
  simpa [hker, Set.range_eq_empty, sub_eq_zero] using h'

end FoundationalLemmas.Isocrystal

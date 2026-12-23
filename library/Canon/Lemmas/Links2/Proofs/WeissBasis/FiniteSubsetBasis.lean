/-
Bases of unions of discs and bases for the Weiss topology.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.RepExtension.Basis
import Canon.Published2.WeissBasis

/-!
# Bases of unions of discs

The proofs give a system of functors on a family of unions of discs which has a member between every
finite set of points and every open set around it (`Bridge.IsFiniteSubsetBasis`).  These families
are the bases for the Weiss topology (`Published2.WeissBasis.IsWeissBasis`) made of unions of discs.

## Main result

* `Published2.Links.WeissBasis.isFiniteSubsetBasis_iff_isWeissBasis`
-/

open FactorizationHomology TopologicalSpace Set

namespace Published2.Links.WeissBasis

open Published2.WeissBasis

/-- **A family of unions of discs has a member between every finite set of points and every open set
around it exactly when it is a basis for the Weiss topology**, in every space. -/
theorem isFiniteSubsetBasis_iff_isWeissBasis {n : ℕ} {M : Type*} [TopologicalSpace M]
    (Q : Canon.DiscOpens n M → Prop) :
    Bridge.IsFiniteSubsetBasis Q ↔ IsWeissBasis {V | ∃ W, Q W ∧ (W.toOpens : Set M) = V} := by
  constructor
  · intro h U hU
    refine ⟨?_, fun S hS hSU => ?_⟩
    · rintro V ⟨⟨W, -, rfl⟩, hV⟩
      exact ⟨W.toOpens.2, hV⟩
    · obtain ⟨W, hW, hSW, hWU⟩ := h S hS ⟨U, hU⟩ hSU
      exact ⟨W.toOpens, ⟨⟨W, hW, rfl⟩, hWU⟩, hSW⟩
  · intro h S hS O hSO
    obtain ⟨V, ⟨⟨W, hW, rfl⟩, hWO⟩, hSW⟩ := (h O O.2).2 S hS hSO
    exact ⟨W, hW, hSW, hWO⟩

end Published2.Links.WeissBasis

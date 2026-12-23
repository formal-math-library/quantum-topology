/-
Fine families of open sets of a surface and bases for the Weiss topology.
-/
import Canon.Lemmas.RibbonGraph.Surface.Locality.System
import Canon.Published2.WeissBasis

/-!
# Fine families of open sets

A family of open sets is fine (`RibbonGraphB.IsFineBasis`) when every finite subset of an open set
lies in a member inside that open set. These are exactly the bases for the Weiss topology
(`Published2.WeissBasis.IsWeissBasis`) that consist of open sets.
-/

open TopologicalSpace Set

namespace Published2.Links.WeissBasis

open Published2.WeissBasis

variable {M : Type*} [TopologicalSpace M]

/-- **A family of open sets is fine exactly when it is a basis for the Weiss topology**, for every
family of open sets of every space. -/
theorem isFineBasis_iff_isWeissBasis (P : Opens M → Prop) :
    RibbonGraphB.IsFineBasis P ↔ IsWeissBasis {V | ∃ W : Opens M, P W ∧ (W : Set M) = V} := by
  constructor
  · intro h U hU
    refine ⟨?_, fun S hS hSU => ?_⟩
    · rintro V ⟨⟨W, -, rfl⟩, hV⟩
      exact ⟨W.2, hV⟩
    · obtain ⟨W, hW, hSW, hWU⟩ := h S ⟨U, hU⟩ hS hSU
      exact ⟨W, ⟨⟨W, hW, rfl⟩, hWU⟩, hSW⟩
  · intro h S O hS hSO
    obtain ⟨V, ⟨⟨W, hW, rfl⟩, hWO⟩, hSW⟩ := (h O O.2).2 S hS hSO
    exact ⟨W, hW, hSW, hWO⟩

/-- **A family of sets is a basis for the Weiss topology exactly when its members are open and form
a fine family.** -/
theorem isWeissBasis_iff_isFineBasis (𝔅 : Set (Set M)) :
    IsWeissBasis 𝔅 ↔
      (∀ V ∈ 𝔅, IsOpen V) ∧ RibbonGraphB.IsFineBasis fun W : Opens M => (W : Set M) ∈ 𝔅 := by
  have key (h : ∀ V ∈ 𝔅, IsOpen V) : {V | ∃ W : Opens M, (W : Set M) ∈ 𝔅 ∧ (W : Set M) = V} = 𝔅 :=
    Set.ext fun V => ⟨fun ⟨_, hW, e⟩ => e ▸ hW, fun hV => ⟨⟨V, h V hV⟩, hV, rfl⟩⟩
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => key h ▸ (isFineBasis_iff_isWeissBasis _).1 h'⟩
  have ho : ∀ V ∈ 𝔅, IsOpen V := fun V hV => ((h univ isOpen_univ).1 V ⟨hV, subset_univ V⟩).1
  exact ⟨ho, (isFineBasis_iff_isWeissBasis _).2 ((key ho).symm ▸ h)⟩

end Published2.Links.WeissBasis

/-
Joined cosets in the coverings of the graph of primitive vectors.
-/
import Canon.Lemmas.StableMappingClass.Torelli.CoveringGroup
import Canon.Published3.GroupTheory.CosetGraph

/-!
# Joined cosets

The proof that a group acts transitively on the primitive vectors of a lattice joins the cosets of a
subgroup whose representatives differ by an element `σ` or its inverse.  This is the official
coset graph of the set with the one element `σ`.
-/

namespace Published3.Links.JoinedCosets

variable {G : Type*} [Group G] {L : Subgroup G}

/-- **Joined cosets.**  Two cosets are joined by `σ` in the covering exactly when they are joined in
the coset graph of the set `{σ}`. -/
theorem joined_iff (σ : G) (x y : G ⧸ L) :
    StableMappingClass.Unimodular.CoverData.Joined σ x y ↔ AreJoinedCosets L {σ} x y := by
  constructor
  · rintro ⟨φ, e, rfl | rfl, rfl, rfl⟩
    · exact ⟨φ, σ, rfl, .inl ⟨rfl, by rw [zpow_one]⟩⟩
    · exact ⟨φ * σ ^ (-1 : ℤ), σ, rfl, .inr ⟨rfl, by simp⟩⟩
  · rintro ⟨φ, s, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨φ, 1, .inl rfl, rfl, by rw [zpow_one]⟩
    · exact ⟨φ * s, -1, .inr rfl, rfl, by simp⟩

end Published3.Links.JoinedCosets

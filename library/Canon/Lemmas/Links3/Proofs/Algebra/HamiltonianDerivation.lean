/-
Derivations of a first order deformation and the official Hamiltonian derivations.
-/
import Canon.Other.Proofs.Lemmas.Algebra.Derivation.Deformation
import Canon.Published3.Algebra.HamiltonianDerivation

/-!
# Hamiltonian derivations

The proofs choose the derivation that a lift `z` of a central element gives, and the official
predicate says that a map is this derivation.

## Main results

* `Published3.Links.isHamiltonianDerivation_iff`: the predicate holds for the chosen derivation
  alone.
-/

namespace Published3.Links

variable {A B : Type*} [Ring A] [Ring B] {π : B →+* A} {ε z : B}

/-- **The Hamiltonian derivations agree**: for a first order deformation and a lift `z` of a central
element, the derivation of the proofs is the only map that the official predicate accepts. -/
theorem isHamiltonianDerivation_iff (h : Canon.IsFirstOrderExtension π ε)
    (hz : ∀ a, Commute (π z) a) (D : A → A) :
    IsHamiltonianDerivation π ε z D ↔ D = h.derivation hz := by
  refine ⟨fun hD => funext fun a => ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := h.surjective a
    obtain ⟨c, hc, hDc⟩ := hD.2 b
    rw [hDc, h.derivation_map hz hc]
  · rintro rfl
    refine ⟨⟨h.surjective, fun b => ⟨h.exists_eq_mul b, ?_⟩, fun b => (h.comm b).eq,
      h.map_eq_zero_of_mul⟩, fun b => ?_⟩
    · rintro ⟨c, rfl⟩
      rw [map_mul, h.map_self, zero_mul]
    obtain ⟨c, hc⟩ := h.exists_commutator hz b
    exact ⟨c, hc, h.derivation_map hz hc⟩

end Published3.Links

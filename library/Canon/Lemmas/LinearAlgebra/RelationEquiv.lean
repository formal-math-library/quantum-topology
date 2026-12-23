/-
Linear relations that are graphs of isomorphisms of quotients.
-/
import Mathlib.LinearAlgebra.Goursat

/-!
# Linear relations and isomorphisms of quotients

A form of Goursat's lemma for a submodule `L` of `K × C`, seen as a relation between the elements
of `K` and `C`.  If every element of either module is related to one of the other, then `L` is the
relation `Φ [x] = [z]` for an isomorphism `Φ` from the quotient of `K` by the elements related to
zero to the quotient of `C` by the elements related to zero.

## Main results

* `Submodule.exists_quotient_equiv_of_relation`
-/

namespace Submodule

/-- **A linear relation, total on both sides, is the graph of an isomorphism** of the quotients by
the elements related to zero. -/
theorem exists_quotient_equiv_of_relation {R K C : Type*} [Ring R] [AddCommGroup K] [Module R K]
    [AddCommGroup C] [Module R C] {L : Submodule R (K × C)} {K₀ : Submodule R K}
    {C₀ : Submodule R C} (h₁ : ∀ x, ∃ z, (x, z) ∈ L) (h₂ : ∀ z, ∃ x, (x, z) ∈ L)
    (hK : ∀ x, (x, 0) ∈ L ↔ x ∈ K₀) (hC : ∀ z, (0, z) ∈ L ↔ z ∈ C₀) :
    ∃ Φ : (K ⧸ K₀) ≃ₗ[R] C ⧸ C₀, ∀ x z, Φ (Quotient.mk x) = Quotient.mk z ↔ (x, z) ∈ L := by
  obtain rfl : L.goursatFst = K₀ := by ext x; simp [goursatFst, ← hK]
  obtain rfl : L.goursatSnd = C₀ := by ext x; simp [goursatSnd, ← hC]
  obtain ⟨Φ, hΦ⟩ := goursat_surjective (L := L)
    (fun x => let ⟨z, hz⟩ := h₁ x; ⟨⟨(x, z), hz⟩, rfl⟩)
    (fun z => let ⟨x, hx⟩ := h₂ z; ⟨⟨(x, z), hx⟩, rfl⟩)
  refine ⟨Φ, fun x z => ?_⟩
  have hg : Φ (Quotient.mk x) = Quotient.mk z ↔ ((Quotient.mk x, Quotient.mk z) : _ × _) ∈
      (Φ : (K ⧸ L.goursatFst) →ₗ[R] C ⧸ L.goursatSnd).graph := by
    rw [LinearMap.mem_graph_iff, LinearEquiv.coe_coe, eq_comm]
  rw [hg, ← hΦ]
  constructor
  · rintro ⟨⟨⟨x', z'⟩, h⟩, h'⟩
    obtain ⟨hx, hz⟩ := Prod.mk.inj h'
    have h1 := (hK _).2 ((Quotient.eq _).1 hx.symm)
    have h2 := (hC _).2 ((Quotient.eq _).1 hz.symm)
    simpa using L.add_mem (L.add_mem h h1) h2
  · exact fun h => ⟨⟨_, h⟩, rfl⟩

end Submodule

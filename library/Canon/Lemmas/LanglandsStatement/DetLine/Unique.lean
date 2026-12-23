import Canon.LanglandsStatement.DetLine

/-!
# Uniqueness of the determinant line

The modules of a determinant line are the sections of the determinant bundle, naturally.  So two
determinant lines are isomorphic.

## Main results

* `LanglandsStatement.IsDetLine.nonempty_iso`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : Over (Spec (CommRingCat.of k))}
  {L M : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- Two determinant lines are isomorphic. -/
theorem IsDetLine.nonempty_iso (hL : IsDetLine L) (hM : IsDetLine M) :
    Nonempty (StackLine.Iso L M) := by
  obtain ⟨τ, hτ, h₁, h₂⟩ := hL
  obtain ⟨σ, hσ, h₃, h₄⟩ := hM
  let f a := (AddEquiv.ofBijective (τ a) (hτ a)).trans (AddEquiv.ofBijective (σ a) (hσ a)).symm
  have hf a x : σ a (f a x) = τ a x := (AddEquiv.ofBijective (σ a) (hσ a)).apply_symm_apply _
  refine ⟨⟨fun a => (f a).toLinearEquiv fun r x => (hσ a).1 ?_, fun {a b} φ x => (hσ b).1 ?_⟩⟩
  · exact (hf a _).trans ((h₁ a r x).trans (hf a x ▸ (h₃ a r (f a x)).symm))
  · exact (hf b _).trans ((h₂ φ x).trans (hf a x ▸ (h₄ φ (f a x)).symm))

end LanglandsStatement

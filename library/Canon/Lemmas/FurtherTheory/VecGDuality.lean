import Canon.FurtherTheory.VecG.Rigid

/-!
# The duality of the lines of `Vec_G^ω` is unique

The lines of degrees `g` and `g⁻¹` are dual to each other in exactly one way if the coevaluation is
to be the identity of the one-dimensional space.

## Main results

* `FurtherTheory.VecG.exactPairing_single_eq`
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat

namespace FurtherTheory.VecG

/-- Dualities between two objects with the same coevaluation are equal. -/
theorem exactPairing_eq_of_coevaluation {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}
    {p q : ExactPairing X Y} (h : p.coevaluation' = q.coevaluation') : p = q := by
  obtain ⟨η, ε, _, h₁⟩ := p
  obtain ⟨η', ε', h₂, _⟩ := q
  obtain rfl : η = η' := h
  congr
  refine Eq.symm ?_
  calc ε' = 𝟙 _ ⊗≫ Y ◁ ((λ_ X).hom ≫ (ρ_ X).inv) ⊗≫ ε' := by monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η) ▷ X ⊗≫ ((Y ⊗ X) ◁ ε ≫ ε' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [← h₁]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ η ≫ (α_ Y X Y).inv ≫ ε' ▷ Y) ▷ X ⊗≫ ε := by
      rw [whisker_exchange]
      monoidal
    _ = ε := by
      rw [h₂]
      monoidal

variable {k : Type u} [CommRing k] {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- **The duality of the lines `δ_g` and `δ_{g⁻¹}`** whose coevaluation is the identity is that of
`VecG.rigidCategory`. -/
theorem exactPairing_single_eq (g : G)
    (p : ExactPairing (TensorCat.VecG.single k ω g) (TensorCat.VecG.single k ω g⁻¹))
    (hp : ∀ u i, TensorCat.VecG.mat p.coevaluation' u i = 1) :
    p = ((VecG.rigidCategory ω).rightDual (TensorCat.VecG.single k ω g)).exact :=
  exactPairing_eq_of_coevaluation <| TensorCat.VecG.hom_ext fun u i => (hp u i).trans <|
    Eq.symm <| show (if i.1 = i.2 then 1 else 0 : k) = 1 from if_pos (Subsingleton.elim _ _)

end FurtherTheory.VecG

import Canon.Lemmas.HigherCat.HoMonoidalComparisons
import Canon.Lemmas.FurtherNotions.HoTensorStructure.Braided

/-!
# Uniqueness of the symmetric monoidal homotopy category

Let the Segal maps of a `Γ`-object `A` be Dwyer–Kan equivalences. The homotopy category of `A⟨1⟩`
has a symmetric monoidal structure with comparisons to the span of `A`, to `A⟨0⟩` and to the maps of
`Γ` (`HigherCat.IsSymmetricMonoidalSegal.exists_comparisons`). For a given symmetric monoidal
structure such comparisons are a tensor structure on the identity functor. They determine the
structure: the identity is a braided monoidal functor between any two structures with comparisons.

## Main results

* `HigherCat.IsSymmetricMonoidalSegal.nonempty_braided`
* `HigherCat.IsSymmetricMonoidalSegal.nonempty_braided_id`
-/

universe w v u

open CategoryTheory MonoidalCategory FurtherNotions

namespace HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The comparisons of `IsSymmetricMonoidalSegal.exists_comparisons` are a tensor structure on the
identity functor. -/
theorem IsSymmetricMonoidalSegal.nonempty_tensorStructure_id (hA : IsSymmetricMonoidalSegal A) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
    letI : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
    Nonempty (HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
  obtain ⟨τ, ε, hα, hβ, hu⟩ := hA.exists_comparisons
  let : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
  let : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
  exact ⟨τ, ε, hα, hβ, hu⟩

/-- Let the Segal maps of `A` be Dwyer–Kan equivalences. A functor `V` from the homotopy category of
`A⟨1⟩` to a symmetric monoidal category is braided monoidal as soon as it takes the folds of `A` to
tensor products. -/
theorem IsSymmetricMonoidalSegal.nonempty_braided (hA : IsSymmetricMonoidalSegal A) {C : Type v}
    [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C] {V : hoCat (A.obj (1 : ℕ)) ⥤ C}
    (S : HoTensorStructure A V) :
    letI : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
    letI : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
    Nonempty V.Braided := by
  obtain ⟨I⟩ := hA.nonempty_tensorStructure_id
  let : MonoidalCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.monoidalCategory
  let : SymmetricCategory (hoCat (A.obj (1 : ℕ))) := hA.segalDiagram_hoDiagram.symmetricCategory
  obtain ⟨B, -⟩ := HoTensorStructure.exists_braided_of_id hA.segalDiagram_hoDiagram I S
  exact ⟨B⟩

/-- **Uniqueness of the structure of Example 3.8.** Let the Segal maps of `A` be Dwyer–Kan
equivalences, and let a symmetric monoidal structure on the homotopy category of `A⟨1⟩` have
comparisons as in `IsSymmetricMonoidalSegal.exists_comparisons`. Then the identity is a braided
monoidal functor from the structure of that theorem to the given one. -/
theorem IsSymmetricMonoidalSegal.nonempty_braided_id (hA : IsSymmetricMonoidalSegal A)
    [m : MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [s : SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
    (S : HoTensorStructure A (𝟭 (hoCat (A.obj (1 : ℕ))))) :
    Nonempty (@Functor.Braided _ _ hA.segalDiagram_hoDiagram.monoidalCategory
      hA.segalDiagram_hoDiagram.symmetricCategory.toBraidedCategory _ _ m s.toBraidedCategory
      (𝟭 (hoCat (A.obj (1 : ℕ))))) :=
  hA.nonempty_braided S

end HigherCat

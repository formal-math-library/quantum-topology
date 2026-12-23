import Canon.HigherCat.Extension
import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.HigherCat.ToConstGamma
import Canon.Lemmas.HigherCat.ZeroLineComplete

/-!
# Examples of symmetric monoidal complete fold Segal spaces

The category of the line and the zero space, this category with identity 2-morphisms added, the
partially ordered commutative monoids and the constant functor on a contractible Kan complex
with two vertices are symmetric monoidal complete fold Segal spaces. They are test objects for
the spaces of fully dualizable objects.

## Main results

* `HigherCat.isSymmetricMonoidalComplete_zeroLineGamma`
* `HigherCat.isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor`
* `HigherCat.isSymmetricMonoidalComplete_const_nerve_codiscrete`
* `HigherCat.isSymmetricMonoidalComplete_orderedGamma_partialOrder`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- The category of the line and the zero space is a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_zeroLineGamma : IsSymmetricMonoidalComplete zeroLineGamma :=
  ⟨isSymmetricMonoidal_zeroLineGamma, fun m =>
    (isCompleteNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_zeroLineRow m)⟩

/-- The category of the line and the zero space with identity 2-morphisms added is a symmetric
monoidal `(∞, 2)`-category. -/
theorem isSymmetricMonoidalComplete_zeroLineGamma_comp_extensionFunctor :
    IsSymmetricMonoidalComplete (zeroLineGamma ⋙ extensionFunctor 1) :=
  ⟨⟨fun m => (isCompleteNFoldSegal_extension_ofSimplicial
      (isCompleteSegalSpace_zeroLineRow m)).1,
    fun m k => isSymmetricMonoidal_zeroLineGamma.2 m ((initFunctor 1).op.obj k)⟩,
    fun m => isCompleteNFoldSegal_extension_ofSimplicial (isCompleteSegalSpace_zeroLineRow m)⟩

/-- The diagonal of the nerve of the groupoid with exactly one arrow between any two elements of
a nonempty type into a finite power is a weak homotopy equivalence: the nerve contracts to a
vertex, and so do its powers, coordinate by coordinate. -/
theorem isWeakEquivalence_diagonal_nerve_codiscrete (T : Type u) [Nonempty T] (m : ℕ) :
    IsWeakEquivalence (Limits.Pi.lift fun _ : Fin m => 𝟙 (nerve (Codiscrete T))) := by
  let t : Codiscrete T := Codiscrete.mk (Classical.arbitrary T)
  let v : (nerve (Codiscrete T)) _⦋0⦌ := nerveEquiv.symm t
  let α : 𝟭 (Codiscrete T) ⟶ (Functor.const _).obj t := { app := fun _ => ⟨⟩ }
  let c := nerveHomotopyMap α
  have h₀ : SSet.ι₀ ≫ c = 𝟙 _ := nerveHomotopyMap_ι₀ α
  have h₁ : SSet.ι₁ ≫ c = SSet.const v := (nerveHomotopyMap_ι₁ α).trans
    (NatTrans.ext (funext fun l => ConcreteCategory.hom_ext _ _ fun x =>
      CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)))
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.const v) ?_ ?_
  · rw [SSet.comp_const]
    exact (HomotopyClass.mk_eq_of_homotopy
      { h := c
        h₀ := h₀
        h₁ := h₁
        rel := by
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm
  · exact (HomotopyClass.mk_eq_of_homotopy
      { h := Limits.Pi.lift fun β => (Limits.Pi.π (fun _ : Fin m => nerve (Codiscrete T)) β ▷ Δ[1]) ≫ c
        h₀ := by
          refine Limits.Pi.hom_ext _ _ fun β => ?_
          rw [Category.assoc, Limits.Pi.lift_π, SSet.ι₀_comp_assoc, h₀, Category.comp_id]
          exact (Category.id_comp _).symm
        h₁ := by
          refine Limits.Pi.hom_ext _ _ fun β => ?_
          rw [Category.assoc, Limits.Pi.lift_π, SSet.ι₁_comp_assoc, h₁, SSet.comp_const]
          change _ = (SSet.const _ ≫ Limits.Pi.lift _) ≫ _
          rw [Category.assoc, Limits.Pi.lift_π, Category.comp_id]
        rel := by
          refine Limits.Pi.hom_ext _ _ fun β => ?_
          ext _ ⟨⟨_, hx⟩, _⟩
          simp at hx }).symm

/-- The constant functor on the nerve of the groupoid with two isomorphic objects is a symmetric
monoidal `(∞, n)`-category, equivalent to the trivial one. -/
theorem isSymmetricMonoidalComplete_const_nerve_codiscrete (n : ℕ) :
    IsSymmetricMonoidalComplete ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{u} Bool))))) :=
  have := kanComplex_nerve_codiscrete (ULift.{u} Bool)
  ⟨⟨fun _ => isNFoldSegal_const n _, fun m _ => isWeakEquivalence_diagonal_nerve_codiscrete _ m⟩,
    fun _ => isCompleteNFoldSegal_const_of_kanComplex n _⟩

/-- A partially ordered commutative monoid is a symmetric monoidal complete Segal space: by
antisymmetry isomorphic objects are equal. -/
theorem isSymmetricMonoidalComplete_orderedGamma_partialOrder (M : Type u) [CommMonoid M]
    [PartialOrder M] [MulLeftMono M] : IsSymmetricMonoidalComplete (orderedGamma M) :=
  ⟨isSymmetricMonoidal_orderedGamma M,
    isCompleteNFoldSegal_orderedGamma_obj M fun _ _ h h' => le_antisymm h h'⟩

end HigherCat

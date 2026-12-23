/-
The map to the Witt space over super vector spaces sends a category to its super Witt class.
-/
import Canon.Lemmas.SharedLemmasB.SuperWittGroup
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.CondensedContext

/-!
# The map to the Witt space on components

The components of the Witt space are the elements of the super Witt group of
Davydov–Nikshych–Ostrik, and the map `[-]` sends a braided fusion category, the endomorphisms of
the unit of a context on one object, to its class there.

* `HigherFusion.exists_equiv_map_wittClass_eq_iff`: `[-]` on components.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial TensorCat

namespace HigherFusion

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- **The map `[-]` to the Witt space sends a category to its class**: the components of the Witt
space are the elements of the super Witt group, and the component of `[x]` is the class of `D`
exactly when the braided fusion category of `x` is Witt equivalent to `D` over super vector
spaces. -/
theorem exists_equiv_map_wittClass_eq_iff :
    ∃ F : SSet.π₀ (witt k).X ≃ SuperWittGroup.{u, u} k,
      ∀ (x : (wittVertices k).X _⦋0⦌) (D : SuperBraidedFusionCat.{u, u} k),
        F (SSet.mapπ₀ (wittClass k).hom (SSet.π₀.mk x)) = PresentedGroup.of D ↔
          IsSuperWittEquivalent k (WittContext.endUnit (x.obj 0)).embedding D.emb := by
  refine ⟨(Equiv.ofBijective _ superClassOfComponent_bijective).trans
    (SharedLemmasB.superWittGroupEquiv k).symm.toEquiv, fun x D => ?_⟩
  let A := WittContext.endUnit (x.obj 0)
  refine Iff.trans ?_ (isSuperWittEquivalent_iff_superClass_eq A.essImage_embedding
    (SuperBraidedFusionCat.essImage_emb_eq_mugerCenter D)
    (exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec
    (IsBraidedEquivalent.refl k D.Obj)).symm
  rw [← SharedLemmasB.superWittGroupEquiv_symm_superClass]
  refine (SharedLemmasB.superWittGroupEquiv k).symm.injective.eq_iff.trans (Eq.congr_left ?_)
  refine (congrArg superClassOfComponent (SSet.mapπ₀_mk _ _)).trans ?_
  exact congrArg (fun f => (WittContext.endUnit ((WittContext.reindex f).obj (x.obj 0))).superClass)
    (Subsingleton.elim _ (id : Fin 1 → Fin 1))

end HigherFusion

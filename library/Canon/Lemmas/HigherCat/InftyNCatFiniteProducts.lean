import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.PiWeakEquivalence
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Localization.FiniteProducts
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

/-!
# Finite products of (∞,n)-categories

The complete n-fold Segal spaces are closed under finite products of n-uple simplicial spaces,
and the levelwise weak homotopy equivalences between them are stable under finite products, so
the localisation at these maps preserves finite products.  A map that becomes invertible in the
homotopy category is a levelwise weak homotopy equivalence.

## Main results

* `HigherCat.InftyNCat.isClosedUnderFiniteProducts`: closure under finite products.
* `HigherCat.InftyNCat.isStableUnderFiniteProducts`: products of levelwise weak equivalences.
* `HigherCat.InftyNCat.mem_levelwiseWeakEquivalences_of_isIso_Q_map`: saturation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace HigherCat

namespace InftyNCat

variable {n : ℕ}

instance isClosedUnderLimitsOfShape_pempty :
    ObjectProperty.IsClosedUnderLimitsOfShape (IsCompleteNFoldSegal.{u} (n := n))
      (Discrete.{0} PEmpty) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    have hX : IsTerminal X := IsTerminal.ofUniqueHom
      (fun A => p.isLimit.lift ⟨A, Discrete.natTrans fun j => j.as.elim⟩)
      fun _ _ => p.isLimit.hom_ext fun j => j.as.elim
    exact (isCompleteNFoldSegal_const_point n).of_iso
      (hX.uniqueUpToIso (IsTerminal.ofUniqueHom (fun A =>
        { app := fun _ => SSet.stdSimplex.isTerminalObj₀.from _
          naturality := fun _ _ _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ })
        fun _ _ => hom_ext_const_point _ _)).symm

instance isClosedUnderBinaryProducts :
    ObjectProperty.IsClosedUnderBinaryProducts (IsCompleteNFoldSegal.{u} (n := n)) where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    exact ((p.prop_diag_obj ⟨.left⟩).tensor (p.prop_diag_obj ⟨.right⟩)).of_iso
      ((IsLimit.postcomposeHomEquiv (diagramIsoPair p.diag) _).symm
        p.isLimit |>.conePointUniqueUpToIso (tensorProductIsBinaryProduct _ _)).symm

/-- The complete n-fold Segal spaces are closed under finite products. -/
instance isClosedUnderFiniteProducts :
    ObjectProperty.IsClosedUnderFiniteProducts (IsCompleteNFoldSegal.{u} (n := n)) :=
  ObjectProperty.IsClosedUnderFiniteProducts.mk'

/-- The inclusion of the complete n-fold Segal spaces preserves finite products. -/
instance preservesFiniteProducts_ι :
    PreservesFiniteProducts (ObjectProperty.ι (IsCompleteNFoldSegal.{u} (n := n))) :=
  ⟨fun _ => inferInstance⟩

/-- The identities are levelwise weak homotopy equivalences. -/
instance containsIdentities :
    (levelwiseWeakEquivalences.{u} n).ContainsIdentities :=
  ⟨fun _ _ => isWeakEquivalence_id _⟩

/-- Levelwise weak homotopy equivalences respect isomorphisms. -/
instance respectsIso : (levelwiseWeakEquivalences.{u} n).RespectsIso :=
  MorphismProperty.RespectsIso.mk _
    (fun e _ hf k =>
      (isWeakEquivalence_of_isIso (((ObjectProperty.ι _).mapIso e).app (op k)).hom).comp (hf k))
    fun e _ hf k =>
      (hf k).comp (isWeakEquivalence_of_isIso (((ObjectProperty.ι _).mapIso e).app (op k)).hom)

variable (n) in
/-- The level at `k`, as a functor of the (∞,n)-category. -/
abbrev level (k : (Fin n → SimplexCategory)ᵒᵖ) : InftyNCat.{u} n ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ (evaluation _ _).obj k

/-- A finite product of levelwise weak homotopy equivalences is one. -/
instance isStableUnderFiniteProducts :
    (levelwiseWeakEquivalences.{u} n).IsStableUnderFiniteProducts where
  isStableUnderProductsOfShape J _ := by
    refine MorphismProperty.IsStableUnderProductsOfShape.mk _ _ fun X₁ X₂ _ _ f hf k => ?_
    have e : (level n (op k)).map (Limits.Pi.map f) ≫ piComparison (level n (op k)) X₂ =
        piComparison (level n (op k)) X₁ ≫ Limits.Pi.map fun j => (level n (op k)).map (f j) := by
      ext j : 1
      rw [Category.assoc, Category.assoc, piComparison_comp_π, Limits.Pi.map_π,
        ← Category.assoc, piComparison_comp_π, ← Functor.map_comp, ← Functor.map_comp,
        Limits.Pi.map_π]
    have : ∀ j, SSet.KanComplex ((level n (op k)).obj (X₁ j)) := fun j => (X₁ j).property.2.1 k
    have : ∀ j, SSet.KanComplex ((level n (op k)).obj (X₂ j)) := fun j => (X₂ j).property.2.1 k
    have h : IsWeakEquivalence
        ((level n (op k)).map (Limits.Pi.map f) ≫ piComparison (level n (op k)) X₂) := by
      rw [e]
      exact (isWeakEquivalence_of_isIso _).comp (isWeakEquivalence_pi_map fun j => hf j k)
    exact IsWeakEquivalence.of_comp_right (isWeakEquivalence_of_isIso _) h

/-- Homotopy classes of maps from the level at `k` into `W`, contravariantly. -/
noncomputable def homotopyClasses (k : (Fin n → SimplexCategory)ᵒᵖ) (W : SSet.{u}) :
    InftyNCat.{u} n ⥤ (Type u)ᵒᵖ where
  obj E := op (HomotopyClass ((level n k).obj E) W)
  map f := (TypeCat.ofHom (HomotopyClass.precomp ((level n k).map f) W)).op
  map_id E := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun g => ?_)
    induction g using Quot.ind
    exact congrArg HomotopyClass.mk (Category.id_comp _)
  map_comp f g := by
    refine Quiver.Hom.unop_inj (ConcreteCategory.hom_ext _ _ fun h => ?_)
    induction h using Quot.ind
    exact congrArg HomotopyClass.mk (Category.assoc _ _ _)

/-- A map that becomes invertible in the homotopy category is a levelwise weak homotopy
equivalence. -/
theorem mem_levelwiseWeakEquivalences_of_isIso_Q_map {E E' : InftyNCat.{u} n} (f : E ⟶ E')
    [IsIso ((levelwiseWeakEquivalences.{u} n).Q.map f)] :
    levelwiseWeakEquivalences n f := by
  intro k W _
  have hinv : (levelwiseWeakEquivalences.{u} n).IsInvertedBy (homotopyClasses (op k) W) := by
    intro X Y g hg
    have : IsIso (TypeCat.ofHom (HomotopyClass.precomp ((level n (op k)).map g) W)) :=
      (isIso_iff_bijective _).2 (hg k W)
    exact isIso_op _
  have h : IsIso ((homotopyClasses (op k) W).map f) :=
    ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
      (Arrow.isoMk
        ((Localization.fac _ hinv (levelwiseWeakEquivalences.{u} n).Q).app E)
        ((Localization.fac _ hinv (levelwiseWeakEquivalences.{u} n).Q).app E')
        ((Localization.fac _ hinv (levelwiseWeakEquivalences.{u} n).Q).hom.naturality f).symm)).1
      (MorphismProperty.isomorphisms.infer_property _)
  exact (isIso_iff_bijective _).1 (isIso_unop _ : IsIso ((homotopyClasses (op k) W).map f).unop)

end InftyNCat

end HigherCat

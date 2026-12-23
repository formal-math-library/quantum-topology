import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormulaTransfer
import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.ProjectionMap

/-!
# The projection formula in homotopy categories

If a symmetric monoidal functor satisfies the projection formula, then for every right adjoint of
the functor of homotopy categories both projection maps are invertible.

## Main results

* `InfinityCat.Operators.isIso_projectionMapRight`: with the source object on the right;
* `InfinityCat.Operators.isIso_projectionMap`: with the source object on the left.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {G : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction (underlyingFunctor hf) G)

/-- Every colour is the colour of an object of the underlying infinity-category. -/
theorem exists_iso_colourAt (A : Colours (isOperatorCategory_homotopyIndex C)) :
    ∃ a : (underlyingQCat C).obj _⦋0⦌, Nonempty (colourAt C a ≅ A) := by
  obtain ⟨a, ha⟩ :=
    Truncated.HomotopyCategory.mk_surjective ((underlyingToColours C).objPreimage A)
  exact ⟨a, ⟨eqToIso (congrArg (underlyingToColours C).obj ha) ≪≫
    (underlyingToColours C).objObjPreimageIso A⟩⟩

/-- **The projection formula in homotopy categories.** -/
theorem isIso_projectionMapRight (hpf : SatisfiesProjectionFormula hf adj)
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf) ⊣ Γ)
    (A : Colours (isOperatorCategory_homotopyIndex D))
    (B : Colours (isOperatorCategory_homotopyIndex C)) :
    IsIso (adjC.projectionMapRight A B) := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_colourAt A
  obtain ⟨N, ⟨j⟩⟩ := exists_iso_colourAt B
  obtain ⟨⟨P, Q, d, hd⟩, hinv⟩ := hpf M N
  obtain ⟨θ, θ', hθ⟩ := exists_class_of_isProjectionMap hf adj hd
  have := (isInvertibleEdge_iff_isIso_class d).1 (hinv P Q d hd)
  have : IsIso ((underlyingToColours C).map (Truncated.HomotopyCategory.homMk d.toTruncated)) :=
    inferInstance
  have := θ.isIso_hom
  have : IsIso (θ.hom ≫ (underlyingToColours C).map
      (Truncated.HomotopyCategory.homMk d.toTruncated)) := IsIso.comp_isIso
  have h : IsIso (adjC.projectionMapRight (colourAt D M) (colourAt C N)) := by
    refine adjC.isIso_projectionMapRight_of_universal_counit (colourCounit hf adj M)
      (colourCounit hf adj Q ≫ θ'.inv) (bijective_colourCounit hf adj M) (fun V => ?_) _ hθ
    have h := θ'.symm.homToEquiv.bijective.comp (bijective_colourCounit hf adj Q V)
    convert h using 1
    exact funext fun z => (Category.assoc _ _ _).symm
  exact adjC.isIso_projectionMapRight_congr i j

/-- The projection formula in homotopy categories, the factors in the other order. -/
theorem isIso_projectionMap (hpf : SatisfiesProjectionFormula hf adj)
    {Γ : Colours (isOperatorCategory_homotopyIndex D) ⥤ Colours (isOperatorCategory_homotopyIndex C)}
    (adjC : colourFunctor (isOperatorCategory_homotopyIndex C) (isOperatorCategory_homotopyIndex D)
      (ofSymMon hf) ⊣ Γ)
    (B : Colours (isOperatorCategory_homotopyIndex C))
    (A : Colours (isOperatorCategory_homotopyIndex D)) :
    IsIso (adjC.projectionMap B A) := by
  have := isIso_projectionMapRight hf adj hpf adjC A B
  exact adjC.isIso_projectionMap_of_right B A

end Operators

end InfinityCat

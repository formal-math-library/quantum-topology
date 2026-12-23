import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.Proofs.PerfectFromProjections

/-!
# Right adjoints of monoidal functors and coproducts

If the right adjoint of the underlying functor of a symmetric monoidal functor of
infinity-categories preserves small colimits, every right adjoint of the functor of colours
preserves coproducts.

## Main results

* `LanglandsSpectral.preservesCoproducts_colourRightAdjoint`: the statement.
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

variable {C D : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}] {h : C.total ⟶ D.total}
  (hh : IsSymmetricMonoidalFunctor C D h)

/-- **A right adjoint of the functor of colours preserves coproducts.** -/
theorem preservesCoproducts_colourRightAdjoint
    (hco : SSet.IsCocomplete.{w} (underlyingSSet D)) {G : underlyingQCat D ⟶ underlyingQCat C}
    (adj : InfinityCat.Adjunction (underlyingFunctor hh) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom) {R} (adjC : colourMap hh ⊣ R) (J : Type w) :
    Limits.PreservesColimitsOfShape (Discrete J) R := by
  let LC : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C) :=
    underlyingToColours C
  let LD : hoFunctor.obj (underlyingSSet D) ⥤ Colours (isOperatorCategory_homotopyIndex D) :=
    underlyingToColours D
  have : LC.IsEquivalence := isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := isEquivalence_underlyingToColours D
  obtain ⟨r, ⟨a⟩, ⟨e⟩⟩ := exists_adjunction_homotopyColours hh adj
  have hq : Quasicategory (underlyingSSet D) := (underlyingQCat D).property
  have hq' : Quasicategory (underlyingSSet C) := (underlyingQCat C).property
  let G₀ : hoFunctor.obj (underlyingSSet D) ⥤ hoFunctor.obj (underlyingSSet C) :=
    (hoFunctor.map G.hom).toFunctor
  have : Limits.PreservesColimitsOfShape (Discrete J) G₀ :=
    DiscreteDiagram.preservesCoproducts G.hom hco
    (fun S _ => (preservesSmallColimits_iff _).1 hG _ fun _ => ‹Small.{w} S›) J
  have : Limits.PreservesColimitsOfShape (Discrete J)
      (G₀ ⋙ LC) :=
    have := LC.asEquivalence.toAdjunction.leftAdjoint_preservesColimits.{w, w}
    have : Limits.PreservesColimitsOfShape (Discrete J) LC :=
      this.preservesColimitsOfShape
    Limits.comp_preservesColimitsOfShape _ _
  have : Limits.PreservesColimitsOfShape (Discrete J)
      (LD.inv ⋙ G₀ ⋙ LC) :=
    have := LD.asEquivalence.symm.toAdjunction.leftAdjoint_preservesColimits.{w, w}
    have : Limits.PreservesColimitsOfShape (Discrete J) LD.inv :=
      this.preservesColimitsOfShape
    Limits.comp_preservesColimitsOfShape _ _
  let i : LD.inv ⋙ G₀ ⋙ LC ≅ R :=
    Functor.isoWhiskerLeft LD.inv e.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight LD.asEquivalence.counitIso _ ≪≫ Functor.leftUnitor _ ≪≫
        a.rightAdjointUniq adjC
  exact Limits.preservesColimitsOfShape_of_natIso i

end LanglandsSpectral

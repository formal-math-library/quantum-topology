import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap

/-!
# The left projection formula in homotopy categories

A symmetric monoidal functor satisfying the left projection formula has, in the monoidal homotopy
categories, universal arrows tensored with its values universal.

## Main results

* `LanglandsSpectral.isUniversalArrowTo_whiskerRight_of_leftProjectionFormula`: the statement.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace LanglandsSpectral

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : InfinityCat.Adjunction L (underlyingFunctor hf))

/-- The classes of the units tensored with values of the functor are universal. -/
theorem isUniversalArrowTo_colourUnit_whiskerRight (h : SatisfiesLeftProjectionFormula hf adj)
    (M : (underlyingQCat D).obj _⦋0⦌) (N : (underlyingQCat C).obj _⦋0⦌) :
    (colourMap hf).IsUniversalArrowTo (colourUnit hf adj M ▷ (colourMap hf).obj (colourAt C N) ≫
      μ (colourMap hf) (colourAt C (L.hom.app _ M)) (colourAt C N)) := by
  obtain ⟨⟨P, Q, d, hd⟩, hinv⟩ := h M N
  obtain ⟨θ, θ', hθ⟩ := exists_class_of_isLeftProjectionMap hf adj hd
  have : IsIso ((underlyingToColours C).map
      (Truncated.HomotopyCategory.homMk d.toTruncated)) :=
    haveI := (isInvertibleEdge_iff_isIso_class d).1 (hinv P Q d hd)
    inferInstance
  have hu : (colourMap hf).IsUniversalArrowTo (θ.hom ≫ colourUnit hf adj P) :=
    (Functor.IsUniversalArrowTo.precomp_iff θ.hom _).2 (isUniversalArrowTo_colourUnit hf adj P)
  have hu' := (Functor.IsUniversalArrowTo.postcomp_iff
    ((underlyingToColours C).map (Truncated.HomotopyCategory.homMk d.toTruncated)) _).2 hu
  refine (Functor.IsUniversalArrowTo.postcomp_iff θ'.hom _).1 ?_
  exact (congrArg (colourMap hf).IsUniversalArrowTo ((Category.assoc _ _ _).trans hθ)).mp hu'

/-- **Universal arrows tensored with values of the functor are universal.** -/
theorem isUniversalArrowTo_whiskerRight_of_leftProjectionFormula
    (h : SatisfiesLeftProjectionFormula hf adj)
    {A : Colours (isOperatorCategory_homotopyIndex D)}
    {R : Colours (isOperatorCategory_homotopyIndex C)} {v : A ⟶ (colourMap hf).obj R}
    (hv : (colourMap hf).IsUniversalArrowTo v)
    (B : Colours (isOperatorCategory_homotopyIndex C)) :
    (colourMap hf).IsUniversalArrowTo (v ▷ (colourMap hf).obj B ≫ μ (colourMap hf) R B) := by
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_colourAt A
  obtain ⟨N, ⟨j⟩⟩ := exists_iso_colourAt B
  have hu : (colourMap hf).IsUniversalArrowTo (i.inv ≫ colourUnit hf adj M) :=
    (Functor.IsUniversalArrowTo.precomp_iff i.inv _).2 (isUniversalArrowTo_colourUnit hf adj M)
  obtain ⟨r, hr⟩ := (hu R).2 v
  dsimp only at hr
  have : IsIso r := Functor.IsUniversalArrowTo.isIso_of_comp hu (hr.symm ▸ hv)
  have key : v ▷ (colourMap hf).obj B ≫ μ (colourMap hf) R B =
      ((i.inv ⊗ₘ (colourMap hf).map j.inv) ≫ (colourUnit hf adj M ▷ (colourMap hf).obj
        (colourAt C N)
        ≫ μ (colourMap hf) (colourAt C (L.hom.app _ M)) (colourAt C N))) ≫
          (colourMap hf).map (r ⊗ₘ j.hom) := by
    rw [← hr, ← tensorHom_id, ← tensorHom_id]
    simp only [Category.assoc]
    rw [← μ_natural, MonoidalCategory.tensorHom_comp_tensorHom_assoc,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc]
    simp [← Functor.map_comp]
  rw [key, Functor.IsUniversalArrowTo.postcomp_iff, Functor.IsUniversalArrowTo.precomp_iff]
  exact isUniversalArrowTo_colourUnit_whiskerRight hf adj h M N

end LanglandsSpectral

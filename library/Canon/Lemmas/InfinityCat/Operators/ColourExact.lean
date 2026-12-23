import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.TensorExact

/-!
# Exactness of the monoidal functor of homotopy categories

Let a symmetric monoidal functor of stable tensor categories preserve small colimits on underlying
infinity-categories, and let the monoidal homotopy categories be triangulated so that the
comparisons with the homotopy categories are exact.  Then the monoidal functor of homotopy
categories is exact and preserves coproducts.

See more: Lurie, *Higher algebra*, Proposition 1.1.4.1.

## Main results

* `InfinityCat.Operators.exists_isTriangulated_colourMap`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  InfinityFoundations

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} [UnivLE.{w, u}]
  [HasShift (hoFunctor.obj (underlyingSSet C)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet C))]
  [Preadditive (hoFunctor.obj (underlyingSSet C))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet C)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet C))]
  [HasShift (hoFunctor.obj (underlyingSSet D)) ℤ]
  [HasZeroObject (hoFunctor.obj (underlyingSSet D))]
  [Preadditive (hoFunctor.obj (underlyingSSet D))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (underlyingSSet D)) n).Additive]
  [Pretriangulated (hoFunctor.obj (underlyingSSet D))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex C))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex C)) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex C))]
  [∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex C)) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex C))]
  [Preadditive (Colours (isOperatorCategory_homotopyIndex D))]
  [HasShift (Colours (isOperatorCategory_homotopyIndex D)) ℤ]
  [HasZeroObject (Colours (isOperatorCategory_homotopyIndex D))]
  [∀ n : ℤ, (shiftFunctor (Colours (isOperatorCategory_homotopyIndex D)) n).Additive]
  [Pretriangulated (Colours (isOperatorCategory_homotopyIndex D))]
  (LC : hoFunctor.obj (underlyingSSet C) ⥤ Colours (isOperatorCategory_homotopyIndex C))
  [LC.CommShift ℤ] [LC.IsTriangulated] (hLC : LC = underlyingToColours C)
  (LD : hoFunctor.obj (underlyingSSet D) ⥤ Colours (isOperatorCategory_homotopyIndex D))
  [LD.CommShift ℤ] [LD.IsTriangulated] (hLD : LD = underlyingToColours D)
  {f : C.total ⟶ D.total} (hf : IsSymmetricMonoidalFunctor C D f)
  [Quasicategory (underlyingSSet C)] [Quasicategory (underlyingSSet D)]
  (φ : SuspensionIso (underlyingSSet C)
    (shiftFunctor (hoFunctor.obj (underlyingSSet C)) (1 : ℤ)))
  (hdC : ∀ T : Triangle (hoFunctor.obj (underlyingSSet C)),
    T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
  (ψ : SuspensionIso (underlyingSSet D)
    (shiftFunctor (hoFunctor.obj (underlyingSSet D)) (1 : ℤ)))
  (hdD : ∀ T : Triangle (hoFunctor.obj (underlyingSSet D)),
    T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)

include hLC hLD hdC hdD in
/-- **The monoidal functor of homotopy categories of a colimit preserving functor is exact and
preserves coproducts.** -/
theorem exists_isTriangulated_colourMap (hzC : ∃ z, IsZeroVertex (underlyingSSet C) z)
    (hzD : ∃ z, IsZeroVertex (underlyingSSet D) z)
    (hco : SSet.IsCocomplete.{w} (underlyingSSet C))
    (hR : SSet.PreservesSmallColimits.{w} (underlyingFunctor hf).hom) :
    ∃ _ : (colourMap hf).CommShift ℤ, (colourMap hf).IsTriangulated ∧
      ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) (colourMap hf) := by
  have : LC.IsEquivalence := hLC ▸ isEquivalence_underlyingToColours C
  have : LD.IsEquivalence := hLD ▸ isEquivalence_underlyingToColours D
  let G : hoFunctor.obj (underlyingSSet C) ⥤ hoFunctor.obj (underlyingSSet D) :=
    (hoFunctor.map (underlyingFunctor hf).hom).toFunctor
  obtain ⟨e₀⟩ : Nonempty (LC ⋙ colourMap hf ≅ G ⋙ LD) := by
    subst hLC hLD
    exact ⟨underlyingToColoursIso hf⟩
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits hR hzD φ ψ hzC
    (hasColimitsOfShape_of_isCocomplete hco fun _ => inferInstance) hdC hdD
  have hGJ : ∀ J : Type w, Limits.PreservesColimitsOfShape (Discrete J) G := fun J =>
    DiscreteDiagram.preservesCoproducts (underlyingFunctor hf).hom hco
      (fun S _ => (preservesSmallColimits_iff _).1 hR _ fun _ => ‹Small.{w} S›) J
  let E := LC.asEquivalence
  let : E.functor.CommShift ℤ := ‹LC.CommShift ℤ›
  let : E.inverse.CommShift ℤ := E.commShiftInverse ℤ
  have := E.commShift_of_functor ℤ
  have : E.functor.IsTriangulated := ‹LC.IsTriangulated›
  have := E.toAdjunction.isTriangulated_rightAdjoint
  let e : E.inverse ⋙ G ⋙ LD ≅ colourMap hf :=
    Functor.isoWhiskerLeft E.inverse e₀.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso _ ≪≫
        Functor.leftUnitor _
  let : (colourMap hf).CommShift ℤ := Functor.CommShift.ofIso e ℤ
  have := Functor.CommShift.ofIso_compatibility e ℤ
  exact ⟨inferInstance, Functor.isTriangulated_of_iso e,
    fun J => Limits.preservesColimitsOfShape_of_natIso e⟩

end Operators

end InfinityCat

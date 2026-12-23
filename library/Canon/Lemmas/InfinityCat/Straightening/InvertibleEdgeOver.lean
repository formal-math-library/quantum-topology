import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# Equivalent coCartesian fibrations are equivalent over the base

An invertible edge of the ∞-category of coCartesian fibrations over `S` is an equivalence over
`S`: the invertible edges of maps over `S` that witness it are vertical homotopies.

## Main results

* `InfinityCat.Straightening.exists_isEquivalenceOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open Opposite InfinityFoundations

namespace InfinityCat.Straightening

variable {S : SSet.{u}} {X Y : Over S}

/-- An invertible edge of maps over the base joins maps that are naturally equivalent over it. -/
theorem areNaturallyEquivalentOver_of_invertible (hY : IsCoCartesianFibration Y.hom)
    {φ ψ : X ⟶ Y} (e : (sHom X Y) _⦋1⦌) (he : IsInvertibleEdge (Edge.mk' e))
    (h₁ : (sHom X Y).δ 1 e = homEquiv' X Y φ) (h₀ : (sHom X Y).δ 0 e = homEquiv' X Y ψ) :
    AreNaturallyEquivalentOver Y.hom φ.left ψ.left := by
  let h := (overSHomIsoMapOver X Y).hom.app (op ⦋1⦌) e
  have hh : IsInvertibleEdge (Edge.mk' h) :=
    isInvertibleEdge_of_edge_eq rfl (he.map (overSHomIsoMapOver X Y).hom)
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hY).2
    ⟨h.1, ⟨by rw [Over.w φ, h.2],
      isCoCartesianEdge_component_of_invertible hY h hh⟩, ?_, ?_⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₁) x
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact ConcreteCategory.congr_hom
      (congrArg (fun w : (sHom X Y) _⦋0⦌ => w.1.app d (d.unop.const ⦋0⦌ 0).op) h₀) x

/-- **Equivalent objects of the ∞-category of coCartesian fibrations are equivalent over the
base.** -/
theorem exists_isEquivalenceOver {v w : (coCartesianFibrationCategory S) _⦋0⦌} (i : Edge v w)
    (hi : (coCartesianFibrationCategory S).IsInvertibleEdge i.edge) :
    ∃ φ : coCartesianFibrationCategory.toOver v ⟶ coCartesianFibrationCategory.toOver w,
      IsEquivalenceOver (coCartesianFibrationCategory.toOver v).hom
        (coCartesianFibrationCategory.toOver w).hom φ.left := by
  obtain ⟨φ, ψ, -, ⟨e, he, he₁, he₀⟩, ⟨e', he', he₁', he₀'⟩⟩ := exists_homotopy_inverse i hi
  have hv : IsCoCartesianFibration (coCartesianFibrationCategory.toOver v).hom :=
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj v ⟨⟨0⟩⟩).2
  have hw : IsCoCartesianFibration (coCartesianFibrationCategory.toOver w).hom :=
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj w ⟨⟨0⟩⟩).2
  exact ⟨φ, Over.w φ, ψ.left, Over.w ψ,
    areNaturallyEquivalentOver_of_invertible hv e he he₁ he₀,
    CatTransfer.areNaturallyEquivalentOver_symm hw
      (areNaturallyEquivalentOver_of_invertible hw e' he' he₁' he₀')⟩

end InfinityCat.Straightening

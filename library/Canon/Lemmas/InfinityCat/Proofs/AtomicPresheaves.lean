import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Lemmas.InfinityCat.ColimitPoints
import Canon.Lemmas.InfinityCat.FunctorEvaluation
import Canon.Lemmas.FurtherNotions.AffineLine.StrictPoints

/-!
# Maps from representable presheaves to colimits

Maps from a representable presheaf to a presheaf are the points of one of its values, so a map to a
colimit factors through a leg.

See more: Lurie, *Higher topos theory*, Proposition 5.1.6.8.

## Main result

* `InfinityFoundations.IsYonedaEmbedding.exists_leg_factor`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityFoundations

open InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C] [∀ n, Small.{w} (C.obj n)]
  {j : C ⟶ presheaves.{w} C}

/-- **Representable presheaves are atomic**: a map from one to a small colimit factors, in the
homotopy category, through a leg. -/
theorem IsYonedaEmbedding.exists_leg_factor [Quasicategory (presheaves.{w} C)]
    (hj : IsYonedaEmbedding j) (c : C _⦋0⦌)
    {K : SSet.{w + 1}} (hK : ∀ n, Small.{w} (K.obj n)) {h : K ⊗ Δ[1] ⟶ presheaves.{w} C}
    {X : (presheaves.{w} C) _⦋0⦌} (hh : IsColimitCocone h X)
    (f : hoObj (j.app _ c) ⟶ hoObj X) :
    ∃ (v : K _⦋0⦌) (g : hoObj (j.app _ c) ⟶ hoObj ((ι₀ ≫ h).app _ v)),
      g ≫ HomotopyCategory.homMk (cylinderLeg h hh.1 v).toTruncated = f := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨v, hm, hi, η, hη, hu⟩ := exists_corepresented hj hasColimitsAlong_vertex
    (fun k z θ ↦ isColimitCylinder_of_isWeakEquivalence_points k z θ) (opObjEquiv.symm c)
  let G := evalAt kanComplexNerve.{w} (opObjEquiv.symm c)
  have hG : IsColimitCocone (h ≫ G) (G.app _ X) := hh.evalAt (fun d ↦ by
    obtain ⟨k, e, hk, he⟩ := hasColimitsOfShape_kanComplexNerve hK (ι₀ ≫ h ≫ evalAt _ d)
    exact ⟨k, e, hk, he⟩) _
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk η.toTruncated ≫
    (mapHomotopyCategory ((truncation 2).map G)).map f)
  obtain ⟨k, g, ⟨t⟩⟩ := hG.exists_stage_point e
  obtain ⟨g', ⟨t'⟩⟩ := hu.exists_compStruct g
  refine ⟨k, HomotopyCategory.homMk g'.toTruncated, (hu.bijective_homMk X).1 ?_⟩
  refine Eq.trans ?_ he
  refine Eq.trans ?_ (HomotopyCategory.homMk_comp_homMk t.toTruncated)
  refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact congrArg₂ (· ≫ ·) (HomotopyCategory.homMk_comp_homMk t'.toTruncated) rfl

end InfinityFoundations

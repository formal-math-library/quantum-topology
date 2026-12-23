import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# The transport of a straightened functor

Let `v` be a coCartesian fibration over `S`, `F` a functor to the ∞-category of ∞-categories and
`β s` equivalences from the values of `F` to the fibres of `v` such that over every edge `a` a
coCartesian transformation starts at `β s` and ends at the value of `F` at `a` followed by `β t`.
For every object equivalent to `v` the values of `F` at edges are then the coCartesian transports,
up to natural equivalence.

## Main results

* `InfinityCat.Straightening.exists_transport_equivalences`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open Opposite InfinityFoundations

namespace InfinityCat.Straightening

variable {S : SSet.{u}}

/-- Transports along edges pass through an equivalence of coCartesian fibrations. -/
theorem exists_transport_equivalences
    (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u})
    {v X : (coCartesianFibrationCategory S) _⦋0⦌}
    (β : ∀ s : S _⦋0⦌, (CatInfty.obj (F.app _ (ULift.up s))).obj ⟶
      coCartesianFibrationCategory.fibreAt v s)
    (hβ : ∀ s, IsEquivalence (β s))
    (hF : ∀ (s t : S _⦋0⦌) (a : Edge s t),
      ∃ h : (CatInfty.obj (F.app _ (ULift.up s))).obj ⊗ Δ[1] ⟶
          (coCartesianFibrationCategory.toOver v).left,
        IsCoCartesianTransformation (coCartesianFibrationCategory.toOver v).hom a.edge h ∧
          ι₀ ≫ h = β s ≫ (fibre (coCartesianFibrationCategory.toOver v).hom s).ι ∧
          ι₁ ≫ h = ((CatInfty.functor
              ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up a.edge)
                (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map F)).hom ≫
              β t) ≫ (fibre (coCartesianFibrationCategory.toOver v).hom t).ι)
    (i : Edge v X) (hi : (coCartesianFibrationCategory S).IsInvertibleEdge i.edge) :
    ∃ α : ∀ s : S _⦋0⦌, (CatInfty.obj (F.app _ (ULift.up s))).obj ⟶
        coCartesianFibrationCategory.fibreAt X s,
      (∀ s, IsEquivalence (α s)) ∧
      ∀ (s t : S _⦋0⦌) (a : Edge s t),
        (∃ P : coCartesianFibrationCategory.fibreAt X s ⟶
            coCartesianFibrationCategory.fibreAt X t,
          IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P) ∧
        ∀ P : coCartesianFibrationCategory.fibreAt X s ⟶
            coCartesianFibrationCategory.fibreAt X t,
          IsAssociatedFunctor (coCartesianFibrationCategory.toOver X).hom a P →
          SSet.NatEquiv (α s ≫ P)
            ((CatInfty.functor
                ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj S) (ULift.up a.edge)
                  (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map F)).hom ≫
              α t) := by
  obtain ⟨φ, hφ, hφ'⟩ := exists_fibrewise_equivalence i hi
  have hX : IsCoCartesianFibration (coCartesianFibrationCategory.toOver X).hom :=
    (show (coCartesianSubcategory S).Obj from EnrichedFunctor.obj X ⟨⟨0⟩⟩).2
  refine ⟨fun s => β s ≫ fibreMap φ.left (Over.w φ) s, fun s => (hβ s).comp (hφ' s), fun s t a =>
    ⟨hX.exists_isAssociatedFunctor a, fun P hP => ?_⟩⟩
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hF s t a
  have : Quasicategory (CatInfty.obj (F.app _ (ULift.up s))).obj :=
    (CatInfty.obj (F.app _ (ULift.up s))).property
  refine natEquiv_comp_of_transformation hX hP (h := h ≫ φ.left)
    ⟨by rw [Category.assoc, Over.w φ, hh], fun k => ?_⟩ ?_ ?_
  · rw [← Category.assoc, yonedaEquiv_comp]
    exact hφ _ (hhc k)
  · rw [reassoc_of% h₀]
    exact (congrArg (β s ≫ ·) (fibreMap_ι φ.left (Over.w φ) s)).symm.trans
      (Category.assoc _ _ _).symm
  · rw [reassoc_of% h₁]
    exact (congrArg (fun f => (CatInfty.functor _).hom ≫ β t ≫ f)
      (fibreMap_ι φ.left (Over.w φ) t)).symm

end InfinityCat.Straightening

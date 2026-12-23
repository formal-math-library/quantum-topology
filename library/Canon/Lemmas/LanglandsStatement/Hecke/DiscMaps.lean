import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.OpenPair

/-!
# Maps of discs over the product

The inclusion of the disc commutes with restriction to the disc of a subtuple, and its composite
with the projection to the base is the structure map of the functions on the disc.

## Main results

* `ClassicalLanglands.IsDiscInclusion.discMap_comp`
* `ClassicalLanglands.IsDiscInclusion.comp_hom`
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands

section Subtuple

variable {B : Scheme.{u}} {X S S' : Over B} {ι : Type v} [Fintype ι] {κ : Type w} [Fintype κ]
  [IsSeparated X.hom] {a : S' ⟶ S} {x : ι → (S ⟶ X)} {x' : κ → (S' ⟶ X)}

/-- The restrictions to the neighbourhoods commute with restriction to a subtuple. -/
theorem IsSubtuple.neighbourhoodToDisc_specMap_discMap (h : IsSubtuple a x x') (n : ℕ) :
    neighbourhoodToDisc x' n ≫ Spec.map h.discMap =
      h.neighbourhoodMap.app n ≫ neighbourhoodToDisc x n := by
  have w : h.discMap ≫ limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op n) =
      limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n) ≫
        (h.neighbourhoodMap.app n).appTop :=
    limMap_whiskerRight_Γ_π h.neighbourhoodMap n
  change (_ ≫ Spec.map _) ≫ Spec.map _ = _ ≫ _ ≫ Spec.map _
  rw [Category.assoc]
  refine (congrArg (_ ≫ ·) (Spec.map_comp h.discMap _).symm).trans ?_
  refine (congrArg (fun t => _ ≫ Spec.map t) w).trans ?_
  refine (congrArg (_ ≫ ·) (Spec.map_comp _ _)).trans ?_
  exact (Scheme.toSpecΓ_naturality_assoc (h.neighbourhoodMap.app n) _).symm

variable [IsAffine S.left]

/-- The inclusion of the disc commutes with restriction to a subtuple. -/
theorem IsDiscInclusion.discMap_comp (h : IsSubtuple a x x')
    {i : affineDisc x ⟶ pullback X.hom S.hom} (hi : IsDiscInclusion x i)
    {i' : affineDisc x' ⟶ pullback X.hom S'.hom} (hi' : IsDiscInclusion x' i') :
    Spec.map h.discMap ≫ i = i' ≫ testMap a := by
  have := isSeparated_pullback (X := X) (S := S)
  refine hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x').obj n)
    (fun n => limit.π ((graphsNeighbourhood x').op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer x' r fun n => (mem_discKer x').2 (hr n)) fun n => ?_
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  show neighbourhoodToDisc x' n ≫ _ = neighbourhoodToDisc x' n ≫ _
  refine ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ i) (h.neighbourhoodToDisc_specMap_discMap n))).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hi n)).trans ?_)
  exact (h.neighbourhoodMap_ι n).trans
    ((congrArg (· ≫ testMap a) (hi' n)).symm.trans (Category.assoc _ _ _))

end Subtuple

section Base

variable {R : CommRingCat.{u}} {X S : Over (Spec R)} {ι : Type v} [Fintype ι]
  {x : ι → (S ⟶ X)}

/-- The disc lies over the base by the functions of the base. -/
theorem IsDiscInclusion.comp_hom {i : affineDisc x ⟶ pullback X.hom S.hom}
    (hi : IsDiscInclusion x i) :
    i ≫ (X ⊗ S).hom = Spec.map ((Scheme.ΓSpecIso R).inv ≫ discBaseMap x) := by
  refine hom_ext_of_tower (Z := fun n => (graphsNeighbourhood x).obj n)
    (fun n => limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n))
    (fun r hr => eq_zero_of_forall_mem_discKer x r fun n => (mem_discKer x).2 (hr n)) fun n => ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  show (neighbourhoodToDisc x n ≫ i ≫ (X ⊗ S).hom) = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (X ⊗ S).hom) (hi n)).trans ?_)
  have e : Spec.map (limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) (op n)) ≫
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ discBaseMap x) =
        Spec.map (neighbourhoodToBase x n).appTop ≫ Spec.map (Scheme.ΓSpecIso R).inv := by
    refine (Spec.map_comp _ _).symm.trans ((congrArg Spec.map
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (discBaseMap_π x (op n))))).trans ?_)
    exact Spec.map_comp _ _
  refine Eq.trans ?_ (congrArg (((graphsNeighbourhood x).obj n).toSpecΓ ≫ ·) e).symm
  refine Eq.trans ?_ (Scheme.toSpecΓ_naturality_assoc (neighbourhoodToBase x n) _)
  simp [neighbourhoodToBase, pullback.condition]

end Base

end ClassicalLanglands

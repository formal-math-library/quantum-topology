import Canon.AlgebraicTopology.Quasicategory.OpDuality
import Canon.InfinityCat.LeftCofinal
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.LocalObjects.OpHomotopyLifting
import Canon.Lemmas.InfinityCat.MappingSpaces.OppositeHomSpace

/-!
# Right cofinal maps and left fibrations

Reversing the simplices identifies the maps over a base into the opposite of a simplicial set with
the opposite of the maps over the base.  So restriction along a right cofinal map is a homotopy
equivalence on the sections of every left fibration.

## Main results

* `InfinityCat.exists_mapOverOpIso`: maps over the base and opposites.
* `InfinityCat.IsRightCofinal.isHomotopyEquivalence_restrict`: the consequence for left fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {K L X Z : SSet.{u}}

/-- The comparison of opposites of products is natural in the second factor. -/
theorem whiskerLeft_opTensor {Z' : SSet.{u}} (s : Z ⟶ Z') :
    K.op ◁ opFunctor.map s ≫ opTensor K Z' = opTensor K Z ≫ opFunctor.map (K ◁ s) := rfl

/-- Maps over the opposite base into the opposite are the opposite of the maps over the base. -/
theorem exists_mapOverOpIso (j : K ⟶ L) (p : X ⟶ L) {j' : K.op ⟶ L.op}
    (hj' : opFunctor.map j = j') :
    ∃ φ : (mapOver j p).op ≅ mapOver j' (opFunctor.map p),
      K.op ◁ φ.hom ≫ mapOver.ev _ _ = opTensor K _ ≫ opFunctor.map (mapOver.ev j p) := by
  subst hj'
  let M := mapOver j p
  let N := mapOver (opFunctor.map j) (opFunctor.map p)
  let fwd : M.op ⟶ N := mapOver.curry _ _ (opTensor K M ≫ opFunctor.map (mapOver.ev j p)) (by
    rw [Category.assoc, ← Functor.map_comp, mapOver.ev_comp, Functor.map_comp]
    rfl)
  have hfwd : K.op ◁ fwd ≫ mapOver.ev _ _ = opTensor K M ≫ opFunctor.map (mapOver.ev j p) :=
    mapOver.whiskerLeft_curry_ev _ _ _ _
  let e : ∀ Y : SSet.{u}, Y ≅ Y.op.op := fun Y => (opFunctorCompOpFunctorIso.app Y).symm
  let Ψ : (K ⊗ N.op).op ⟶ X.op := CartesianMonoidalCategory.prodComparison opFunctor K N.op ≫
    K.op ◁ (e N).inv ≫ mapOver.ev (opFunctor.map j) (opFunctor.map p)
  have hΨ : opFunctor.preimage Ψ ≫ p = fst K N.op ≫ j := opFunctor.map_injective (by
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_comp]
    simp only [Ψ, Category.assoc, mapOver.ev_comp]
    exact CartesianMonoidalCategory.prodComparison_fst_assoc _ _ _ _)
  let back : N ⟶ M.op := (e N).hom ≫ opFunctor.map (mapOver.curry j p (opFunctor.preimage Ψ) hΨ)
  have hid : back ≫ fwd = 𝟙 N := mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hfwd, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, reassoc_of% (whiskerLeft_opTensor (K := K)), ← Functor.map_comp,
      mapOver.whiskerLeft_curry_ev, Functor.map_preimage]
    have h : opTensor K N.op ≫ CartesianMonoidalCategory.prodComparison opFunctor K N.op = 𝟙 _ :=
      rfl
    rw [reassoc_of% h, ← MonoidalCategory.whiskerLeft_comp_assoc, (e N).hom_inv_id])
  have : Mono fwd := ⟨fun {Y} r r' hr => by
    rw [← cancel_epi (e Y).inv, ← opFunctor.map_preimage ((e Y).inv ≫ r),
      ← opFunctor.map_preimage ((e Y).inv ≫ r')]
    have : IsIso (opTensor K Y.op) := inv_prodComparison_opFunctor K Y.op ▸ inferInstance
    refine congrArg opFunctor.map (mapOver.hom_ext _ _ (opFunctor.map_injective ?_))
    rw [← cancel_epi (opTensor K Y.op), Functor.map_comp, Functor.map_comp,
      ← reassoc_of% (whiskerLeft_opTensor (K := K)),
      ← reassoc_of% (whiskerLeft_opTensor (K := K)), ← hfwd,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Functor.map_preimage, Functor.map_preimage, Category.assoc, Category.assoc, hr]⟩
  exact ⟨⟨fwd, back, by
    rw [← cancel_mono fwd, Category.assoc, hid]
    exact (Category.comp_id _).trans (Category.id_comp _).symm, hid⟩, hfwd⟩

/-- **Restriction along a right cofinal map** is a homotopy equivalence on the sections of every
left fibration. -/
theorem IsRightCofinal.isHomotopyEquivalence_restrict {j : K ⟶ L} (hj : IsRightCofinal j)
    {p : X ⟶ L} (hp : SSet.leftFibrations p) :
    IsHomotopyEquivalence (mapOver.restrict j p) := by
  have := hp.kanComplex_mapOver (𝟙 L)
  have := hp.kanComplex_mapOver j
  obtain ⟨φ, hφ⟩ := exists_mapOverOpIso (𝟙 L) p (opFunctor.map_id L)
  obtain ⟨ψ, hψ⟩ := exists_mapOverOpIso j p rfl
  have h : opFunctor.map (mapOver.restrict j p) ≫ ψ.hom =
      φ.hom ≫ mapOver.restrict (opFunctor.map j) (opFunctor.map p) := by
    refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hψ,
      reassoc_of% (whiskerLeft_opTensor (K := K)), ← Functor.map_comp,
      mapOver.whiskerLeft_restrict_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc]
    erw [hφ]
    rfl
  have h' : IsHomotopyEquivalence (opFunctor.map (mapOver.restrict j p)) := by
    refine (hj _ _ (isRightFibration_op hp)).of_arrow_iso φ.symm ψ.symm ?_
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, φ.inv_hom_id_assoc]
  have : KanComplex (mapOver j p).op := kanComplex_op
  have : KanComplex (mapOver (𝟙 L) p).op := kanComplex_op
  exact (isHomotopyEquivalence_op h').of_arrow_iso (opFunctorCompOpFunctorIso.app _)
    (opFunctorCompOpFunctorIso.app _) (opFunctorCompOpFunctorIso.hom.naturality _)

end InfinityCat

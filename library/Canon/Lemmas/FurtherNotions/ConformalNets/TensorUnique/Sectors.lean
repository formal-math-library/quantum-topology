/-
The tensor product of sectors is one symmetric monoidal structure.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Defects
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorCategories.Sectors

/-!
# The tensor product of sectors is one symmetric monoidal structure

Two choices of tensor products give one symmetric monoidal structure on sectors: the identity
functor is symmetric monoidal from the one to the other, through the isomorphisms of products that
keep both factors, and in no other way that keeps them. These isomorphisms lie over those of the
products of defects.

## Main definitions

* `FurtherNotions.ConformalNets.KeepsSectors`: keeping both factors.
* `FurtherNotions.ConformalNets.sectorComparison`: the isomorphism that keeps them.
* `FurtherNotions.ConformalNets.sectorsId`: the identity functor between the two structures.

## Main results

* `FurtherNotions.ConformalNets.existsUnique_sectorsId`: it is the only one that keeps the factors.
-/

open CategoryTheory VonNeumannAlgebra VonNeumannAlgebra.HilbertTensor ConformalNet
  FieldTheoryResults.ConformalNets
open SectorObj (upperFunctor lowerFunctor unit hom_ext operator_ext id_apply comp_apply)

noncomputable section

namespace FurtherNotions.ConformalNets

variable (T T' : SpatialTensor)

/-- A morphism between the products of two sectors in two choices keeps the factors. -/
structure KeepsSectors (H K : SectorObj) (κ : T'.obj₂ H K ⟶ T.obj₂ H K) : Prop where
  /-- On the upper defects. -/
  upper : KeepsDefects T T' (upperFunctor.obj H) (upperFunctor.obj K) (upperFunctor.map κ)
  /-- On the lower defects. -/
  lower : KeepsDefects T T' (lowerFunctor.obj H) (lowerFunctor.obj K) (lowerFunctor.map κ)
  /-- On the spaces. -/
  apply (ξ : H.sector.sector.space) (η : K.sector.sector.space) :
    κ.toCLM ((T'.space₂ H K).symm (tensorVector ξ η)) = (T.space₂ H K).symm (tensorVector ξ η)

/-- Some morphism keeps the factors. -/
theorem exists_keepsSectors (H K : SectorObj) :
    ∃ κ : T'.obj₂ H K ⟶ T.obj₂ H K, KeepsSectors T T' H K κ := by
  obtain ⟨κ, hs, ht, hu, hl, hT⟩ := exists_sectorHom_tensor (Z := T'.obj₂ H K)
    (Z₂ := T.obj₂ H K) (T'.isTensor₂ H K) (T.isTensor₂ H K) (𝟙 H) (𝟙 K)
  exact ⟨κ, ⟨hs, ht, hu⟩, ⟨hs, ht, hl⟩, fun ξ η => (T.space₂ H K).injective
    ((hT ξ η).trans ((T.space₂ H K).apply_symm_apply _).symm)⟩

variable {T T'} in
/-- It is an isomorphism. -/
theorem KeepsSectors.isIso {H K : SectorObj} {κ : T'.obj₂ H K ⟶ T.obj₂ H K}
    (h : KeepsSectors T T' H K κ) : IsIso κ := by
  let e := (T'.space₂ H K).trans (T.space₂ H K).symm
  have he : κ.toCLM = e.toLinearIsometry.toContinuousLinearMap :=
    operator_ext (T'.space₂ H K) fun ξ η => (h.apply ξ η).trans
      (congrArg (T.space₂ H K).symm ((T'.space₂ H K).apply_symm_apply _).symm)
  exact SectorObj.isIso_of_bijective κ (he ▸ e.bijective)

/-- The isomorphism between the products of two sectors that keeps the factors. -/
def sectorComparison (H K : SectorObj) : T'.obj₂ H K ≅ T.obj₂ H K :=
  @asIso _ _ _ _ (exists_keepsSectors T T' H K).choose
    (exists_keepsSectors T T' H K).choose_spec.isIso

/-- It keeps the factors. -/
theorem keepsSectors_sectorComparison (H K : SectorObj) :
    KeepsSectors T T' H K (sectorComparison T T' H K).hom :=
  (exists_keepsSectors T T' H K).choose_spec

variable {T T'} in
/-- No other morphism keeps them. -/
theorem KeepsSectors.eq {H K : SectorObj} {κ : T'.obj₂ H K ⟶ T.obj₂ H K}
    (h : KeepsSectors T T' H K κ) : κ = (sectorComparison T T' H K).hom :=
  have h' := keepsSectors_sectorComparison T T' H K
  hom_ext (h.upper.eq.trans h'.upper.eq.symm) (h.lower.eq.trans h'.lower.eq.symm)
    (operator_ext (T'.space₂ H K) fun ξ η => (h.apply ξ η).trans (h'.apply ξ η).symm)

/-- It lies over the comparison of the upper defects. -/
theorem upper_sectorComparison (H K : SectorObj) :
    upperFunctor.map (sectorComparison T T' H K).hom =
      defectComparison T T' (upperFunctor.obj H) (upperFunctor.obj K) :=
  (keepsSectors_sectorComparison T T' H K).upper.eq

/-- It lies over the comparison of the lower defects. -/
theorem lower_sectorComparison (H K : SectorObj) :
    lowerFunctor.map (sectorComparison T T' H K).hom =
      defectComparison T T' (lowerFunctor.obj H) (lowerFunctor.obj K) :=
  (keepsSectors_sectorComparison T T' H K).lower.eq

/-- The comparisons of the products of sectors are natural. -/
theorem sectorComparison_natural {H H' K K' : SectorObj} (f : H ⟶ H') (g : K ⟶ K') :
    T'.map₂ f g ≫ (sectorComparison T T' H' K').hom =
      (sectorComparison T T' H K).hom ≫ T.map₂ f g :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_map₂, T'.upper_map₂, upper_sectorComparison]
        exact defectComparison_natural T T' _ _)
    (by simp only [Functor.map_comp, T.lower_map₂, T'.lower_map₂, lower_sectorComparison]
        exact defectComparison_natural T T' _ _)
    (operator_ext (T'.space₂ H K) fun _ _ => by
      simp only [comp_apply, T.map_apply₂, T'.map_apply₂,
        (keepsSectors_sectorComparison T T' _ _).apply])

/-- They are compatible with the associators. -/
theorem sectorComparison_associativity (H K L : SectorObj) :
    T'.map₂ (sectorComparison T T' H K).hom (𝟙 L) ≫
        (sectorComparison T T' (T.obj₂ H K) L).hom ≫ T.associator₂ H K L =
      T'.associator₂ H K L ≫ T'.map₂ (𝟙 H) (sectorComparison T T' K L).hom ≫
        (sectorComparison T T' H (T.obj₂ K L)).hom :=
  hom_ext
    (by simp only [Functor.map_comp, T'.upper_map₂, T.upper_associator₂, T'.upper_associator₂,
          upper_sectorComparison]
        exact defectComparison_associativity T T' _ _ _)
    (by simp only [Functor.map_comp, T'.lower_map₂, T.lower_associator₂, T'.lower_associator₂,
          lower_sectorComparison]
        exact defectComparison_associativity T T' _ _ _)
    (ext_threefold (u := T'.space₂ H K) (v := T'.space₂ (T'.obj₂ H K) L) fun _ _ _ => by
      simp only [comp_apply, id_apply, T'.map_apply₂, T.associator_apply₂, T'.associator_apply₂,
        (keepsSectors_sectorComparison T T' _ _).apply])

/-- They are compatible with the right unitors. -/
theorem sectorComparison_unitality (H : SectorObj) :
    T'.map₂ (𝟙 H) (𝟙 unit) ≫ (sectorComparison T T' H unit).hom ≫ T.rightUnitor₂ H =
      T'.rightUnitor₂ H :=
  hom_ext
    (by simp only [Functor.map_comp, T'.upper_map₂, T.upper_rightUnitor₂, T'.upper_rightUnitor₂,
          upper_sectorComparison]
        exact defectComparison_unitality T T' _)
    (by simp only [Functor.map_comp, T'.lower_map₂, T.lower_rightUnitor₂, T'.lower_rightUnitor₂,
          lower_sectorComparison]
        exact defectComparison_unitality T T' _)
    (operator_ext (T'.space₂ H unit) fun _ _ => by
      simp only [comp_apply, id_apply, T'.map_apply₂, T.rightUnitor_apply₂, T'.rightUnitor_apply₂,
        (keepsSectors_sectorComparison T T' _ _).apply])

/-- They are compatible with the braidings. -/
theorem sectorComparison_braided (H K : SectorObj) :
    (sectorComparison T T' H K).hom ≫ T.braiding₂ H K =
      T'.braiding₂ H K ≫ (sectorComparison T T' K H).hom :=
  hom_ext
    (by simp only [Functor.map_comp, T.upper_braiding₂, T'.upper_braiding₂, upper_sectorComparison]
        exact defectComparison_braided T T' _ _)
    (by simp only [Functor.map_comp, T.lower_braiding₂, T'.lower_braiding₂, lower_sectorComparison]
        exact defectComparison_braided T T' _ _)
    (operator_ext (T'.space₂ H K) fun _ _ => by
      simp only [comp_apply, T.braiding_apply₂, T'.braiding_apply₂,
        (keepsSectors_sectorComparison T T' _ _).apply])

/-- **The identity functor of sectors is symmetric monoidal** between the structures given by two
choices of tensor products. -/
@[instance_reducible]
def sectorsId : @Functor.Braided SectorObj _ T.monoidalCategory₂
    T.symmetricCategory₂.toBraidedCategory SectorObj _ T'.monoidalCategory₂
    T'.symmetricCategory₂.toBraidedCategory (𝟭 SectorObj) :=
  @braidedOfComparisons SectorObj SectorObj _ _ T.monoidalCategory₂ T'.monoidalCategory₂
    T.symmetricCategory₂.toBraidedCategory T'.symmetricCategory₂.toBraidedCategory (𝟭 SectorObj)
    (Iso.refl _) (sectorComparison T T') (sectorComparison_natural T T')
    (sectorComparison_associativity T T') (sectorComparison_unitality T T')
    (sectorComparison_braided T T')

/-- **Exactly one symmetric monoidal structure on the identity functor keeps the factors.** -/
theorem existsUnique_sectorsId :
    ∃! F : @Functor.Braided SectorObj _ T.monoidalCategory₂ T.symmetricCategory₂.toBraidedCategory
      SectorObj _ T'.monoidalCategory₂ T'.symmetricCategory₂.toBraidedCategory (𝟭 SectorObj),
      ∀ H K, KeepsSectors T T' H K (F.toMonoidal.toLaxMonoidal.μ H K) :=
  ⟨sectorsId T T', keepsSectors_sectorComparison T T', fun F hF =>
    @braided_ext SectorObj SectorObj _ _ T.monoidalCategory₂ T'.monoidalCategory₂
      T.symmetricCategory₂.toBraidedCategory T'.symmetricCategory₂.toBraidedCategory (𝟭 SectorObj) F
      (sectorsId T T') fun H K => (hF H K).eq⟩

end FurtherNotions.ConformalNets

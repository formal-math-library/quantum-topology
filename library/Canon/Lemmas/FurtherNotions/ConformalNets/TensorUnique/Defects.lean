/-
The tensor product of defects is one symmetric monoidal structure.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.TensorUnique.Nets

/-!
# The tensor product of defects is one symmetric monoidal structure

Two choices of tensor products give one symmetric monoidal structure on defects: the identity
functor is symmetric monoidal from the one to the other, through the isomorphisms of products that
keep both factors, and in no other way that keeps them. These isomorphisms lie over those of the
products of nets.

## Main definitions

* `FurtherNotions.ConformalNets.KeepsDefects`: keeping both factors.
* `FurtherNotions.ConformalNets.defectComparison`: the isomorphism that keeps them.
* `FurtherNotions.ConformalNets.defectsId`: the identity functor between the two structures.

## Main results

* `FurtherNotions.ConformalNets.existsUnique_defectsId`: it is the only one that keeps the factors.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet FieldTheoryResults.ConformalNets
open SpatialTensor (unit₁)
open StatementNotions.ConformalNets (netComparison isTensorMap_netComparison eq_netComparison)

noncomputable section

namespace FurtherNotions.ConformalNets

/-- Isomorphisms of defects with equal components are equal. -/
theorem defect_hom_ext {X Y : DefectObj} {f g : X ⟶ Y} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ I, f.iso.hom I = g.iso.hom I) : f = g :=
  DefectHom.ext hs ht fun I x => congrArg
    (fun φ : NormalStarAlgHom (X.defect.net.alg I).alg (Y.defect.net.alg I).alg => φ x) (h I)

variable (T T' : SpatialTensor)

/-- An isomorphism between the products of two defects in two choices keeps the factors. -/
structure KeepsDefects (X Y : DefectObj) (κ : T'.obj₁ X Y ⟶ T.obj₁ X Y) : Prop where
  /-- On the white nets. -/
  src (I : Interval) : KeepsFactors ((T'.product₀ X.src Y.src).iso I)
    ((T.product₀ X.src Y.src).iso I) (κ.src.hom I)
  /-- On the black nets. -/
  tgt (I : Interval) : KeepsFactors ((T'.product₀ X.tgt Y.tgt).iso I)
    ((T.product₀ X.tgt Y.tgt).iso I) (κ.tgt.hom I)
  /-- On the defects. -/
  iso (I : BiInterval) : KeepsFactors ((T'.product₁ X Y).iso I) ((T.product₁ X Y).iso I)
    (κ.iso.hom I)

/-- Some isomorphism over the comparisons of the products of nets keeps the factors. -/
theorem exists_defectComparison (X Y : DefectObj) :
    ∃ η : DefectIsoOver (netComparison T' (T.product₀ X.src Y.src))
      (netComparison T' (T.product₀ X.tgt Y.tgt)) (T'.obj₁ X Y).defect.net
      (T.obj₁ X Y).defect.net, ∀ I, KeepsFactors ((T'.product₁ X Y).iso I) ((T.product₁ X Y).iso I)
        (η.hom I) :=
  (existsUnique_defectIso_tensor (T'.product₁ X Y) (T.product₁ X Y)
    (isTensorMap_netComparison T' (T.product₀ X.src Y.src))
    (isTensorMap_netComparison T' (T.product₀ X.tgt Y.tgt)) (DefectIsoOver.id X.defect.net)
    (DefectIsoOver.id Y.defect.net)).exists

/-- The isomorphism between the products of two defects that keeps the factors. -/
def defectComparison (X Y : DefectObj) : T'.obj₁ X Y ⟶ T.obj₁ X Y :=
  ⟨_, _, (exists_defectComparison T T' X Y).choose⟩

/-- It keeps the factors. -/
theorem keepsDefects_defectComparison (X Y : DefectObj) :
    KeepsDefects T T' X Y (defectComparison T T' X Y) :=
  ⟨isTensorMap_netComparison T' (T.product₀ X.src Y.src),
    isTensorMap_netComparison T' (T.product₀ X.tgt Y.tgt),
    (exists_defectComparison T T' X Y).choose_spec⟩

variable {T T'} in
/-- No other isomorphism keeps them. -/
theorem KeepsDefects.eq {X Y : DefectObj} {κ : T'.obj₁ X Y ⟶ T.obj₁ X Y}
    (h : KeepsDefects T T' X Y κ) : κ = defectComparison T T' X Y :=
  defect_hom_ext (eq_netComparison T' h.src) (eq_netComparison T' h.tgt) fun I =>
    (h.iso I).hom_eq ((T'.product₁ X Y).bijective I) ((T.product₁ X Y).bijective I)
      ((keepsDefects_defectComparison T T' X Y).iso I)

/-- The comparisons of the products of defects are natural. -/
theorem defectComparison_natural {X X' Y Y' : DefectObj} (f : X ⟶ X') (g : Y ⟶ Y') :
    T'.map₁ f g ≫ defectComparison T T' X' Y' = defectComparison T T' X Y ≫ T.map₁ f g :=
  defect_hom_ext (netComparison_natural T T' f.src g.src) (netComparison_natural T T' f.tgt g.tgt)
    fun I => KeepsFactors.natural ((T'.product₁ X Y).bijective I) ((T.product₁ X' Y').bijective I)
      ((keepsDefects_defectComparison T T' X Y).iso I)
      ((keepsDefects_defectComparison T T' X' Y').iso I) (T'.isTensorMap_map₁ f g I)
      (T.isTensorMap_map₁ f g I)

/-- They are compatible with the associators. -/
theorem defectComparison_associativity (X Y Z : DefectObj) :
    T'.map₁ (defectComparison T T' X Y) (𝟙 Z) ≫ defectComparison T T' (T.obj₁ X Y) Z ≫
        T.associator₁ X Y Z =
      T'.associator₁ X Y Z ≫ T'.map₁ (𝟙 X) (defectComparison T T' Y Z) ≫
        defectComparison T T' X (T.obj₁ Y Z) :=
  defect_hom_ext (netComparison_associativity T T' X.src Y.src Z.src)
    (netComparison_associativity T T' X.tgt Y.tgt Z.tgt) fun I =>
      KeepsFactors.associativity ((T'.product₁ X Y).bijective I)
        ((T'.product₁ (T'.obj₁ X Y) Z).bijective I) ((T'.product₁ Y Z).bijective I)
        ((T.product₁ Y Z).bijective I) ((T.product₁ X (T.obj₁ Y Z)).bijective I)
        ((keepsDefects_defectComparison T T' X Y).iso I)
        (T'.isTensorMap_map₁ (defectComparison T T' X Y) (𝟙 Z) I)
        ((keepsDefects_defectComparison T T' (T.obj₁ X Y) Z).iso I)
        (T.isReassociationMap_associator₁ X Y Z I) (T'.isReassociationMap_associator₁ X Y Z I)
        ((keepsDefects_defectComparison T T' Y Z).iso I)
        (T'.isTensorMap_map₁ (𝟙 X) (defectComparison T T' Y Z) I)
        ((keepsDefects_defectComparison T T' X (T.obj₁ Y Z)).iso I)

/-- They are compatible with the right unitors. -/
theorem defectComparison_unitality (X : DefectObj) :
    T'.map₁ (𝟙 X) (𝟙 unit₁) ≫ defectComparison T T' X unit₁ ≫ T.rightUnitor₁ X =
      T'.rightUnitor₁ X :=
  defect_hom_ext (netComparison_unitality T T' X.src) (netComparison_unitality T T' X.tgt)
    fun I => IsRightUnitMap.hom_eq
      ⟨fun z x hz => (T.isRightUnitMap_rightUnitor₁ X I).left _ x
        (((keepsDefects_defectComparison T T' X unit₁).iso I).1 _ x
          ((T'.isTensorMap_map₁ (𝟙 X) (𝟙 unit₁) I).1 z x hz)),
        (T'.isRightUnitMap_rightUnitor₁ X I).scalar, (T'.product₁ X unit₁).bijective I⟩
      (T'.isRightUnitMap_rightUnitor₁ X I)

/-- They are compatible with the braidings. -/
theorem defectComparison_braided (X Y : DefectObj) :
    defectComparison T T' X Y ≫ T.braiding₁ X Y = T'.braiding₁ X Y ≫ defectComparison T T' Y X :=
  defect_hom_ext (netComparison_braided T T' X.src Y.src) (netComparison_braided T T' X.tgt Y.tgt)
    fun I => (KeepsFactors.exchange ((T'.product₁ X Y).bijective I) ((T.product₁ Y X).bijective I)
      ((keepsDefects_defectComparison T T' X Y).iso I)
      ((keepsDefects_defectComparison T T' Y X).iso I) (T'.isExchangeMap_braiding₁ X Y I)
      (T.isExchangeMap_braiding₁ X Y I)).symm

/-- **The identity functor of defects is symmetric monoidal** between the structures given by two
choices of tensor products. -/
@[instance_reducible]
def defectsId : @Functor.Braided DefectObj _ T.monoidalCategory₁
    T.symmetricCategory₁.toBraidedCategory DefectObj _ T'.monoidalCategory₁
    T'.symmetricCategory₁.toBraidedCategory (𝟭 DefectObj) :=
  @braidedOfComparisons DefectObj DefectObj _ _ T.monoidalCategory₁ T'.monoidalCategory₁
    T.symmetricCategory₁.toBraidedCategory T'.symmetricCategory₁.toBraidedCategory (𝟭 DefectObj)
    (Iso.refl _) (fun X Y => asIso (defectComparison T T' X Y)) (defectComparison_natural T T')
    (defectComparison_associativity T T') (defectComparison_unitality T T')
    (defectComparison_braided T T')

/-- **Exactly one symmetric monoidal structure on the identity functor keeps the factors.** -/
theorem existsUnique_defectsId :
    ∃! F : @Functor.Braided DefectObj _ T.monoidalCategory₁ T.symmetricCategory₁.toBraidedCategory
      DefectObj _ T'.monoidalCategory₁ T'.symmetricCategory₁.toBraidedCategory (𝟭 DefectObj),
      ∀ X Y, KeepsDefects T T' X Y (F.toMonoidal.toLaxMonoidal.μ X Y) :=
  ⟨defectsId T T', keepsDefects_defectComparison T T', fun F hF =>
    @braided_ext DefectObj DefectObj _ _ T.monoidalCategory₁ T'.monoidalCategory₁
      T.symmetricCategory₁.toBraidedCategory T'.symmetricCategory₁.toBraidedCategory (𝟭 DefectObj) F
      (defectsId T T') fun X Y => (hF X Y).eq⟩

end FurtherNotions.ConformalNets

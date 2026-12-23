import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Canon.LanglandsStatement.SatakeFunctor.IdentityOperation
import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends
import Canon.Lemmas.SatakeTheory.LocalHecke.FibreMap
import Canon.Lemmas.SatakeTheory.TupleFibre.Positions
import Canon.Lemmas.SatakeTheory.TupleFibre.SpaceSections

/-!
# Sheaves on the local Hecke spaces over one colour are crystals

The chains with roots over the identity of a colour form a prestack in groupoids when all chains
are a left fibration.  The quasi-coherent sheaves on its de Rham prestack are equivalent to the
fibre over the colour of the family of all sheaves on the local Hecke spaces, with the same values.

## Main definitions and results

* `LanglandsTheory.ColourCrystals.chainPrestack`: the prestack of chains over an operation.
* `LanglandsTheory.ColourCrystals.crystals`: crystals as sheaves of the family, with
  `isEquivalence_crystals` and `exists_crystals_eq`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
open LanglandsTheory.Sections (positionPoints positionBase toParts toParts_bijective)
open LanglandsStatement.FactorisationOperation (identity)
open SatakeTheory (positionSections valueAt)

noncomputable section

namespace LanglandsTheory.ColourCrystals

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- The points of the local Hecke spaces are the chains with roots over the reduced algebras. -/
theorem isPullback_chains :
    IsPullback (automorphicPoints.toChains k H X)
      (lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))
      (lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) := by
  rw [show lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
    (automorphicPoints k H X).hom from
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)]
  have hm : ∀ {Z : SSet.{u + 1}} {a b : Z ⟶ nerve FactorisationOperation.{u + 1} ⊗
      nerve (CommAlgCat.{u} k)}, a ≫ operationChains = b ≫ operationChains → a = b := by
    refine fun {Z a b} h => SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    have hz := ConcreteCategory.congr_hom (NatTrans.congr_app h d) z
    exact Prod.ext (congrArg (fun c : ComposableArrows (OperationWithAlgebra k) _ =>
      c ⋙ CategoryTheory.Prod.fst _ _) hz) (congrArg (fun c : ComposableArrows
        (OperationWithAlgebra k) _ => c ⋙ CategoryTheory.Prod.snd _ _) hz)
  have hq : lift (smallNerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.snd _ _)) ≫
        operationChains = nerveMap (RootedChainPoint.toBase k H X) := rfl
  refine IsPullback.mk' (hm ?_) (fun T φ φ' h₁ h₂ => pullback.hom_ext h₂ h₁)
    fun T a b h => ⟨pullback.lift b a ?_, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
  · rw [Category.assoc, Category.assoc, hq]
    exact pullback.condition.symm
  · rw [← hq, ← Category.assoc a, h, Category.assoc]
    rfl

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The prestack in groupoids of the chains with roots over an operation. -/
abbrev chainPrestack (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) ρ

include hL in
/-- The points of the local Hecke spaces are a left fibration when the chains are. -/
theorem leftFibrations_points : leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) := by
  rw [show lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
    (automorphicPoints k H X).hom from
      CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)]
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _).flip hL

variable (k H X) in
/-- The operations of the dg points. -/
abbrev dgOperations : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶
    nerve FactorisationOperation.{u + 1} :=
  pullback.fst _ _ ≫ automorphicPoints.toOperation k H X

variable (k H X) in
/-- The dg algebras of the dg points. -/
abbrev dgAlgebras : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ DGAlgebra k :=
  pullback.snd _ _

variable (c : FactorisationColour.{u + 1})

/-- The tuple of one colour. -/
abbrev tuple : ComposableArrows FactorisationOperad.{u + 1} 0 :=
  ComposableArrows.mk₀ (FactorisationOperad.single c)

/-- Its position. -/
abbrev position : Fin (FactorisationOperad.toFinPtd.obj ((tuple c).obj 0)).card := (0 : Fin 1)

/-- The sections over a tuple of one colour are those at its position. -/
theorem isIso_valueAt [CharZero k] : IsIso (valueAt (dgOperations k H X) (dgAlgebras k H X)
    (moduleFamilyProj k) (tuple c) (position c)) := by
  have hr (s : Fin (FactorisationOperad.toFinPtd.obj ((tuple c).obj 0)).card) : position c = s :=
    Subsingleton.elim (α := Fin 1) _ s
  obtain ⟨G, hG⟩ := SatakeTheory.exists_hom_vertexSections (ω := dgOperations k H X)
    (β := dgAlgebras k H X) (p := moduleFamilyProj k) (σ₀ := tuple c) fun s =>
      eqToHom (congrArg (fun s => (MarkedPair.sectionsOver (moduleFamilyProj k)
        (positionBase (dgOperations k H X) (dgAlgebras k H X) (tuple c) s) : SSet.{u + 1})) (hr s))
  have h : G ≫ valueAt _ _ _ _ (position c) = 𝟙 _ := hG _
  refine ⟨G, SatakeTheory.vertexSections_hom_ext fun s => ?_, h⟩
  obtain rfl := hr s
  rw [Category.assoc, h, Category.id_comp, Category.comp_id]

/-- The dg points over a colour are those at its position. -/
theorem isIso_toParts : IsIso (toParts (dgOperations k H X) (tuple c) (position c)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun d => (isIso_iff_bijective _).2 ?_
  obtain ⟨hi, hs⟩ := toParts_bijective (dgOperations k H X) (tuple c) d
  refine ⟨fun x y h => eq_of_heq (Sigma.mk.inj (@hi ⟨⟨position c⟩, x⟩ ⟨⟨position c⟩, y⟩ h)).2,
    fun z => ?_⟩
  obtain ⟨⟨⟨r⟩, x⟩, rfl⟩ := hs z
  obtain rfl : position c = r := Subsingleton.elim (α := Fin 1) _ r
  exact ⟨x, rfl⟩

/-- The dg points over the colour, in the de Rham prestack of its chains. -/
def toPrestack : positionPoints (dgOperations k H X) (tuple c) (position c) ⟶
    (Prestack.dgPoints (chainPrestack hL (identity c)).deRham : SSet.{u + 1}) :=
  (Hecke.fibreSpaceIso (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_chains k H X) (leftFibrations_points hL)
    (identity c)).inv

/-- It keeps the dg algebras. -/
theorem toPrestack_algebra : toPrestack hL c ≫ Prestack.dgPoints.algebra _ =
    pullback.snd _ _ ≫ dgAlgebras k H X :=
  (Iso.inv_comp_eq _).2 (Hecke.fibreSpaceIso_hom_base (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) (isPullback_chains k H X) (leftFibrations_points hL)
    _).symm

instance isIso_toPrestack : IsIso (toPrestack hL c) :=
  Iso.isIso_inv _

/-- The dg points of the chains over a colour are those where a sheaf over it has values. -/
def partsIso : (Prestack.dgPoints (chainPrestack hL (identity c)).deRham : SSet.{u + 1}) ≅
    partPoints (dgOperations k H X) (tuple c) :=
  (asIso (toPrestack hL c)).symm ≪≫
    @asIso _ _ _ _ (toParts (dgOperations k H X) (tuple c) (position c)) (isIso_toParts c)

theorem toParts_partsIso_inv : toParts (dgOperations k H X) (tuple c) (position c) ≫
    (partsIso hL c).inv = toPrestack hL c :=
  (Iso.comp_inv_eq _).2 (Iso.hom_inv_id_assoc (asIso (toPrestack hL c)) _).symm

variable [CharZero k]

/-- **Crystals on the chains over a colour**, as sheaves on the local Hecke spaces. -/
def crystals : (Prestack.QCoh (chainPrestack hL (identity c)).deRham : SSet.{u + 1}) ⟶
    fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (tuple c : (nerve _) _⦋0⦌) :=
  have := isIso_valueAt (k := k) (H := H) (X := X) c
  positionSections (moduleFamilyProj k) (toPrestack hL c) (toPrestack_algebra hL c) ≫
    inv (valueAt (dgOperations k H X) (dgAlgebras k H X) (moduleFamilyProj k) (tuple c)
      (position c)) ≫ toFibre _ _ _ _

include hL in
/-- The sheaves on the local Hecke spaces are an inner fibration over the operators. -/
theorem innerFibration_proj : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) :=
  have := quasicategory_dgAlgebra k
  innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL)
    (isCoCartesianFibration_moduleFamilyProj k) (hasPartitionExtensions_moduleFamilyProj k)

/-- **The sheaves over one colour are the crystals on its chains.** -/
theorem isEquivalence_crystals : IsEquivalence (crystals hL c) := by
  have := isIso_valueAt (k := k) (H := H) (X := X) c
  have := quasicategory_moduleBase k
  have := innerFibration_proj hL
  have hp := innerFibration_moduleFamilyProj k
  have : Quasicategory (tupleFibre (dgOperations k H X) (dgAlgebras k H X) (moduleFamilyProj k)
      (tuple c)) := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X)) _
  have h₁ : IsEquivalence (positionSections (moduleFamilyProj k) (toPrestack hL c)
      (toPrestack_algebra hL c)) :=
    SatakeTheory.isEquivalence_positionSections _ _ hp (MarkedPair.descends_of_isIso hp _)
  have := h₁.2.1
  exact h₁.comp ((isEquivalence_of_isIso _).comp
    (LevelFibre.isEquivalence_toFibre _ _ _ _ (isCoCartesianFibration_moduleFamilyProj k)))

/-- **The values of a crystal** as a sheaf on the local Hecke spaces are its own. -/
theorem exists_crystals_eq (N : (Prestack.QCoh (chainPrestack hL (identity c)).deRham :
      SSet.{u + 1}) _⦋0⦌) :
    ∃ hs, ((crystals hL c).app _ N).1 =
      ⟨tuple c, (partsIso hL c).inv ≫ Prestack.sectionMap _ N, hs⟩ := by
  have := isIso_valueAt (k := k) (H := H) (X := X) c
  have := isIso_toParts (k := k) (H := H) (X := X) c
  let S := toFibre (dgOperations k H X) (dgAlgebras k H X) (moduleFamilyProj k) (tuple c)
  let V := valueAt (dgOperations k H X) (dgAlgebras k H X) (moduleFamilyProj k) (tuple c)
    (position c)
  let w := (positionSections (moduleFamilyProj k) (toPrestack hL c)
    (toPrestack_algebra hL c)).app _ N
  let v := (inv V).app _ w
  have hv : V.app _ v = w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id V) (op ⦋0⦌)) w
  have h₁ : toParts (dgOperations k H X) (tuple c) (position c) ≫ sectionValue v =
      toPrestack hL c ≫ Prestack.sectionMap _ N := by
    rw [Prestack.sectionMap_eq_qcohFamily]
    exact (sectionValue_restriction _ rfl v).symm.trans ((congrArg sectionValue hv).trans
      (SatakeTheory.sectionValue_positionSections _ _ N))
  have h₂ : (S.app _ v).1.2.1 = (partsIso hL c).inv ≫ Prestack.sectionMap _ N := by
    refine (toFibre_app_vertex v).trans
      ((cancel_epi (toParts (dgOperations k H X) (tuple c) (position c))).1 (h₁.trans ?_))
    exact (congrArg (· ≫ Prestack.sectionMap _ N) (toParts_partsIso_inv hL c).symm).trans
      (Category.assoc _ _ _)
  exact ⟨h₂ ▸ (S.app _ v).1.2.2, Sigma.ext rfl (heq_of_eq (Subtype.ext h₂))⟩

end LanglandsTheory.ColourCrystals

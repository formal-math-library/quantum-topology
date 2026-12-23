import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SheafSections
import Canon.Lemmas.LanglandsSpectral.RK1.LineBundleMaps.Proofs.SingleModuleStack
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.Seesaw

/-!
# Sheaves as maps to the stack of single modules

Let the families of single modules be equivalent, over the comparison with animated algebras, to
a prestack `S`.  Its dg points are then equivalent to these families over semifree algebras, so
`S` carries a tautological sheaf, and the sheaves on a prestack correspond, up to isomorphism, to
the maps to `S`, up to natural equivalence over animated algebras, by pullback of this sheaf.

See more: Lurie, *Higher topos theory*, 3.3.2.

## Main results

* `LanglandsSpectral.LineBundleMaps.exists_tautologicalSheaf`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
open InfinityCat DerivedGeometry DerivedGeometry.Frame DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral.LineBundleMaps

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The points of a dg point. -/
abbrev pointOf (Y : Prestack k) : (dgPoints Y : SSet.{u + 1}) ⟶ Y.points :=
  (dgPoints Y).ι ≫ fst _ _

omit [CharZero k] in
/-- The map of dg points keeps the points. -/
theorem dgPointsMap_pointOf {X Y : Prestack k} (f : X ⟶ Y) :
    dgPointsMap f ≫ pointOf Y = pointOf X ≫ Hom.points f := by
  rw [pointOf, dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst,
    Category.assoc]

/-- The points of the dg points are equivalent to the points. -/
theorem isEquivalence_pointOf (Y : Prestack k) : InfinityCat.IsEquivalence (pointOf Y) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hA, hB, G, h₁, h₂⟩ := id (isEquivalence_toAnimated k)
  exact ((leftFibrations.isCoCartesianFibration Y.property).exists_isEquivalence_lift_of_isPullback
    (isPullback_dgPoints Y) (isEquivalence_toAnimated k) h₂.symm).1

/-- Maps to dg points equivalent as points over animated algebras are equivalent over semifree
algebras. -/
theorem areNaturallyEquivalentOver_toDGPoints {P : SSet.{u + 1}} {Y : Prestack k}
    {a b : P ⟶ (dgPoints Y : SSet.{u + 1})}
    (hab : b ≫ dgPoints.algebra Y = a ≫ dgPoints.algebra Y)
    (e : AreNaturallyEquivalentOver Y.proj (a ≫ pointOf Y) (b ≫ pointOf Y)) :
    AreNaturallyEquivalentOver (dgPoints.algebra Y) a b := by
  have := quasicategory_dgAlgebra k
  obtain ⟨H, H₀, H₁, hH, -⟩ := e.exists_invertibleTransformation
  have sq := isPullback_dgPoints Y
  have hw : H ≫ Y.proj = (fst _ _ ≫ a ≫ dgPoints.algebra Y) ≫ toAnimated k := by
    rw [hH]
    simp only [Category.assoc, pointOf, sq.w]
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (a ≫ dgPoints.algebra Y))
    (Q := Over.mk (dgPoints.algebra Y))
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq Y.property)
    (sq.lift H _ hw) (sq.hom_ext ?_ ?_) (sq.hom_ext ?_ ?_) (sq.lift_snd _ _ _)
  · rw [Category.assoc, sq.lift_fst, H₀]
  · rw [Category.assoc, sq.lift_snd]
    exact ι₀_fst_assoc _ _
  · rw [Category.assoc, sq.lift_fst, H₁]
  · rw [Category.assoc, sq.lift_snd]
    exact (ι₁_fst_assoc _ _).trans hab.symm

variable {S : Prestack k} {Φ : singleModuleFamilies k ⟶ S.points}

/-- **The tautological sheaf of the stack of single modules.**  Every sheaf is a pullback of it,
maps pull it back to one class exactly when they are equivalent over animated algebras, and a map
of the point pulling it back to the unit carries a point to the free module of rank one. -/
theorem exists_tautologicalSheaf (hΦ : InfinityCat.IsEquivalence Φ)
    (hΦp : Φ ≫ S.proj = familiesProj k ≫ toAnimated k) :
    ∃ T : (QCoh S : SSet.{u + 1}) _⦋0⦌,
      (∀ {Y : Prestack k} (c : SheafClasses Y),
        ∃ ψ : Y ⟶ S, pullbackClass ψ (sheafClass T) = c) ∧
      (∀ {Y : Prestack k} (ψ ψ' : Y ⟶ S),
        pullbackClass ψ (sheafClass T) = pullbackClass ψ' (sheafClass T) ↔
          AreNaturallyEquivalentOver S.proj (Hom.points ψ) (Hom.points ψ')) ∧
      ∃ τ : point k ⟶ S, pullbackClass τ (sheafClass T) = 1 ∧
        ∃ (g : (point k).points _⦋0⦌)
          (e : Edge (Φ.app _ (freePoint k)) ((Hom.points τ).app _ g)),
          InfinityCat.IsInvertibleEdge e := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  let p := familiesProj k
  have hp : SSet.leftFibrations p :=
    leftFibrations_markedFamiliesProj hq (singlePosition k) Δ[0]
  have := hp.innerFibration
  have := S.property.innerFibration
  have sq := isPullback_dgPoints S
  have ha : SSet.leftFibrations (dgPoints.algebra S) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq S.property
  have := ha.innerFibration
  let Φ' : singleModuleFamilies k ⟶ (dgPoints S : SSet.{u + 1}) := sq.lift Φ p hΦp
  have hΦ' : Φ' ≫ pointOf S = Φ := sq.lift_fst _ _ _
  have hΦ'p : Φ' ≫ dgPoints.algebra S = p := sq.lift_snd _ _ _
  obtain ⟨-, r, hr, h₁, h₂⟩ := InfinityCat.IsEquivalence.isEquivalenceOver
    (InfinityCat.IsEquivalence.of_comp_right (isEquivalence_pointOf S) (hΦ'.symm ▸ hΦ))
    (leftFibrations.isCoCartesianFibration hp) (leftFibrations.isCoCartesianFibration ha) hΦ'p
  have hcp := leftFibrations.isCoCartesianFibration hp
  have hca := leftFibrations.isCoCartesianFibration ha
  -- the map of a class, and its section
  have key : ∀ {Y : Prestack k} (h : (dgPoints Y : SSet.{u + 1}) ⟶ singleModuleFamilies k)
      (hh : h ≫ p = dgPoints.algebra Y), ∃ ψ : Y ⟶ S,
      AreNaturallyEquivalentOver S.proj (pointOf Y ≫ Hom.points ψ) (h ≫ Φ) ∧
        pullbackClass ψ (sheafClass (sectionSheaf r hr)) = sheafClass (sectionSheaf h hh) := by
    intro Y h hh
    let g : Over.mk (pointOf Y ≫ Y.proj) ⟶ Y.obj := Over.homMk (pointOf Y) rfl
    have hw : (h ≫ Φ) ≫ S.proj = pointOf Y ≫ Y.proj := by
      rw [Category.assoc, hΦp, ← Category.assoc, hh]
      exact (isPullback_dgPoints Y).w.symm
    obtain ⟨z, hz⟩ := (SSet.isLocalAlong_of_isEquivalence g (isEquivalence_pointOf Y)
      S.property).exists_comp_areNaturallyEquivalentOver S.property (Over.homMk (h ≫ Φ) hw)
    let ψ : Y ⟶ S := ObjectProperty.homMk z
    refine ⟨ψ, hz, ?_⟩
    rw [pullbackClass_sheafClass, underlyingPullback_sectionSheaf]
    refine sheafClass_sectionSheaf_eq ?_
    have e₁ : AreNaturallyEquivalentOver (dgPoints.algebra S) (dgPointsMap ψ) (h ≫ Φ') :=
      areNaturallyEquivalentOver_toDGPoints
        (by rw [Category.assoc, hΦ'p, hh, dgPointsMap_algebra]) (by
          rw [dgPointsMap_pointOf, Category.assoc h Φ' (pointOf S), hΦ']
          exact hz)
    refine CatTransfer.areNaturallyEquivalentOver_trans hcp
      (CatTransfer.areNaturallyEquivalentOver_comp_right r hr e₁) ?_
    rw [Category.assoc]
    exact CatTransfer.areNaturallyEquivalentOver_symm hcp
      ((Category.comp_id h) ▸ CatTransfer.areNaturallyEquivalentOver_comp_left h h₁)
  refine ⟨sectionSheaf r hr, ?_, ?_, ?_⟩
  · intro Y c
    obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
    obtain ⟨h, hh, rfl⟩ := exists_sectionSheaf_eq x
    obtain ⟨ψ, -, hψ⟩ := key h hh
    exact ⟨ψ, hψ⟩
  · intro Y ψ ψ'
    rw [pullbackClass_sheafClass, pullbackClass_sheafClass, underlyingPullback_sectionSheaf,
      underlyingPullback_sectionSheaf]
    constructor
    · intro e
      have e₁ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := dgPoints.algebra S) Φ' hΦ'p
        (areNaturallyEquivalentOver_of_sheafClass_eq e)
      have e₂ : AreNaturallyEquivalentOver (dgPoints.algebra S) (dgPointsMap ψ) (dgPointsMap ψ') :=
        have hid : ∀ φ : Y ⟶ S, AreNaturallyEquivalentOver (dgPoints.algebra S)
            ((dgPointsMap φ ≫ r) ≫ Φ') (dgPointsMap φ) := fun φ => by
          have e := CatTransfer.areNaturallyEquivalentOver_comp_left (dgPointsMap φ) h₂
          rw [Category.comp_id, ← Category.assoc] at e
          exact e
        CatTransfer.areNaturallyEquivalentOver_trans hca
          (CatTransfer.areNaturallyEquivalentOver_symm hca (hid ψ))
          (CatTransfer.areNaturallyEquivalentOver_trans hca e₁ (hid ψ'))
      obtain ⟨H, H₀, H₁, hH, -⟩ := e₂.exists_invertibleTransformation
      let g : Over.mk (pointOf Y ≫ Y.proj) ⟶ Y.obj := Over.homMk (pointOf Y) rfl
      refine (SSet.isLocalAlong_of_isEquivalence g (isEquivalence_pointOf Y)
        S.property).areNaturallyEquivalentOver S.property (f := ψ.hom) (f' := ψ'.hom) ?_
      refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (pointOf Y ≫ Y.proj))
        (Q := S.obj) S.property (H ≫ pointOf S) ?_ ?_ ?_
      · rw [← Category.assoc, H₀]
        exact dgPointsMap_pointOf ψ
      · rw [← Category.assoc, H₁]
        exact dgPointsMap_pointOf ψ'
      · rw [Category.assoc]
        refine (congrArg (H ≫ ·) (sq.w :)).trans ?_
        rw [← Category.assoc, hH, dgPointsMap_algebra, Category.assoc]
        exact congrArg (fst _ _ ≫ ·) (isPullback_dgPoints Y).w.symm
    · intro e
      refine sheafClass_sectionSheaf_eq (CatTransfer.areNaturallyEquivalentOver_comp_right r hr
        (areNaturallyEquivalentOver_toDGPoints
          (by rw [dgPointsMap_algebra, dgPointsMap_algebra]) ?_))
      rw [dgPointsMap_pointOf, dgPointsMap_pointOf]
      exact CatTransfer.areNaturallyEquivalentOver_comp_left _ e
  · obtain ⟨τ, hτ, hτc⟩ := key (dgPoints.algebra (point k) ≫ freeFamilies k PUnit.{u + 1})
      (by rw [Category.assoc, freeFamilies_proj, Category.comp_id])
    refine ⟨τ, hτc.trans ((congrArg sheafClass (sectionSheaf_freeFamilies _)).trans
      (sheafClass_structureSheaf _)), ?_⟩
    let R := dgVertex (resolvedObj k (CommAlgCat.of k k))
    let z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ := ⟨((toAnimated k).app _ R, R), rfl⟩
    obtain ⟨e, he⟩ := (CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration S.property) hτ).areNaturallyEquivalent.exists_edge z
    exact ⟨_, e, he⟩

end LanglandsSpectral.LineBundleMaps

end

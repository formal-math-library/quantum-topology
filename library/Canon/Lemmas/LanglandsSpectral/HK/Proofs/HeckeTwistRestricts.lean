import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.InfinityCat.LinearLeftAdjoint
import Canon.LanglandsStatement.Hecke.Twist
import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreSign
import Canon.Lemmas.InfinityCat.LeftExchange
import Canon.Lemmas.LanglandsSpectral.HK.CentrePullback
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.LeftAdjointClauses

/-!
# Push-forward along `h'` keeps the twists

The involution `-1` of the first root goes to that of the root of `L` along `h'`.  By naturality
and the uniqueness in the universal property of the unit, push-forward carries sheaves on which
the former acts by minus one to sheaves on which the latter does.

## Main results

* `LanglandsSpectral.leftAdjointRestricts_heckeGerbeTarget`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement DerivedGeometry SSet InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : CommRingCat.{u}} {W : ClassicalPrestack k}

/-- Negation of the first factor, as an element of the centre. -/
def prodNegCentre (L : StackLine W) (T : ClassicalPrestack k) :
    ((squareRootGerbe L).prod T).baseCenter :=
  ⟨{ app := prodNeg L T
     naturality := fun _ _ m => ClassicalPrestack.FiberProductPoint.Hom.ext
       ((gerbeNeg L).hom.naturality m.fst) ((Category.comp_id _).trans (Category.id_comp _).symm) },
    fun _ => W.p.map_id _⟩

theorem prodNegCentre_mul_self (L : StackLine W) (T : ClassicalPrestack k) :
    prodNegCentre L T * prodNegCentre L T = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => ClassicalPrestack.FiberProductPoint.Hom.ext
    ((gerbeNeg L).hom_inv_id_app P.fst) (Category.id_comp _)))

variable {X G : Over (Spec k)} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- Negation of the first root, as an element of the centre. -/
def negFstCentre : (heckeGerbe L ρ r g).baseCenter :=
  ⟨{ app := heckeGerbeNegFst L ρ r g
     naturality := fun _ _ m => ClassicalPrestack.FiberProductPoint.Hom.ext
       (ClassicalPrestack.FiberProductPoint.Hom.ext
         ((gerbeNeg (L.pullback (heckeSource X G ι))).hom.naturality m.fst.fst)
         ((Category.comp_id _).trans (Category.id_comp _).symm))
       ((Category.comp_id _).trans (Category.id_comp _).symm) },
    fun _ => (heckeStack X G ι).p.map_id _⟩

theorem negFstCentre_mul_self : negFstCentre L ρ r g * negFstCentre L ρ r g = 1 :=
  Subtype.ext (NatTrans.ext (funext fun P => ClassicalPrestack.FiberProductPoint.Hom.ext
    (ClassicalPrestack.FiberProductPoint.Hom.ext
      ((gerbeNeg (L.pullback (heckeSource X G ι))).hom_inv_id_app P.fst.fst)
      (Category.id_comp _)) (Category.id_comp _)))

section Restricts

variable {k : Type u} [Field k] [CharZero k] {A B : ClassicalPrestack k}

/-- Push-forward carries sheaves on which an involution is minus one to sheaves on which its
image is minus one. -/
theorem leftAdjointRestricts_of_negated {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (β : A.baseCenter) (γ : B.baseCenter) (hβ : β * β = 1) (hγ : γ * γ = 1)
    (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))
    (hU : Prestack.IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap F))
    (loops : Set ((Prestack.dgPoints A.deRham : SSet.{u + 1}) _⦋1⦌))
    (hloops : automorphismLoops β.1.app ⊆ loops) :
    LeftAdjointRestricts (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F))
      (Prestack.negatedSheaves A.deRham loops)
      (Prestack.negatedSheaves B.deRham (automorphismLoops γ.1.app)) := by
  have hA := Prestack.isStableCategory_qcoh A.deRham
  have hB := Prestack.isStableCategory_qcoh B.deRham
  have := hA.quasicategory
  have := hB.quasicategory
  refine ⟨hA.quasicategory, hB.quasicategory,
    hU.exists_adjunction_underlyingPullback hA.quasicategory hB.quasicategory, fun l adj => ?_⟩
  let _ := hoPreadditive hA
  let _ := hoPreadditive hB
  let Φ := (hoFunctor.map (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap F))).toFunctor
  have : Φ.Additive := additive_hoFunctor_map.{u} hB hA (Prestack.isCocomplete_qcoh B.deRham)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  refine InfinityCat.range_le_fullSubcomplex _ fun ⟨M, hM⟩ => ?_
  let N := l.hom.app _ M
  change ∀ e ∈ automorphismLoops γ.1.app, Prestack.IsNegatedBy B.deRham N e
  refine (ClassicalPrestack.hoCentre_app_eq_neg_iff B γ hγ N).1 ?_
  have hM' : edgeHoClass (MonoidAction.actEdge A.centreAction A.lift_basePoint_centreAction β M) =
      -𝟙 _ :=
    (ClassicalPrestack.hoCentre_app_eq_neg_iff A β hβ M).2 fun e he =>
      (vertex_mem_fullSubcomplex_iff M).1 hM e (hloops he)
  let η : (SSet.hoObj M : hoFunctor.obj (Prestack.QCoh A.deRham : SSet.{u + 1})) ⟶
      Φ.obj (SSet.hoObj N) :=
    adj.homotopyCategoryAdjunction.unit.app (Truncated.HomotopyCategory.mk M)
  have hη : Φ.IsUniversalArrowTo η :=
    adj.homotopyCategoryAdjunction.isUniversalArrowTo_unit (Truncated.HomotopyCategory.mk M)
  refine (hη _).1 ?_
  dsimp only
  rw [Φ.map_neg, Φ.map_id, Preadditive.comp_neg, Category.comp_id,
    hoFunctor_map_edgeHoClass _ _ _ (underlyingPullback_actEdge F β γ h N)]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  refine ((A.hoCentre β).naturality η).trans ?_
  exact (congrArg (· ≫ η) hM').trans (by simp)

variable {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] (L : StackLine (bunStack X G)) {H : ClassicalPrestack k}
  (ρ : StackLine H) (r : (heckeStack X G ι).toBasedCategory ⥤ᵇ H.toBasedCategory)
  {T : ClassicalPrestack k} (g : T.toBasedCategory ⥤ᵇ (pointsStack X ι).toBasedCategory)

/-- **Push-forward along `h'` carries twisted crystals to half-twisted ones**, once it is
universally left adjointable. -/
theorem leftAdjointRestricts_heckeGerbeTarget
    (φ : StackLine.Iso ((L.pullback (heckeSource X G ι)).tensor (ρ.pullback r))
      (L.pullback (heckeModified X G ι)))
    (hU : Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ))) :
    LeftAdjointRestricts
      (Prestack.underlyingPullback (ClassicalPrestack.deRhamMap (heckeGerbeTarget L ρ r g φ)))
      (heckeTwisted L ρ r g) (halfTwistedProd L T) :=
  leftAdjointRestricts_of_negated (negFstCentre L ρ r g) (prodNegCentre L T)
    (negFstCentre_mul_self L ρ r g) (prodNegCentre_mul_self L T)
    (heckeGerbeTarget_map_negFst L ρ r g φ) hU _ Set.subset_union_left

end Restricts

end LanglandsSpectral

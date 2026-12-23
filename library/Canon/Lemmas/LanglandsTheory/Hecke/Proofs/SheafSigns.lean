import Canon.Bridge.Proofs.DerivedGeometry.SupportedCoherentStable
import Canon.Lemmas.DerivedGeometry.QCohSigns
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourSums
import Canon.Lemmas.LanglandsTheory.Hecke.SectionsAction
import Canon.Lemmas.LanglandsTheory.Hecke.SignTransfer

/-!
# An involution of dg points that negates a sheaf is minus one on it

Let the nerve of a monoid move the dg points of a prestack over their algebras.  An element of
square one acts by minus one on a sheaf, in the monoidal homotopy category, exactly when its loop
at every dg point acts on the module there by negation.

## Main results

* `LanglandsTheory.Hecke.transHom_eq_neg_iff`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators InfinityFoundations DerivedGeometry LanglandsSpectral
open InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry.Prestack (qcohMonoidal)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k] (Y : Prestack k) {M : Type (u + 1)} [Monoid M]
  (G : (Prestack.dgPoints Y : SSet.{u + 1}) ⊗ nerve (SingleObj M) ⟶ Prestack.dgPoints Y)
  (hG : CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MonoidAction.basePoint M)) ≫ G = 𝟙 _)
  (hGa : G ≫ Prestack.dgPoints.algebra Y = fst _ _ ≫ Prestack.dgPoints.algebra Y)

/-- The loop of an element at a dg point. -/
abbrev pointLoop (m : M) (v : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌ :=
  G.app _ ((Prestack.dgPoints Y : SSet.{u + 1}).σ 0 v, (MonoidAction.elementEdge m).edge)

/-- The sheaves as sections. -/
abbrev qcohSections : (Prestack.QCoh Y : SSet.{u + 1}) ⟶
    sectionsOn (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) :=
  (Prestack.QCoh Y).ι

/-- Moved sheaves keep their pointed sets. -/
theorem range_qcohAction_le :
    SSet.Subcomplex.range (qcohSections Y ▷ nerve (SingleObj M) ≫
      sectionsAction (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa) ≤
      Prestack.QCoh Y := by
  refine InfinityCat.range_le_fibre (Prestack.qcohProj Y) _ _ ?_
  have h : sectionsAction (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa ≫
      coCartesianSectionsProj (moduleFamilyProj k)
          (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) =
        fst _ _ ≫ coCartesianSectionsProj (moduleFamilyProj k)
          (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1}) := by
    conv_lhs => rw [coCartesianSectionsProj, sectionsAction, SSet.Subcomplex.lift_ι_assoc]
    exact lift_snd _ _
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_)
  refine (whiskerRight_fst_assoc (qcohSections Y) _ _).trans ?_
  refine (congrArg (fst _ _ ≫ ·) (InfinityCat.fibre_ι_comp (Prestack.qcohProj Y) _)).trans ?_
  exact SSet.comp_const _ _

/-- The action on sheaves. -/
def qcohAction : (Prestack.QCoh Y : SSet.{u + 1}) ⊗ nerve (SingleObj M) ⟶ Prestack.QCoh Y :=
  SSet.Subcomplex.lift _ (range_qcohAction_le Y G hG hGa)

/-- The unit acts by the identity on sheaves. -/
theorem lift_basePoint_qcohAction :
    CartesianMonoidalCategory.lift (𝟙 (Prestack.QCoh Y : SSet.{u + 1}))
        (SSet.const (MonoidAction.basePoint M)) ≫ qcohAction Y G hG hGa = 𝟙 _ := by
  rw [← cancel_mono (Prestack.QCoh Y).ι, Category.assoc, Category.id_comp]
  refine (congrArg (_ ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
  change _ = qcohSections Y
  have h := congrArg (qcohSections Y ≫ ·)
    (lift_basePoint_sectionsAction (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa)
  have e : qcohSections Y ≫ CartesianMonoidalCategory.lift (𝟙 _)
        (SSet.const (MonoidAction.basePoint M)) =
      CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (MonoidAction.basePoint M)) ≫
        qcohSections Y ▷ nerve (SingleObj M) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [SSet.comp_const]
  refine Eq.trans ?_ (h.trans (Category.comp_id _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).symm.trans (Category.assoc _ _ _))

/-- The edge of an element at a sheaf. -/
abbrev qcohActEdge (m : M) (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) : Edge F F :=
  MonoidAction.actEdge (qcohAction Y G hG hGa) (lift_basePoint_qcohAction Y G hG hGa) m F

variable [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- The monoidal homotopy category sees the endomorphism of the sections. -/
theorem underlyingToColours_map_actEdge (m : M)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    (sheafToColours hm Y).map (edgeHoClass (qcohActEdge Y G hG hGa m F)) =
      transHom (P := sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra Y))
        (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa m)
        (sectionsIndex_map_centre _ _ G hG hGa m)
        ((sheafToColours hm Y).obj (SSet.hoObj F)) := by
  refine Subtype.ext ?_
  exact congrArg HomotopyCategory.homMk (Truncated.Edge.ext rfl)

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours

/-- **An element of square one acts by minus one on a sheaf exactly when its loops negate it.** -/
theorem transHom_eq_neg_iff {m : M} (hm2 : m * m = 1)
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    transHom (P := sectionsIndex (moduleFamilyProj k) (Prestack.dgPoints.algebra Y))
        (sectionsCentre (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa m)
        (sectionsIndex_map_centre _ _ G hG hGa m)
        ((sheafToColours hm Y).obj (SSet.hoObj F)) =
      negId (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
        ((sheafToColours hm Y).obj (SSet.hoObj F)) ↔
      ∀ v, Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Y).app _ v)
        ((Prestack.sectionMap Y F).app _ v)
        ((Prestack.sectionMap Y F).app _ (pointLoop Y G m v)) := by
  rw [← underlyingToColours_map_actEdge Y G hG hGa hm m F]
  have := additive_sheafToColours hm Y
  let T : Preadditive (hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1})) := preadditiveSheaves hm Y
  let t : (SSet.hoObj F : hoFunctor.obj (Prestack.QCoh Y : SSet.{u + 1})) ⟶ SSet.hoObj F :=
    edgeHoClass (qcohActEdge Y G hG hGa m F)
  have hneg : (sheafToColours hm Y).map (-𝟙 (SSet.hoObj F :
      hoFunctor.obj (underlyingSSet (qcohMonoidal hm Y)))) =
      negId (isOperatorCategory_homotopyIndex (qcohMonoidal hm Y))
        ((sheafToColours hm Y).obj (SSet.hoObj F)) := by
    rw [Functor.map_neg, CategoryTheory.Functor.map_id]
    rfl
  refine Iff.trans (b := t = -𝟙 _) ⟨fun h => ?_, fun h => ?_⟩ ?_
  · have : (sheafToColours hm Y).Faithful :=
      (isEquivalence_underlyingToColours (qcohMonoidal hm Y)).faithful
    exact (sheafToColours hm Y).map_injective (h.trans hneg.symm)
  · exact (congrArg (sheafToColours hm Y).map h).trans hneg
  let ev (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :=
    (hoFunctor.map (Prestack.underlyingEvaluation Y y)).toFunctor
  let _ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) : Preadditive (hoFunctor.obj
      (underlying (modProj ((Prestack.dgPoints.algebra Y).app _ y)) : SSet.{u + 1})) :=
    hoPreadditive isStableCategory_underlying_modProj
  have hadd (y) : (ev y).Additive := Prestack.additive_hoFunctor_map_underlyingEvaluation Y y
  have hy : ∀ y, Prestack.IsNegationEdge ((Prestack.dgPoints.algebra Y).app _ y)
        ((Prestack.sectionMap Y F).app _ y) ((Prestack.sectionMap Y F).app _ (pointLoop Y G m y)) ↔
      (ev y).map t = -𝟙 _ := by
    intro y
    refine Iff.trans ?_ (isNegationEdge_iff_eq_neg_id
      ((qcohActEdge Y G hG hGa m F).map (Prestack.underlyingEvaluation Y y)))
    have h₀ : ((Prestack.underlyingEvaluation Y y).app _ F).1.1 =
        (Prestack.sectionMap Y F).app _ y := by
      change F.1.1.1.app (op ⦋0⦌) (𝟙 _) ((Prestack.dgPoints Y : SSet.{u + 1}).map _ y) = _
      rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
      exact congrArg (fun g => F.1.1.1.app (op ⦋0⦌) g y)
        (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
    have h₁ : ((qcohActEdge Y G hG hGa m F).map
          (Prestack.underlyingEvaluation Y y)).edge.1.1 =
        (Prestack.sectionMap Y F).app _ (pointLoop Y G m y) :=
      eval_actEdge (moduleFamilyProj k) (Prestack.dgPoints.algebra Y) G hG hGa m F.1 y
    rw [← h₀, ← h₁]
  constructor
  · intro h y
    refine (hy y).2 ?_
    rw [show t = -𝟙 _ from h, Functor.map_neg, CategoryTheory.Functor.map_id]
  · intro h
    have ht : t ≫ t = 𝟙 _ := by
      let c := MonoidAction.toCatCenter (qcohAction Y G hG hGa)
        (lift_basePoint_qcohAction Y G hG hGa)
      have e : c m * c m = 1 := by rw [← map_mul, hm2, map_one]
      exact (CatCenter.mul_app _ _ _).symm.trans (congrArg (fun z : CatCenter _ => z.app _) e)
    exact eq_neg_id_of_detects_isIso ev
      (fun f hf => Prestack.isIso_of_forall_evaluation Y f hf) t ht (fun y => (hy y).1 (h y))
      fun y => StableSheaves.isIso_id_add_id _ _

end LanglandsTheory.Hecke

end

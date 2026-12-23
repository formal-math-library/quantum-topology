import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.LanglandsTheory.LevelFibre.Equivalence

/-!
# The fibre over a tuple of one colour and sections along a space

Over a tuple with one position the points over the tuple are those over its identity operation.
So the map from the coCartesian sections along a space `K` to the fibre of a family on
correspondences is restriction along a map to `K` followed by the equivalence of the sections over
the tuple with the fibre, and it is an equivalence when sections descend along the map to `K`.

## Main results

* `LanglandsTheory.LevelFibre.isIso_toIdentity`
* `LanglandsTheory.LevelFibre.isEquivalence_sectionsToFibre`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase vertexSections vertexFamily tupleFibre toLevel
  collapse)

noncomputable section

namespace LanglandsTheory.LevelFibre

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W K : SSet.{w}} {X : O}
  {r : Fin (π.obj X).card} (hr : ∀ s, s = r) (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)
  (p : E ⟶ B ⊗ NFin.{w}) (a : K ⟶ B)
  (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
    Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
  (hj : j ≫ a = pullback.snd _ _ ≫ β)

include hr

/-- The only part of the tuple of one colour. -/
theorem subOperation_eq (x y : SubOperation π (constChain X 0)) : x = y := by
  obtain ⟨f, l, t, h, h', s⟩ := x
  obtain ⟨f', l', t', g, g', s'⟩ := y
  obtain rfl := Subsingleton.elim (α := Fin 1) f f'
  obtain rfl := Subsingleton.elim (α := Fin 1) l l'
  obtain rfl := Subsingleton.elim (α := Fin 1) t t'
  obtain rfl := (hr s).trans (hr s').symm
  rfl

/-- **The points over the tuple of one colour are those over its identity.** -/
theorem isIso_toIdentity : IsIso (partPoints.toIdentity hr ω 0) := by
  let x₀ : SubOperation π (constChain X 0) := ⟨0, 0, 0, le_rfl, le_rfl, r⟩
  have hx : ∀ {Y : SSet.{w}} (f g : Y ⟶ nerve (SubOperation π (constChain X 0))), f = g :=
    fun f g => NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun _ =>
      CategoryTheory.Functor.ext (fun _ => subOperation_eq hr _ _) fun _ _ _ =>
        Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  let u : (Δ[0] : SSet.{w}) ⟶ nerve (SubOperation π (constChain X 0)) :=
    SSet.const (nerveEquiv.symm x₀)
  have hu : u ≫ nerveMap (SubOperation.toOperation (constChain X 0)) =
      SSet.const (nerveEquiv.symm (Operation.identity X r)) := by
    rw [SubOperation.toOperation_constChain hr]
    rfl
  refine ⟨pullback.lift (pullback.fst _ _ ≫ u) (pullback.snd _ _)
    (by rw [Category.assoc, hu, pullback.condition]),
    pullback.hom_ext (hx _ _) ?_,
    pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · rw [Category.assoc, pullback.lift_snd, partPoints.toIdentity, pullback.lift_snd,
      Category.id_comp]
  · rw [Category.assoc, partPoints.toIdentity, pullback.lift_snd, pullback.lift_snd,
      Category.id_comp]

include hj

/-- The map to `K` lies over the base and the pointed set with one point. -/
theorem toIdentity_comp_base :
    (partPoints.toIdentity hr ω 0 ≫ j) ≫ lift a (SSet.const (NFin.pt 1)) =
      vertexBase ω β (ComposableArrows.mk₀ X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, lift_fst, hj]
    rw [partPoints.toIdentity, pullback.lift_snd_assoc]
    exact (lift_fst _ _).symm
  · simp only [Category.assoc, lift_snd, SSet.comp_const]
    refine Eq.trans ?_ (lift_snd _ _).symm
    change _ = pullback.fst _ _ ≫ nerveMap (SubOperation.toFinPtd (constChain X 0))
    rw [SubOperation.toFinPtd_constChain hr]
    rfl

/-- Sections along `K` restrict to the sections over the tuple. -/
theorem exists_restrictToTuple :
    ∃ R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
        vertexSections ω β p (ComposableArrows.mk₀ X),
      partPoints ω (constantChain (ComposableArrows.mk₀ X) 0) ◁ R ≫
          vertexFamily ω β p (ComposableArrows.mk₀ X) =
        (partPoints.toIdentity hr ω 0 ≫ j) ▷ _ ≫
          MarkedPair.sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1) := by
  refine MarkedPair.exists_restrict _ ?_
  rw [show MarkedPair.baseAt (a ▷ NFin.{w}) (NFin.pt 1) = lift a (SSet.const (NFin.pt 1)) by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]]
  refine (toIdentity_comp_base hr ω β a j hj).trans ?_
  exact ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).symm

/-- The restriction followed by the map of the sections over the tuple is the map from the
sections along `K`. -/
theorem restrictToTuple_toFibre
    {R : (underlying (coCartesianSectionsProj p (a ▷ NFin.{w})) : SSet.{w}) ⟶
      vertexSections ω β p (ComposableArrows.mk₀ X)}
    (hR : partPoints ω (constantChain (ComposableArrows.mk₀ X) 0) ◁ R ≫
        vertexFamily ω β p (ComposableArrows.mk₀ X) =
      (partPoints.toIdentity hr ω 0 ≫ j) ▷ _ ≫
        MarkedPair.sectionFamily p (a ▷ NFin.{w}) (NFin.pt 1)) :
    R ≫ LanglandsSpectral.toFibre ω β p (ComposableArrows.mk₀ X) =
      correspondenceFamily.sectionsToFibre hr ω β p a j hj := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Subtype.ext (CorrespondenceSimplex.mk_congr ?_ _ _)
  change toLevel ω (ComposableArrows.mk₀ X) d.unop.len ≫
      _ ◁ SSet.yonedaEquiv.symm (R.app d x) ≫ vertexFamily ω β p (ComposableArrows.mk₀ X) =
    partPoints.toSpace hr ω j d.unop.len ≫ K ◁ SSet.yonedaEquiv.symm x ≫ sectionsEvaluation p a
  rw [show SSet.yonedaEquiv.symm (R.app d x) = SSet.yonedaEquiv.symm x ≫ R from
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]),
    MonoidalCategory.whiskerLeft_comp, Category.assoc, hR]
  refine (congrArg (toLevel ω (ComposableArrows.mk₀ X) d.unop.len ≫ ·) (whisker_exchange_assoc
    (partPoints.toIdentity hr ω 0 ≫ j) (SSet.yonedaEquiv.symm x) _)).trans
      ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg₂ (fun f g => f ≫ K ◁ SSet.yonedaEquiv.symm x ≫ g) ?_ rfl
  refine (lift_whiskerRight (collapse ω (ComposableArrows.mk₀ X) d.unop.len)
    (pullback.fst _ _ ≫ SubOperation.levelMap _) (partPoints.toIdentity hr ω 0 ≫ j)).trans ?_
  refine congrArg₂ lift ?_ rfl
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ j) (partPoints.restrict_toIdentity hr ω (⦋d.unop.len⦌.const ⦋0⦌ 0)))

/-- **The sections along `K` are equivalent to the fibre over the tuple of one colour**, when
sections descend along the map from the points over its identity to `K`. -/
theorem isEquivalence_sectionsToFibre [Quasicategory (B ⊗ NFin.{w})]
    [Quasicategory (tupleFibre ω β p (ComposableArrows.mk₀ X))] (hp : IsCoCartesianFibration p)
    (hd : MarkedPair.Descends p (lift a (SSet.const (NFin.pt 1))) j) :
    IsEquivalence (correspondenceFamily.sectionsToFibre hr ω β p a j hj) := by
  have := isIso_toIdentity hr ω
  obtain ⟨R, hR⟩ := exists_restrictToTuple hr ω β p a j hj
  rw [← restrictToTuple_toFibre hr ω β p a j hj hR]
  refine IsEquivalence.comp ?_ (isEquivalence_toFibre ω β p _ hp)
  refine (MarkedPair.Descends.iff_isEquivalence hp.1
    (v := lift a (SSet.const (NFin.pt 1))) ?_ ?_ hR).2
      (hd.comp (@MarkedPair.descends_of_isIso _ _ _ _ _ _ hp.1 (partPoints.toIdentity hr ω 0) this))
  · rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp]
  · exact ((lift_fst_assoc _ _ _).trans (Category.id_comp _)).trans
      (toIdentity_comp_base hr ω β a j hj).symm

end LanglandsTheory.LevelFibre

end

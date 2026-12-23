import Canon.InfinityCat.RestrictedFamily
import Canon.Lemmas.LanglandsTheory.Family.PositionRegions
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues

/-!
# Sections at the kept positions of a tuple

If for each kept position the points over its operation among kept colours are, over the base,
equivalent to the points over its whole operation, sections at the kept positions of a tuple
descend along the inclusion of the kept points.

See more: Lurie, *Higher algebra*, 2.1.1.

## Main definitions and results

* `LanglandsTheory.keptPointsAt`: the kept points at an operation.
* `LanglandsTheory.descends_keep`: descent.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (constantChain vertexBase operationPoints)
open LanglandsTheory.Sections (positionPart positionPoints toParts toParts_bijective
  const_positionPart_toOperation)

noncomputable section

namespace LanglandsTheory

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β')

/-- The points over an operation among kept colours as points with a kept operation. -/
def toKeptPoints (κ : KeptOperation ι) :
    operationPoints ω' ((KeptOperation.toKept ι).obj κ) ⟶
      pullback (nerveMap (KeptOperation.toKept ι)) ω' :=
  pullback.lift (pullback.fst _ _ ≫ SSet.const (nerveEquiv.symm κ)) (pullback.snd _ _) (by
    rw [Category.assoc]
    refine (pullback.fst _ _ ≫= (SSet.const_comp _ _).trans (congrArg SSet.const ?_)).trans
      pullback.condition
    exact ComposableArrows.ext₀ rfl)

/-- The kept points at an operation among the points at the whole operation. -/
def keptPointsAt (κ : KeptOperation ι) :
    operationPoints ω' ((KeptOperation.toKept ι).obj κ) ⟶
      operationPoints ω ((KeptOperation.toWhole ι).obj κ) :=
  pullback.lift (pullback.fst _ _) (toKeptPoints ι κ ≫ α) (by
    rw [Category.assoc, hω, toKeptPoints, pullback.lift_fst_assoc, Category.assoc]
    refine pullback.fst _ _ ≫= Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

variable (p : E ⟶ B ⊗ NFin.{w}) (σ₀ : ComposableArrows O 0)

/-- The kept operation at a kept position of a tuple. -/
abbrev keptOperationAt (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) : KeptOperation ι :=
  (SubOperation.toKeptOperation ι (constantChain σ₀ 0)).obj (positionPart (σ₀ ⋙ Φ) a)

/-- The kept positions of a tuple. -/
abbrev keptPosition (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) : Fin (π.obj (σ₀.obj 0)).card :=
  ι.toFun _ a

/-- The kept points at a position are those at the kept position. -/
theorem keptPointsAt_toParts (a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) :
    keptPointsAt ι α hω (keptOperationAt ι σ₀ a) ≫ toParts ω σ₀ (keptPosition ι σ₀ a) =
      toParts ω' (σ₀ ⋙ Φ) a ≫ partPoints.keep ι α hω (constantChain σ₀ 0) := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_fst _ _ _).trans
      ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (_ ≫= pullback.lift_fst _ _ _)).symm
    refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
    refine pullback.fst _ _ ≫= Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · refine (Category.assoc _ _ _).trans ((_ ≫= pullback.lift_snd _ _ _).trans
      ((pullback.lift_snd _ _ _).trans ?_))
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (_ ≫= pullback.lift_snd _ _ _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
    · refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (_ ≫= pullback.lift_fst _ _ _)).symm)
      refine Eq.trans ?_ ((pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)).symm
      refine pullback.fst _ _ ≫= Eq.trans ?_ (SSet.const_comp _ _).symm
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
    · exact (pullback.lift_snd _ _ _).trans ((Category.assoc _ _ _).trans
        ((_ ≫= pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _))).symm

include hβ in
/-- **Sections at the kept positions descend along the kept points**, when at each kept position
the kept points are equivalent over the base to all points. -/
theorem descends_keep [Quasicategory (B ⊗ NFin.{w})] (hp : InnerFibration p)
    (hκ : ∀ a, IsEquivalenceOver (operationPoints.base ω' β' _) (operationPoints.base ω β _)
      (keptPointsAt ι α hω (keptOperationAt ι σ₀ a))) :
    ∃ g : partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ⟶
        (positionRegion ω σ₀ (keptPosition ι σ₀) : SSet.{w}),
      g ≫ (positionRegion ω σ₀ (keptPosition ι σ₀)).ι =
          partPoints.keep ι α hω (constantChain σ₀ 0) ∧
        MarkedPair.Descends p ((positionRegion ω σ₀ (keptPosition ι σ₀)).ι ≫
          vertexBase ω β σ₀) g := by
  let R := positionRegion ω σ₀ (keptPosition ι σ₀)
  let k := partPoints.keep ι α hω (constantChain σ₀ 0)
  have hk : Subcomplex.range k ≤ R := by
    rintro d _ ⟨z, rfl⟩
    obtain ⟨⟨⟨a⟩, x⟩, rfl⟩ := (toParts_bijective ω' (σ₀ ⋙ Φ) d).2 z
    have e : k.app d ((toParts ω' (σ₀ ⋙ Φ) a).app d x) =
        ((toRegion ω σ₀ (keptPosition ι σ₀) a).app d
          ((keptPointsAt ι α hω (keptOperationAt ι σ₀ a)).app d x)).1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (keptPointsAt_toParts ι α hω σ₀ a) d) x).symm
    exact e ▸ ((toRegion ω σ₀ (keptPosition ι σ₀) a).app d _).2
  refine ⟨Subcomplex.lift k hk, Subcomplex.lift_ι _ _, ?_⟩
  let v : (R : SSet.{w}) ⟶ B := R.ι ≫ pullback.snd _ ω ≫ β
  let v' : partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ⟶ B := pullback.snd _ ω' ≫ β'
  have hbase : ∀ a : Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card,
      toParts ω' (σ₀ ⋙ Φ) a ≫ v' = operationPoints.base ω' β' _ := fun a =>
    pullback.lift_snd_assoc _ _ _ _
  rw [show R.ι ≫ vertexBase ω β σ₀ = v ≫ lift (𝟙 B) (SSet.const (NFin.pt 1)) from
    (R.ι ≫= vertexBase_eq ω β σ₀).trans (Category.assoc _ _ _).symm]
  refine descends_of_summands hp (ι := ULift.{w} (Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card))
    (fun a => toRegion ω σ₀ (keptPosition ι σ₀) a.down) (fun a => toParts ω' (σ₀ ⋙ Φ) a.down)
    (toRegion_bijective ω σ₀ (ι.strictMono _).injective) (toParts_bijective ω' (σ₀ ⋙ Φ))
    (v' := v') ?_ (gs := fun a => keptPointsAt ι α hω (keptOperationAt ι σ₀ a.down)) (fun a => ?_)
    (fun a => ?_) _
  · refine hom_ext_of_summands (fun a : ULift.{w} (Fin (π'.obj ((σ₀ ⋙ Φ).obj 0)).card) =>
      toParts ω' (σ₀ ⋙ Φ) a.down) (toParts_bijective ω' (σ₀ ⋙ Φ)) fun a => ?_
    refine (_ ≫= (Subcomplex.lift_ι_assoc _ _ _).trans ((pullback.lift_snd_assoc _ _ _ _).trans
      ((Category.assoc _ _ _).trans ?_)))
    exact (_ ≫= hβ).trans (pullback.lift_snd_assoc _ _ _ _)
  · refine (cancel_mono R.ι).1 ((Category.assoc _ _ _).trans ((_ ≫= toRegion_ι _ _ _ _).trans
      ((keptPointsAt_toParts ι α hω σ₀ a.down).trans
        ((_ ≫= Subcomplex.lift_ι k hk).symm.trans (Category.assoc _ _ _).symm))))
  · rw [hbase a.down, show toRegion ω σ₀ (keptPosition ι σ₀) a.down ≫ v =
      operationPoints.base ω β _ from (toRegion_ι_assoc _ _ _ _ _).trans
        (pullback.lift_snd_assoc _ _ _ _)]
    exact hκ a.down

end LanglandsTheory

end

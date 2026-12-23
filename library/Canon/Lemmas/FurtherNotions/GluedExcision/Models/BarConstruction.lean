import Canon.FactorizationHomology.IntervalAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.FurtherNotions.GluedExcision.CoconeExtension
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.GapLocalization
import Canon.Lemmas.SSet.CofilteredNerve

/-!
# The bar construction of an algebra on an interval

Let `T` be an algebra on `[-1, 1]`.  A colimit cocone under its values at the disc-like subsets that
contain both end points is the restriction of a colimit cocone on the opposite simplex category
along the count of gaps.  So a relative tensor product is a colimit over these subsets.

## Main results

* `FurtherNotions.GluedExcision.exists_bar_of_isColimitCocone`
* `FurtherNotions.GluedExcision.isColimitCocone_containsEnds_of_isRelativeTensorProduct`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet Simplicial Limits
open InfinityCat FactorizationHomology FactorizationHomology.Bridge CobordismGeneral.Localisation

namespace FurtherNotions.GluedExcision

/-- Constant diagrams on the disc-like subsets with both ends have constant colimits. -/
theorem isColimitCocone_const_endsDisc {E : SSet.{u + 1}} [Quasicategory E] (x : E _⦋0⦌) :
    IsColimitCocone (SSet.const x : nerve EndsDisc.{u} ⊗ Δ[1] ⟶ E) x := by
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  let o : DeltaN.{u + 1} 1 := DeltaN.of fun _ => ⦋0⦌
  have ho : IsTerminal o := IsTerminal.ofUniqueHom
    (fun _ _ => SimplexCategory.isTerminalZero.from _)
    fun _ _ => funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  have : IsCofiltered (DeltaN.{u + 1} 1)ᵒᵖ := IsCofiltered.of_isInitial _ (initialOpOfTerminal ho)
  have h := (isColimitCocone_whiskerRight_iff_of_isLocalizationAt isLocalizationAt_gapsMap.{u}
    (comp_const _ _)).2 (isColimitCocone_const_of_isContractible (K := NDelta.{u + 1} 1)
      isContractible_nerve_of_isCofiltered (nerveEquiv.symm (op o)) x)
  rwa [comp_const] at h

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {T : (IntervalOp.{u} (Set.Icc (-1 : ℝ) 1)).1 ⟶ V}

/-- An algebra on `[-1, 1]` inverts the inclusions that keep the gaps. -/
theorem isInvertibleEdge_of_isVertical (hT : IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) q T)
    {d : nerve EndsDisc.{u} ⟶ (underlying q : SSet.{u + 1})}
    (hd : d ≫ (underlying q).ι = nerveMap IntervalOp.Disc.containsEnds.ι ≫
      nerveMap (IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ T)
    {e : (nerve EndsDisc.{u}) _⦋1⦌} (he : IsVertical gapCount
      (endsData.obj (ComposableArrows.left e)) (endsData.obj (ComposableArrows.right e))) :
    (underlying q : SSet.{u + 1}).IsInvertibleEdge (d.app _ e) := by
  obtain ⟨U, U', a, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, h₁, h₂⟩ := he
  have hle : EndsDisc.data U ≤ EndsDisc.data U' := show ULift.up _ ≤ ULift.up _ from leOfHom h
  have hb : Function.Bijective (GapData.index hle) := by
    have : IsIso (gapCount.map h) := h₂ ▸ inferInstance
    obtain ⟨ψ, hψ, hψ'⟩ := this
    refine Function.bijective_iff_has_inverse.2
      ⟨(ψ.down.unop 0).toOrderHom, fun i => ?_, fun i => ?_⟩
    · exact congrArg (fun φ => (ULift.down φ).unop 0 i) hψ'
    · exact congrArg (fun φ => (ULift.down φ).unop 0 i) hψ
  have hU : ∀ W : EndsDisc.{u}, (EndsDisc.data W).outside = W.obj.down.1 := fun W =>
    congrArg (fun W : EndsDisc.{u} => W.obj.down.1) (GapData.toDisc_data W)
  have hiso := GapData.isIsotopyEquivalence_outside hle hb
  rw [hU, hU] at hiso
  have hin := hT.1.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hinv := (isInvertibleEdge_iff_edge _).1 (hT.2.2 _ _ hiso)
  have key := isCoCartesianEdge_of_isInvertibleEdge hin _ hinv
  refine (isInvertibleEdge_iff_edge _).1 (Straightening.isInvertibleEdge_fibre
    hT.1.isCoCartesianFibration (d.app _ (ComposableArrows.mk₁ a)) ?_)
  refine Eq.subst (motive := IsCoCartesianEdge q) ?_ key
  refine Eq.trans (congrArg (T.app (op ⦋1⦌)) ?_)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hd (op ⦋1⦌)) (ComposableArrows.mk₁ a)).symm
  exact (nerveMap_app_mk₁ (IntervalOp.Disc.containsEnds.ι ⋙ IntervalOp.Disc.single _) a).symm

/-- **The bar construction**: a colimit cocone over the disc-like subsets with both ends is the
restriction of one over the opposite simplex category. -/
theorem exists_bar_of_isColimitCocone (hT : IntervalOp.IsAlgebra (Set.Icc (-1 : ℝ) 1) q T)
    {h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1})}
    {x : (underlying q : SSet.{u + 1}) _⦋0⦌}
    (hh : ι₀ ≫ h ≫ (underlying q).ι =
      nerveMap (IntervalOp.Disc.single (Set.Icc (-1 : ℝ) 1)) ≫ T)
    (hcol : IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h) x) :
    ∃ (bar : NDelta.{u + 1} 1 ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
      (y : (underlying q : SSet.{u + 1}) _⦋0⦌), IsColimitCocone bar y ∧
        AreNaturallyEquivalent (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h)
          (IntervalOp.Disc.gapsMap ▷ Δ[1] ≫ bar) := by
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  obtain ⟨bar, hbar, heq⟩ := exists_isColimitCocone_of_isLocalizationAt isLocalizationAt_gapsMap
    isColimitCocone_const_endsDisc hcol fun e he => isInvertibleEdge_of_isVertical hT
      (by rw [ι₀_comp_assoc, Category.assoc, Category.assoc, hh]) he
  exact ⟨bar, x, hbar, heq⟩

/-- **A relative tensor product is a colimit** over the disc-like subsets with both ends. -/
theorem isColimitCocone_containsEnds_of_isRelativeTensorProduct
    {B : (IntervalOp.{u} Set.univ).1 ⟶ V}
    {c : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶ V}
    (hc : IsRelativeTensorProduct q B T c) :
    ∃ (h : nerve (IntervalOp.Disc.{u} (Set.Icc (-1 : ℝ) 1)) ⊗ Δ[1] ⟶
        (underlying q : SSet.{u + 1})) (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
      h ≫ (underlying q).ι = c ∧ ι₁ ≫ h = SSet.const x ∧
        IsColimitCocone (nerveMap IntervalOp.Disc.containsEnds.ι ▷ Δ[1] ≫ h) x := by
  obtain ⟨hpair, -, h, x, hh, hx, bar, y, hbar, heq⟩ := hc
  have := hpair.2.1.1.isCoCartesianFibration.1
  have : Quasicategory (underlying q : SSet.{u + 1}) := quasicategory_fibre q _
  have : Quasicategory (NDelta.{u + 1} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u + 1} 1)ᵒᵖ))
  refine ⟨h, x, hh, hx, isColimitCocone_of_areNaturallyEquivalent isColimitCocone_const_endsDisc
    (by rw [ι₁_comp_assoc, hx, comp_const])
    ((isColimitCocone_whiskerRight_iff_of_isLocalizationAt isLocalizationAt_gapsMap
      hbar.1).2 hbar) heq⟩

end FurtherNotions.GluedExcision

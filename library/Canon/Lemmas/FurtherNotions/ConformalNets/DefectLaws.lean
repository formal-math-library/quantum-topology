/-
Horizontal composition of defects is associative and does not depend on the chosen fusions, up to
natural isomorphism.
-/
import Canon.Lemmas.ConformalNet.Dual.FusionUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalMaps.Braided
import Canon.FieldTheoryResults.Dicategory.Data

/-!
# The laws of horizontal composition

Composition of defects is defined by chosen fusions.  Two choices give naturally isomorphic
functors, by the isomorphisms that match the images of the two defects in the fused ones.  The two
composites of three defects are naturally isomorphic.  All isomorphisms lie over the identities of
the outer nets.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_iso_compFunctor`: independence of the choice.
* `FieldTheoryResults.ConformalNets.Operations.exists_defectAssociator`: the associative law.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets.Operations

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open DefectObj (srcFunctor tgtFunctor)
open StrictPullback (lift π₁ π₂)

variable (O O' : Operations)

/-- **Composition of defects does not depend on the chosen fusions**: any two choices give naturally
isomorphic functors, and the isomorphism is the fusion of two identities. -/
theorem exists_iso_compFunctor : ∃ e : O.compFunctor ≅ O'.compFunctor, ∀ x,
    (IsEqToHom (srcFunctor.map (e.hom.app x)) ∧ IsEqToHom (tgtFunctor.map (e.hom.app x))) ∧
      ∀ I, (∀ a, (e.hom.app x).iso.hom I ((O.compFusion x.fst x.snd x.eq).left I a) =
          (O'.compFusion x.fst x.snd x.eq).left I a) ∧
        ∀ b, (e.hom.app x).iso.hom I ((O.compFusion x.fst x.snd x.eq).right I b) =
          (O'.compFusion x.fst x.snd x.eq).right I b := by
  choose κ hκ using fun x : DefectPairs => (existsUnique_fusedIso x.fst.tgt.isConformal
    (O.compFusion x.fst x.snd x.eq) (O'.compFusion x.fst x.snd x.eq) (DefectIsoOver.id _)
    (DefectIsoOver.id _)).exists
  let c (x : DefectPairs) : O.compFunctor.obj x ⟶ O'.compFunctor.obj x :=
    ⟨NetIso.id _, NetIso.id _, κ x⟩
  have (x : DefectPairs) : IsIso (c x) := IsGroupoid.all_isIso _
  refine ⟨NatIso.ofComponents (fun x => asIso (c x)) fun {x y} f => ?_,
    fun x => ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, hκ x⟩⟩
  have h := O.isFusedIso_compMap x.eq y.eq f.fst f.snd f.w
  have h' := O'.isFusedIso_compMap x.eq y.eq f.fst f.snd f.w
  refine DefectHom.ext rfl rfl fun I z => ?_
  have e : ((κ y).hom I).comp ((O.compMap x.eq y.eq f.fst f.snd f.w).iso.hom I) =
      ((O'.compMap x.eq y.eq f.fst f.snd f.w).iso.hom I).comp ((κ x).hom I) :=
    (O.compFusion x.fst x.snd x.eq).hom_ext
      (fun a => ((congrArg _ ((h I).1 a)).trans ((hκ y I).1 _)).trans
        ((congrArg _ ((hκ x I).1 a)).trans ((h' I).1 a)).symm)
      fun b => ((congrArg _ ((h I).2 b)).trans ((hκ y I).2 _)).trans
        ((congrArg _ ((hκ x I).2 b)).trans ((h' I).2 b)).symm
  exact congrArg (fun g : NormalStarAlgHom _ _ => g z) e

/-- The first two of three composable defects. -/
abbrev firstTwo : StrictPullback (π₂ tgtFunctor srcFunctor ⋙ tgtFunctor) srcFunctor ⥤
    DefectPairs :=
  π₁ _ _

/-- The last of three composable defects. -/
abbrev lastDefect : StrictPullback (π₂ tgtFunctor srcFunctor ⋙ tgtFunctor) srcFunctor ⥤
    DefectObj :=
  π₂ _ _

/-- **Horizontal composition of defects is associative.** -/
theorem exists_defectAssociator :
    ∃ (a : (firstTwo ⋙ O.compFunctor) ⋙ tgtFunctor = lastDefect ⋙ srcFunctor)
      (b : (firstTwo ⋙ π₂ tgtFunctor srcFunctor) ⋙ tgtFunctor = lastDefect ⋙ srcFunctor)
      (c : (firstTwo ⋙ π₁ tgtFunctor srcFunctor) ⋙ tgtFunctor =
        (lift _ lastDefect b ⋙ O.compFunctor) ⋙ srcFunctor)
      (e : lift _ lastDefect a ⋙ O.compFunctor ≅
        lift _ (lift _ lastDefect b ⋙ O.compFunctor) c ⋙ O.compFunctor),
      ∀ x, IsEqToHom (srcFunctor.map (e.hom.app x)) ∧
        IsEqToHom (tgtFunctor.map (e.hom.app x)) := by
  have b : (firstTwo ⋙ π₂ tgtFunctor srcFunctor) ⋙ tgtFunctor = lastDefect ⋙ srcFunctor :=
    StrictPullback.π₁_comp_eq
  have a : (firstTwo ⋙ O.compFunctor) ⋙ tgtFunctor = lastDefect ⋙ srcFunctor := b
  have c : (firstTwo ⋙ π₁ tgtFunctor srcFunctor) ⋙ tgtFunctor =
      (lift _ lastDefect b ⋙ O.compFunctor) ⋙ srcFunctor :=
    congrArg (firstTwo ⋙ ·) StrictPullback.π₁_comp_eq
  let L := lift (firstTwo ⋙ O.compFunctor) lastDefect a
  let N := lift (firstTwo ⋙ π₂ tgtFunctor srcFunctor) lastDefect b
  let M := lift (firstTwo ⋙ π₁ tgtFunctor srcFunctor) (N ⋙ O.compFunctor) c
  let e : L ⋙ O.compFunctor ≅ M ⋙ O.compFunctor :=
    NatIso.ofComponents (fun x => O.compAssocIso x.fst.fst x.fst.snd x.snd x.fst.eq x.eq)
      fun {x y} m => by
        exact O.compAssocIso_natural x.fst.eq x.eq y.fst.eq y.eq m.fst.fst m.fst.snd m.snd
          m.fst.w m.w
  refine ⟨a, b, c, e, fun x => ?_⟩
  obtain ⟨hs, ht⟩ := O.compAssocIso_boundary x.fst.fst x.fst.snd x.snd x.fst.eq x.eq
  exact ⟨⟨rfl, hs⟩, rfl, ht⟩

end FieldTheoryResults.ConformalNets.Operations

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Comp
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Moved

/-!
# Refinements between coloured surfaces

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.comp`: a refinement of a refinement refines.
* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.lift`: a homotopy of the map off a graph as one
  of the map off a refinement.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.exists_moved`: a graph with a moved map is
  refined by a refinement with a moved map.
-/

open Set CategoryTheory TensorCat
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightBordism.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {P'' P' P : UprightBordism M N}

/-- A refinement of a refinement is a refinement. -/
def comp (F' : P''.Refinement P') (F : P'.Refinement P) : P''.Refinement P where
  toDiffeomorph := F.toDiffeomorph.trans F'.toDiffeomorph
  isPreserving := F'.isPreserving.comp F.isPreserving
    (F'.toDiffeomorph.mdifferentiable (by simp)) (F.toDiffeomorph.mdifferentiable (by simp))
  place_eq m := (congrArg F'.toDiffeomorph (F.place_eq m)).trans (F'.place_eq m)
  refines := F'.refines.comp F.refines
  agree := UprightGraph.Refinement.Agree.comp (F' := F'.refines) F'.agree F.agree
  colouringIso := F'.colouringIso.comp F'.agree F.agree _ F.colouringIso
  compIso_colourIso i :=
    (congrArg (S.action.compIso _ (P''.colourIso i)) (UprightGraph.Refinement.arcIso_comp F'.agree
      F.agree _ F'.colouringIso.iso F.colouringIso.iso
      (UprightCobordism.arc_arcAt F'.refines F'.place_eq i)
      (UprightCobordism.arc_arcAt F.refines F.place_eq i))).trans
    ((S.action.compIso_assoc _ _ _ (UprightCobordism.between_mul_arcElem F'.refines F'.place_eq
      F'.agree i _ _) (UprightCobordism.between_mul_arcElem F.refines F.place_eq F.agree i _ _) _
        _).symm.trans ((congrArg (S.action.compIso _ · _) (F'.compIso_colourIso i)).trans
          (F.compIso_colourIso i)))

variable (F : P'.Refinement P)

/-- A point off the refinement as one off the graph. -/
def back : C(↥P'.graph.supportᶜ, ↥P.graph.supportᶜ) where
  toFun w := ⟨F.toDiffeomorph.symm w.1, fun h => w.2
    (F.toDiffeomorph.apply_symm_apply w.1 ▸ F.refines.mapsTo_support h)⟩
  continuous_toFun := (F.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem coe_back (w : ↥P'.graph.supportᶜ) : F.toDiffeomorph (F.back w).1 = w.1 :=
  F.toDiffeomorph.apply_symm_apply w.1

theorem back_eq {w' : ↥P'.graph.supportᶜ} {w : ↥P.graph.supportᶜ}
    (h : (w' : P'.space.W) = F.toDiffeomorph w) : F.back w' = w :=
  Subtype.ext (F.toDiffeomorph.injective ((F.coe_back w').trans h))

theorem exists_back_place {m : M.M ⊕ N.M} (h' : P'.place m ∈ P'.graph.supportᶜ) :
    ∃ h, F.back ⟨P'.place m, h'⟩ = ⟨P.place m, h⟩ := by
  have h : (F.back ⟨P'.place m, h'⟩).1 = P.place m :=
    F.toDiffeomorph.injective ((F.coe_back _).trans (F.place_eq m).symm)
  exact ⟨h ▸ (F.back ⟨P'.place m, h'⟩).2, Subtype.ext h⟩

variable {g : C(↥P.graph.supportᶜ, X)} (H : P.map.Homotopy g)

/-- A homotopy of the map off the graph as one of the map off the refinement. -/
def lift : P'.map.Homotopy (g.comp F.back) :=
  (H.compContinuousMap F.back).cast
    (ContinuousMap.ext fun w => (F.agree w (F.back w) (F.coe_back w).symm).symm) rfl

/-- The graph with a moved map is refined by the refinement with the map moved in the same way. -/
theorem exists_moved (hH hM hN) : ∃ hH' hM' hN', Nonempty
    ((P'.moved (F.lift H) hH' hM' hN').Refinement (P.moved H hH hM hN)) := by
  refine ⟨⟨fun p hp h' t => ?_, fun p hp h' t => ?_⟩, fun m h' => ?_, fun m h' => ?_,
    ⟨F.moved (F.lift H) H _ _ _ hH hM hN fun t w' w h => congrArg (fun w => H (t, w))
      (F.back_eq h)⟩⟩
  · obtain ⟨h, e⟩ := F.exists_back_place h'
    exact (congrArg (fun w => H (t, w)) e).trans (hH.1 p hp h t)
  · obtain ⟨h, e⟩ := F.exists_back_place h'
    exact (congrArg (fun w => H (t, w)) e).trans (hH.2 p hp h t)
  · obtain ⟨h, e⟩ := F.exists_back_place h'
    exact (congrArg g e).trans (hM m h)
  · obtain ⟨h, e⟩ := F.exists_back_place h'
    exact (congrArg g e).trans (hN m h)

end FurtherTheorems.GraphHQFT.UprightBordism.Refinement

end

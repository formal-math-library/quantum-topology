import Canon.Lemmas.Burnside.CubeEdgeClosed
import Canon.Lemmas.Links3.Proofs.LinkHomology.CubeRefinements
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.FunctorIso
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Subfunctor
import Canon.Published3.Burnside.RefinementRestriction

/-!
# Subfunctors and quotients of functors on the cube

Let `L` be a strictly unitary lax functor on the cube with values in the Burnside category and `P` a
family of subsets of its finite sets. Some proofs take the subfunctor and the quotient on the span
data of `L` (`Burnside.toCubeFunctor`), and the little boxes on chains of vertices
(`Burnside.SpatialRefinement.toCubeRefinement`). These are the official restrictions of `L` to `P`
and to its complement, with the same elements and the same little boxes, and the maps between the
wedges of spheres are the official ones.

## Main results

* `Published3.Links.Subfunctors.isStable_iff`: the families that define a subfunctor.
* `Published3.Links.Subfunctors.exists_iso_sub`, `Published3.Links.Subfunctors.exists_iso_quot`: the
  subfunctor and the quotient.
* `Published3.Links.Subfunctors.transport_sub`, `Published3.Links.Subfunctors.transport_quot`: their
  spatial refinements.
* `Published3.Links.Subfunctors.splitting_incl`, `Published3.Links.Subfunctors.splitting_proj`: the
  maps of the diagrams of spheres.
-/

open CategoryTheory Burnside
open Canon.LinkHomology (BurnsideCubeFunctor)
open Published3.BurnsideFunctor

namespace Published3.Links.Subfunctors

variable {n k : ℕ} {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  {P : ∀ v : Cube n, Set (L.obj ⟨v⟩).carrier}

/-- **Downward closed families.** The spans of `L` along the strict inequalities of the cube lead
from a family of subsets only into itself exactly when the family is downward closed. -/
theorem isStable_iff :
    (toCubeFunctor L).IsStable (fun v => P ⟨v⟩) ↔ IsDownwardClosed (elementsIn L P) := by
  rw [isDownwardClosed_elementsIn_iff]
  refine ⟨fun h x y f a ha => ?_, fun h u v huv a ha => h (cubeArrow huv.le) a ha⟩
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  rcases eq_or_lt_of_le (show y ≤ x from f.down.down) with e | hlt
  · obtain rfl : y = x := e
    exact Cube.source_eq_target_of_endo L ⟨y⟩ f a ▸ ha
  · exact h (h := hlt) a ha

/-- The span data of the subfunctor on a downward closed family. -/
def subIso (hP : IsDownwardClosed (elementsIn L P)) :
    BurnsideCubeFunctor.Iso (BurnsideCubeFunctor.sub (isStable_iff.2 hP))
      (toCubeFunctor (restriction L P hP.isIntervalClosed)) where
  obj _ := Equiv.refl _
  hom h := Equiv.subtypeEquivRight fun a =>
    ⟨fun ha => ⟨ha, isDownwardClosed_elementsIn_iff.1 hP (cubeArrow h.le) a ha⟩, And.left⟩
  src_hom _ _ := rfl
  tgt_hom _ _ := rfl
  comp_hom _ _ _ _ _ := rfl

/-- The span data of the quotient by a downward closed family. -/
def quotIso (hP : IsDownwardClosed (elementsIn L P)) :
    BurnsideCubeFunctor.Iso (BurnsideCubeFunctor.quot (isStable_iff.2 hP))
      (toCubeFunctor (restriction L (fun v => (P v)ᶜ) hP.isIntervalClosed_compl)) where
  obj _ := Equiv.refl _
  hom h := Equiv.subtypeEquivRight fun a => ⟨fun ha =>
    ⟨fun hs => ha (isDownwardClosed_elementsIn_iff.1 hP (cubeArrow h.le) a hs), ha⟩, And.right⟩
  src_hom _ _ := rfl
  tgt_hom _ _ := rfl
  comp_hom _ _ _ _ _ := rfl

/-- **Subfunctors.** The subfunctor on a downward closed family is the official restriction, with
the same elements. -/
theorem exists_iso_sub (hP : IsDownwardClosed (elementsIn L P)) :
    ∃ e : BurnsideCubeFunctor.Iso (BurnsideCubeFunctor.sub (isStable_iff.2 hP))
        (toCubeFunctor (restriction L P hP.isIntervalClosed)),
      (∀ v x, (e.obj v x).1 = x.1) ∧
        ∀ (u v : Fin n → Bool) (h : v < u) a, (e.hom h a).1 = a.1 :=
  ⟨subIso hP, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- **Quotients.** The quotient by a downward closed family is the official restriction to the
complement, with the same elements. -/
theorem exists_iso_quot (hP : IsDownwardClosed (elementsIn L P)) :
    ∃ e : BurnsideCubeFunctor.Iso (BurnsideCubeFunctor.quot (isStable_iff.2 hP))
        (toCubeFunctor (restriction L (fun v => (P v)ᶜ) hP.isIntervalClosed_compl)),
      (∀ v x, (e.obj v x).1 = x.1) ∧
        ∀ (u v : Fin n → Bool) (h : v < u) a, (e.hom h a).1 = a.1 :=
  ⟨quotIso hP, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- The boxes of the restriction of a refinement along a chain are its boxes along the chain. -/
theorem cubeBoxes_restriction (R : SpatialRefinement L k) (hP : IsIntervalClosed L P)
    {u w : Fin n → Bool} {m : ℕ} {c : Fin m → Fin n → Bool}
    (hc : Canon.LinkHomology.IsChainBetween u c w) (t : Fin m → unitInterval) :
    (refinementRestriction R hP).cubeBoxes hc t =
      restrictConfig (P ⟨u⟩) (P ⟨w⟩) (R.cubeBoxes hc t) :=
  (restrictConfig_relabel _ _ _ _ (restrict_castHom_val hP _) _).symm

/-- **Refinements of subfunctors.** The little boxes of the subfunctor are those of the official
restriction of the refinement. -/
theorem transport_sub (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P)) :
    (R.toCubeRefinement.sub (isStable_iff.2 hP)).transport (subIso hP) =
      (refinementRestriction R hP.isIntervalClosed).toCubeRefinement :=
  CubeRefinements.refinement_ext fun hc t => Canon.LinkHomology.BoxSpace.ext <| funext fun a =>
    (congrArg (fun e => boxOfConfig e a) (cubeBoxes_restriction R hP.isIntervalClosed hc t)).symm

/-- **Refinements of quotients.** The little boxes of the quotient are those of the official
restriction of the refinement to the complement. -/
theorem transport_quot (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P)) :
    (R.toCubeRefinement.quot (isStable_iff.2 hP)).transport (quotIso hP) =
      (refinementRestriction R hP.isIntervalClosed_compl).toCubeRefinement :=
  CubeRefinements.refinement_ext fun hc t => Canon.LinkHomology.BoxSpace.ext <| funext fun a =>
    (congrArg (fun e => boxOfConfig e a)
      (cubeBoxes_restriction R hP.isIntervalClosed_compl hc t)).symm

open BoxMap.Wedge (ofSphereWedge)

/-- **The inclusion of the diagram of a subfunctor** is the official one. -/
theorem splitting_incl (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P))
    (v : Fin n → Bool) (z : Canon.LinkHomology.SphereWedge k {x // x ∈ P ⟨v⟩}) :
    ofSphereWedge ((R.toCubeRefinement.splitting (isStable_iff.2 hP)).incl.app (some v) z) =
      (diagramInclusion R hP).toFun ⟨v⟩ (ofSphereWedge z) := by
  induction z using Quot.ind with
  | mk z => rcases z with ⟨x, p⟩ | ⟨⟩ <;> rfl

/-- **The projection onto the diagram of the quotient** is the official one. -/
theorem splitting_proj (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P))
    (v : Fin n → Bool) (z : Canon.LinkHomology.SphereWedge k (L.obj ⟨⟨v⟩⟩).carrier) :
    ofSphereWedge ((R.toCubeRefinement.splitting (isStable_iff.2 hP)).proj.app (some v) z) =
      (diagramProjection R hP).toFun ⟨v⟩ (ofSphereWedge z) := by
  classical
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | ⟨⟩
    · by_cases hx : x ∈ P ⟨v⟩
      · refine Eq.trans ?_ (wedgeCollapse_mk_of_notMem (Q := (P ⟨v⟩)ᶜ) (fun h => h hx) p).symm
        exact congrArg (fun o : Option {x // x ∉ P ⟨v⟩} => ofSphereWedge
          (o.elim Canon.LinkHomology.SphereWedge.base
            fun x => Canon.LinkHomology.SphereWedge.mk x p)) (dif_pos hx)
      · refine Eq.trans ?_ (wedgeCollapse_mk_of_mem (Q := (P ⟨v⟩)ᶜ) hx p).symm
        exact congrArg (fun o : Option {x // x ∉ P ⟨v⟩} => ofSphereWedge
          (o.elim Canon.LinkHomology.SphereWedge.base
            fun x => Canon.LinkHomology.SphereWedge.mk x p)) (dif_neg hx)
    · rfl

/-- The lift of the spheres of the quotient is their inclusion. -/
theorem splitting_sect (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P))
    (v : Fin n → Bool) (z : Canon.LinkHomology.SphereWedge k {x // x ∉ P ⟨v⟩}) :
    ofSphereWedge ((R.toCubeRefinement.splitting (isStable_iff.2 hP)).sect (some v) z) =
      BoxMap.Wedge.map Subtype.val (ofSphereWedge z) := by
  induction z using Quot.ind with
  | mk z => rcases z with ⟨x, p⟩ | ⟨⟩ <;> rfl

/-- The retraction onto the spheres of the subfunctor collapses the other spheres. -/
theorem splitting_retr (R : SpatialRefinement L k) (hP : IsDownwardClosed (elementsIn L P))
    (v : Fin n → Bool) (z : Canon.LinkHomology.SphereWedge k (L.obj ⟨⟨v⟩⟩).carrier) :
    ofSphereWedge ((R.toCubeRefinement.splitting (isStable_iff.2 hP)).retr (some v) z) =
      wedgeCollapse (P ⟨v⟩) (ofSphereWedge z) := by
  classical
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | ⟨⟩
    · by_cases hx : x ∈ P ⟨v⟩
      · refine Eq.trans ?_ (wedgeCollapse_mk_of_mem hx p).symm
        exact congrArg (fun o : Option {x // x ∈ P ⟨v⟩} => ofSphereWedge
          (o.elim Canon.LinkHomology.SphereWedge.base
            fun x => Canon.LinkHomology.SphereWedge.mk x p)) (dif_pos hx)
      · refine Eq.trans ?_ (wedgeCollapse_mk_of_notMem hx p).symm
        exact congrArg (fun o : Option {x // x ∈ P ⟨v⟩} => ofSphereWedge
          (o.elim Canon.LinkHomology.SphereWedge.base
            fun x => Canon.LinkHomology.SphereWedge.mk x p)) (dif_neg hx)
    · rfl

end Published3.Links.Subfunctors

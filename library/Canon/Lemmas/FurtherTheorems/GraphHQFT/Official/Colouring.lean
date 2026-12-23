/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ToFilling
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Graph

/-!
# Colourings of ribbon graphs as colourings of graphs with cut arcs

A colouring of a ribbon graph is given by colours and morphisms along one track of each stratum.
They also give a colouring of the upright graph with cut arcs.

## Main definitions

* `FurtherTheorems.GraphHQFT.IsTied.map`: the map off the graph.
* `FurtherTheorems.GraphHQFT.IsTied.colouring`: the colouring with given colours and morphisms along a
  system of tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT RibbonGraphB
open FurtherTheory.GraphHQFT FurtherTheory.GraphHQFT.MappedGraph
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.IsTied

open FieldTheoryResults.SurgeryHQFT (LiesAlong meridianLoop)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : MappedGraph X x} (h : IsTied P.graph)

/-- The map off the graph with cut arcs. -/
def map : C(↥h.toCutGraph.supportᶜ, X) :=
  P.map.comp ⟨_, (Homeomorph.setCongr (congrArg _ h.support_toCutGraph)).continuous⟩

theorem exists_map_eq {w : P.space.W} (w' : ↥P.graph.supportᶜ) (e : (w' : P.space.W) = w) :
    ∃ h' : w ∈ h.toCutGraph.supportᶜ, P.map w' = h.map ⟨w, h'⟩ := by
  subst e
  exact ⟨fun h' => w'.2 (h.support_toCutGraph.subset h'), rfl⟩

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {A : ∀ r, Path x (P.map (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (τ r).trans (.mk (startPath r)))
  {T : ∀ c, Path x (P.map (P.graph.copy (.inr c)))} (hT : ∀ c, .mk (T c) = σ c)

variable (φ) in
include hA in
/-- The degree of a strand along its track. -/
theorem exists_degree (r : h.toCutGraph.Strand) :
    ∃ (y : X) (p : Path (h.map (h.toCutGraph.strandBase r)) y) (l : Path y y),
      LiesAlong h.map (fun s => h.toCutGraph.thick r (1 / 2, 1 - s / 2, 1)) p ∧
      LiesAlong h.map (fun s => h.toCutGraph.thick r (meridianLoop s)) l ∧
      φ (FundamentalGroup.Concat.mk (((A (h.strandEquiv r)).trans
        ((p.trans l).trans p.symm)).trans (A (h.strandEquiv r)).symm)) =
          imageDegree φ (τ (h.strandEquiv r)) := by
  refine ⟨P.map (P.graph.copy (.inl (h.strandEquiv r))), (startPath (h.strandEquiv r)).symm,
    (P.graph.meridian (h.strandEquiv r)).map P.map.continuous, fun s => ?_, fun s => ?_, ?_⟩
  · refine h.exists_map_eq _ (congrArg (P.graph.arc (h.strandEquiv r)) ?_)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.endPlace]
    · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.endPlace, level]
      ring
  · exact h.exists_map_eq _ rfl
  · rw [imageDegree, ← quot_trans φ _ _ (.mk (startPath (h.strandEquiv r)))]
    exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
      (congrArg₂ Path.Homotopic.Quotient.trans (mk_trans_loop (hA (h.strandEquiv r)) _)
        (congrArg Path.Homotopic.Quotient.symm (hA (h.strandEquiv r))))

variable (φ) in
include hA hT in
/-- The element of a path from a coupon to a strand along the tracks. -/
theorem elem_eq (c : Fin P.graph.coupons) (r : h.toCutGraph.Strand)
    (p : Path (h.map (h.toCutGraph.couponBase c)) (h.map (h.toCutGraph.strandBase r)))
    {δ : Path.Homotopic.Quotient (P.map (P.graph.copy (.inr c)))
      (P.map (P.graph.copyPoint (.inl (h.strandEquiv r)) (RibbonGraph.endPlace true)))}
    (hp : .mk p = δ) :
    φ (FundamentalGroup.Concat.mk (((T c).trans p).trans (A (h.strandEquiv r)).symm)) =
      quot φ ((σ c).trans δ) ((τ (h.strandEquiv r)).trans (.mk (startPath (h.strandEquiv r)))) := by
  subst hp
  have key : ∀ {y z : X} {A : Path x y} {B : Path x z} {α : Path.Homotopic.Quotient x y}
      {β : Path.Homotopic.Quotient x z} (p : Path y z), .mk A = α → .mk B = β →
      Path.Homotopic.Quotient.mk ((A.trans p).trans B.symm) = (α.trans (.mk p)).trans β.symm := by
    rintro y z A B _ _ p rfl rfl
    rfl
  exact congrArg (fun q => φ (MulOpposite.op (FundamentalGroup.fromPath q)))
    (key p (hT c) (hA (h.strandEquiv r)))

/-- The place of the `i`-th arc on the top base of a coupon. -/
abbrev topPlace (c : Fin P.graph.coupons) (i : Fin (P.graph.legs c false).length) :
    Fin (P.graph.legs c true).length :=
  i.cast (h.length_eq c true)

theorem get_false (c : Fin P.graph.coupons) (i : Fin (P.graph.legs c false).length) :
    (P.graph.legs c false).get i = (h.strandEquiv (h.toCutGraph.strand ⟨c, i⟩ false), true) := by
  rw [h.strandEquiv_strand]
  exact h.get_slot false ⟨c, i⟩

theorem get_true (c : Fin P.graph.coupons) (i : Fin (P.graph.legs c false).length) :
    (P.graph.legs c true).get (h.topPlace c i) =
      (h.strandEquiv (h.toCutGraph.strand (h.toCutGraph.perm.symm ⟨c, i⟩) true), false) := by
  rw [h.strandEquiv_strand]
  refine (h.get_slot true ⟨c, i⟩).trans (congrArg (·, false) ?_)
  exact congrArg (h.slotArc true) (h.perm.apply_symm_apply ⟨c, i⟩).symm

variable (S φ τ σ) (U : Fin P.graph.arcs → C)

/-- The object of the bottom of a coupon is that of the row of its inputs. -/
def inputsIso (c : Fin P.graph.coupons) : systemObj φ S τ U (σ c) false ≅
    rowObj S (fun r => U (h.strandEquiv r))
      (List.ofFn fun i : Fin (P.graph.legs c false).length =>
        (quot φ (imageLeg (σ c) false i) (τ _), h.toCutGraph.strand ⟨c, i⟩ false)) :=
  rowIso S _ rfl fun i => eqToIso (by
    rw [(h.isUprightAt c).2.2 false i]
    exact congrArg (fun r => (S.action.F _).obj (U r)) (congrArg Prod.fst (h.get_false c i)))

/-- The object of the top of a coupon is that of the row of its outputs. -/
def outputsIso (c : Fin P.graph.coupons) : systemObj φ S τ U (σ c) true ≅
    rowObj S (fun r => U (h.strandEquiv r))
      (List.ofFn fun i : Fin (P.graph.legs c false).length =>
        (quot φ (imageLeg (σ c) true (h.topPlace c i)) (τ _),
          h.toCutGraph.strand (h.toCutGraph.perm.symm ⟨c, i⟩) true)) :=
  rowIso S _ (h.length_eq c true).symm fun i => eqToIso (by
    rw [(h.isUprightAt c).2.2 true i]
    exact congrArg (fun r => (S.action.F _).obj (U r))
      (congrArg Prod.fst (h.get_true c (i.cast (h.length_eq c true).symm))))

variable {S φ τ σ U} (hU : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r))
  (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)

/-- **The colouring of the graph with cut arcs** that has given colours and morphisms along a system
of tracks in the target. -/
def colouring : h.toCutGraph.Colouring S φ h.map where
  strandTrack r := A (h.strandEquiv r)
  couponTrack := T
  degree r := imageDegree φ (τ (h.strandEquiv r))
  degree_eq := h.exists_degree φ hA
  colour r := U (h.strandEquiv r)
  colour_mem r := hU (h.strandEquiv r)
  inElem c i := quot φ (imageLeg (σ c) false i) (τ _)
  inElem_eq c i := by
    obtain ⟨q, hq, he⟩ := exists_startPath (τ := τ) (σ := σ) φ c false i (h.get_false c i)
    have hc : ∀ s, q s = P.map (P.graph.copyPoint
        (.inl (h.strandEquiv (h.toCutGraph.strand ⟨c, i⟩ false))) (RibbonGraph.endPlace true)) :=
      fun s => by
        rw [hq, RibbonGraph.copyPath_eq]
        refine congrArg (fun a => P.map (P.graph.copyPoint _ a)) (Subtype.ext ?_)
        exact AffineMap.lineMap_same_apply _ _
    refine ⟨((P.graph.copyPath (.inr c) RibbonGraph.centre (RibbonGraph.legPlace i false)).map
      P.map.continuous).cast rfl ((hc 0).symm.trans q.source), fun s => ?_, ?_⟩
    · refine h.exists_map_eq _ (congrArg (P.graph.coupon c) ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace]
        ring
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace, level]
        ring
    · refine (h.elem_eq φ hA hT _ _ _ ?_).trans he
      exact (mk_trans_const _ q hc).symm
  outElem c i := quot φ (imageLeg (σ c) true (h.topPlace c i)) (τ _)
  outElem_eq c i := by
    obtain ⟨q, hq, he⟩ := exists_startPath (τ := τ) (σ := σ) φ c true (h.topPlace c i)
      (h.get_true c i)
    refine ⟨_, (P.graph.copyPath (.inr c) RibbonGraph.centre
      (RibbonGraph.legPlace (h.topPlace c i) true)).map P.map.continuous, q,
      fun s => ?_, fun s => ?_, ?_⟩
    · refine h.exists_map_eq _ (congrArg (P.graph.coupon c) ?_)
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace]
        have hl : (P.graph.legs c true).length = h.toCutGraph.size c := (h.length_eq c true).symm
        change (s : ℝ) * (FieldTheoryResults.SurgeryHQFT.portPlace (P.graph.legs c true).length (i : ℕ) 2⁻¹ -
          2⁻¹) + 2⁻¹ = _
        rw [hl]
        ring
      · simp [AffineMap.lineMap_apply, RibbonGraph.centre, RibbonGraph.legPlace, level]
        ring
    · obtain ⟨h', e⟩ := h.exists_map_eq (P.graph.copyPath (.inl _)
        (RibbonGraph.endPlace !true) (RibbonGraph.endPlace true) s) (congrArg (P.graph.arc _)
          (show _ = ((1 / 2 : ℝ), (s : ℝ), (1 : ℝ)) from Prod.ext (by
            simp [AffineMap.lineMap_apply, RibbonGraph.endPlace]) (Prod.ext (by
              simp [AffineMap.lineMap_apply, RibbonGraph.endPlace, level]) rfl)))
      exact ⟨h', (hq s).trans e⟩
    · refine (h.elem_eq φ hA hT _ _ _ ?_).trans he
      exact Path.Homotopic.Quotient.mk_trans _ _
  hom c := (h.inputsIso S φ τ σ U c).inv ≫ m c ≫ (h.outputsIso S φ τ σ U c).hom

end FurtherTheorems.GraphHQFT.IsTied

end

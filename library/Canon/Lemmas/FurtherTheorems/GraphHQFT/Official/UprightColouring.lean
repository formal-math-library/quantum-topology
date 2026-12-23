/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Colouring

/-!
# Colourings of ribbon graphs as colourings of upright graphs

A colouring of a ribbon graph is given by colours and morphisms along one track of each stratum.
If the coupons are upright, these give a colouring of the upright graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Colouring.ofSystem`: the colouring with given colours and
  morphisms along a system of tracks.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : MappedGraph X x} (h : ∀ c, IsUprightAt P.graph c)

/-- The map off the graph. -/
def ribbonMap : C(↥(ofRibbonGraph h).supportᶜ, X) :=
  P.map

/-- The class of paths, along the parallel copy, from the middle of an arc to its start. -/
def startClass (r : Fin P.graph.arcs) : Path.Homotopic.Quotient (P.map (P.graph.copy (.inl r)))
    (ribbonMap h ((ofRibbonGraph h).front r 1)) :=
  along ((ribbonMap h).comp ((ofRibbonGraph h).front r)) (s := unitHalf) (t := 1) rfl rfl

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}

/-- The degree of an arc does not depend on the point of the copy at which its track ends. -/
theorem degree_startClass (r : Fin P.graph.arcs) :
    degree (Γ := ofRibbonGraph h) (g := ribbonMap h) (r := r) φ ((τ r).trans (startClass h r)) =
      MappedGraph.imageDegree φ (τ r) := by
  have h₁ : (startClass h r).trans (along ((ribbonMap h).comp ((ofRibbonGraph h).front r))
      (s := 1) (t := unitHalf) rfl rfl) = .refl _ :=
    (along_trans (κ := (ribbonMap h).comp ((ofRibbonGraph h).front r)) _ _ _).trans
      (along_self _ _)
  have key : ∀ {y z : X} (τ : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z)
      (α : Path.Homotopic.Quotient z y) (μ : Path.Homotopic.Quotient y y), β.trans α = .refl _ →
      between φ (τ.trans β) ((α.trans μ).trans β) (τ.trans β) = quot φ (τ.trans μ) τ := by
    intro y z τ β α μ hβ
    rw [between, ← quot_trans φ (τ.trans μ) τ β]
    refine congrArg (quot φ · _) ?_
    rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc β,
      ← Path.Homotopic.Quotient.trans_assoc β, hβ, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_assoc]
  exact key _ _ _ _ h₁

/-- The paths from a coupon to the start of an arc in both languages. -/
theorem legPath_trans (top : Bool) (a : (ofRibbonGraph h).Slot) :
    ((Path.Homotopic.Quotient.mk
      (P.graph.legPath a.1 top (a.2.cast ((h a.1).length_eq top)))).map P.map).trans
        (startClass h (ribbonLeg h top a)) = (ofRibbonGraph h).legClass (ribbonMap h) top a := by
  set i := a.2.cast ((h a.1).length_eq top)
  have hi : level ((P.graph.legs a.1 top).get i).2 = level !top :=
    congrArg level (congrArg Prod.snd (get_ribbonLeg h top a))
  have hp : (RibbonGraph.legPlace i top).1.1 = (ofRibbonGraph h).port a :=
    congrArg (fun n => FieldTheoryResults.SurgeryHQFT.portPlace n a.2 (1 / 2)) ((h a.1).length_eq top).symm
  let α := (P.graph.copyPath (.inr a.1) RibbonGraph.centre (RibbonGraph.legPlace i top)).map
    P.map.continuous
  let β := ((P.graph.copyPath (.inl (ribbonLeg h top a))
    (RibbonGraph.endPlace ((P.graph.legs a.1 top).get i).2) RibbonGraph.centre).cast
      (P.graph.copyPoint_endPlace a.1 top i) rfl).map P.map.continuous
  have h₀ : (Path.Homotopic.Quotient.mk (P.graph.legPath a.1 top i)).map P.map =
      (Path.Homotopic.Quotient.mk α).trans (.mk β) :=
    congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ _)
  have hz : ribbonMap h ((ofRibbonGraph h).couponFront a.1
      ((ofRibbonGraph h).port a, unitLevel top)) =
        P.map (P.graph.copyPoint (.inr a.1) (RibbonGraph.legPlace i top)) :=
    congrArg P.map (Subtype.ext (congrArg (fun s : ℝ => P.graph.coupon a.1 (s, level top, 1))
      hp.symm))
  have hy : ribbonMap h ((ofRibbonGraph h).front (ribbonLeg h top a) (unitLevel !top)) =
      P.map (P.graph.copyPoint (.inr a.1) (RibbonGraph.legPlace i top)) :=
    (congrArg (ribbonMap h) ((ofRibbonGraph h).couponFront_port top a)).symm.trans hz
  have h₁ : Path.Homotopic.Quotient.mk α = along
      ((ribbonMap h).comp ((ofRibbonGraph h).couponFront a.1)) (s := (unitHalf, unitHalf))
        (t := ((ofRibbonGraph h).port a, unitLevel top)) rfl hz :=
    mk_eq_along _ _ _ ((straight _ _).prod (straight _ _)) fun u => congrArg P.map (Subtype.ext
      (congrArg (P.graph.coupon a.1) (Prod.ext ((AffineMap.fst_lineMap _ _ _).trans
        (congrArg (fun b => AffineMap.lineMap (1 / 2 : ℝ) b (u : ℝ)) hp))
          (Prod.ext (AffineMap.snd_lineMap _ _ _) rfl))))
  have h₂ : Path.Homotopic.Quotient.mk β = along
      ((ribbonMap h).comp ((ofRibbonGraph h).front (ribbonLeg h top a))) (s := unitLevel !top)
        (t := unitHalf) hy rfl :=
    mk_eq_along _ _ _ (straight _ _) fun u => congrArg P.map (Subtype.ext
      (congrArg (P.graph.arc (ribbonLeg h top a)) (Prod.ext ((AffineMap.fst_lineMap _ _ _).trans
        (AffineMap.lineMap_same_apply _ _)) (Prod.ext ((AffineMap.snd_lineMap _ _ _).trans
          (congrArg (fun b => AffineMap.lineMap b (1 / 2 : ℝ) (u : ℝ)) hi)) rfl))))
  rw [h₀, h₁, h₂]
  have h₃ := along_trans (κ := (ribbonMap h).comp ((ofRibbonGraph h).front (ribbonLeg h top a)))
    (s := unitLevel !top) (t := unitHalf) (r := 1) hy rfl rfl
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans
    ((congrArg (Path.Homotopic.Quotient.trans _) h₃).trans
      (along_trans_congr _ _ rfl _ _ _ _ _ _))

/-- The elements by which the tracks of a coupon and of its arcs differ. -/
theorem elem_startClass {c : Fin P.graph.coupons}
    (s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (P.graph.legs c false).length) :
    elem (Γ := ofRibbonGraph h) (g := ribbonMap h) (top := top) (a := ⟨c, i⟩) φ s
        ((τ _).trans (startClass h _)) =
      quot φ (MappedGraph.imageLeg s top (i.cast ((h c).length_eq top))) (τ _) := by
  have key : ∀ {y z w : X} (s : Path.Homotopic.Quotient x y) (l : Path.Homotopic.Quotient y z)
      (τ : Path.Homotopic.Quotient x z) (β : Path.Homotopic.Quotient z w),
      between φ s (l.trans β) (τ.trans β) = quot φ (s.trans l) τ := fun s l τ β => by
    rw [between, ← Path.Homotopic.Quotient.trans_assoc, quot_trans]
  exact (congrArg (fun δ => between φ s δ ((τ _).trans (startClass h _)))
    (legPath_trans h top ⟨c, i⟩).symm).trans (key _ _ _ _)

omit [Preadditive C] in
theorem signed_eq {e top : Bool} (he : e = !top) (Z : C) : signed (e != top) Z = Z := by
  subst he
  cases top <;> rfl

variable (φ S τ) in
/-- The object of a base of a coupon in both languages. -/
def systemBaseIso (U : Fin P.graph.arcs → C) {c : Fin P.graph.coupons}
    (s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool) :
    base (Γ := ofRibbonGraph h) (g := ribbonMap h) (c := c) φ S
        (fun r => (τ r).trans (startClass h r)) U s top ≅
      systemObj φ S τ U s top :=
  tensorIso (𝟭 C) ((h c).length_eq top) fun i => eqToIso <|
    (congrArg (fun a => (S.action.F a).obj _) (elem_startClass h s top i)).trans
      (signed_eq ((h c).2.2 top _) _).symm

variable {U : Fin P.graph.arcs → C}
  (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
  {s : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  (m : ∀ c, systemObj φ S τ U (s c) false ⟶ systemObj φ S τ U (s c) true)

/-- **The colouring with given colours and morphisms along a system of tracks.** -/
def Colouring.ofSystem : (ofRibbonGraph h).Colouring φ (ribbonMap h) S where
  track r := (τ r).trans (startClass h r)
  couponTrack := s
  colour := U
  colour_mem r := (degree_startClass h (φ := φ) (τ := τ) r).symm ▸ hU r
  hom c := (systemBaseIso S φ h τ U (s c) false).hom ≫ m c ≫
    (systemBaseIso S φ h τ U (s c) true).inv

end FurtherTheorems.GraphHQFT.UprightGraph

end

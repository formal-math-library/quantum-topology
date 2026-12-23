/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartUpright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Portion

/-!
# Parts of `G`-graphs as upright graphs in larger ones

A map carries a `G`-graph into a larger one, where its arcs may be shorter.  If all coupons are
upright, the upright graph lies in the larger one, and its colouring is that of the larger one.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphPart.toPortion`: the upright graph in the larger one.
* `FurtherTheorems.GraphHQFT.GraphPart.portionIso`: the isomorphism of the colourings.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphPart

open UprightGraph (ofRibbonGraph ribbonMap startClass)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {j : C(P.space.W, Q.space.W)} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : GGraph.IsPart P.rep Q.rep j arc coupon)

include F in
/-- The points of a shortened arc are on the arc, in the same half. -/
theorem exists_arc_eq (r : Fin P.graph.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    ∃ t ∈ Icc (0 : ℝ) 1, cmp t (1 / 2) = cmp p.2.1 (1 / 2) ∧
      Q.graph.arc (arc r) p = j (P.graph.arc r (p.1, t, p.2.2)) := by
  obtain ⟨t, ht, h, rfl | ⟨e, -, -, h₁, h₂⟩⟩ := F.2.2.1 r p hp
  · exact ⟨_, ht, rfl, h⟩
  · refine ⟨t, ht, ?_, h⟩
    rw [abs_lt] at h₁ h₂
    cases e <;> simp [level] at h₁ h₂
    · rw [(cmp_eq_lt_iff _ _).2 (by linarith), (cmp_eq_lt_iff _ _).2 (by linarith)]
    · rw [(cmp_eq_gt_iff _ _).2 (by linarith), (cmp_eq_gt_iff _ _).2 (by linarith)]

variable (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hj : Injective j)
  (ho : P.space.orientation.IsPreserving Q.space.orientation j)
  (h : ∀ c, IsUprightAt P.graph c) (h' : ∀ c, IsUprightAt Q.graph c)

/-- **A part of a `G`-graph as an upright graph in a larger one.** -/
def toPortion : (ofRibbonGraph h).Portion (ofRibbonGraph h') where
  map := j
  contMDiff_map := hc
  injective_map := hj
  isPreserving := ho
  coupon := coupon
  size_eq c := (length_eq F c false).symm
  map_coupon c _ hp := (F.2.1 c hp).symm
  arc := arc
  leg_eq top c i := leg_eq h h' F top c (i.cast (length_eq F c false).symm)
  exists_arc_eq r _ hp := exists_arc_eq F r hp

/-- The maps off both graphs agree. -/
theorem agree_toPortion : UprightGraph.Refinement.Agree (toPortion F hc hj ho h h').map
    (ribbonMap h') (ribbonMap h) :=
  fun w' w hw => F.2.2.2 w w' hw

/-- The paths from the start of the image of an arc to that of the arc. -/
theorem arcClass_toPortion {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r') :
    (toPortion F hc hj ho h h').arcClass (agree_toPortion F hc hj ho h h') (r := r) hr =
      arcClass h h' F hr.symm :=
  (toPortion F hc hj ho h h').arcClass_eq (agree_toPortion F hc hj ho h h') hr

section Elements

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element by which the tracks of an arc and of its image differ. -/
theorem quot_eq_arcElem_toPortion {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r')
    (τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r'))))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    quot φ τ' (τ.cast rfl (map_arc F hr.symm)) =
      (toPortion F hc hj ho h h').arcElem (agree_toPortion F hc hj ho h h') φ (r := r) hr
        (τ'.trans (startClass h' r')) (τ.trans (startClass h r)) :=
  (between_arcClass h h' F φ hr.symm τ' τ).symm.trans (congrArg (fun δ => between φ
    (τ'.trans (startClass h' r')) δ _) (arcClass_toPortion F hc hj ho h h' hr).symm)

/-- The element by which the tracks of a coupon and of its image differ. -/
theorem quot_eq_couponElem_toPortion {c : Fin P.graph.coupons}
    (s' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (coupon c)))))
    (s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) :
    quot φ s' (s.cast rfl (map_coupon F c)) =
      (toPortion F hc hj ho h h').couponElem (agree_toPortion F hc hj ho h h') φ (c := c) s' s := by
  have key : ∀ {y : X} (e : P.map (P.graph.copy (.inr c)) = y)
      (s' : Path.Homotopic.Quotient x y), quot φ s' (s.cast rfl e.symm) =
        between φ s' (along ((ribbonMap h).comp ((ofRibbonGraph h).couponFront c))
          (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf)) e rfl) s := by
    rintro _ rfl s'
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    exact congrArg (quot φ · s) ((congrArg (Path.Homotopic.Quotient.trans s')
      (along_self _ _)).trans (Path.Homotopic.Quotient.trans_refl _)).symm
  exact key (map_coupon F c).symm s'

end Elements

variable {F} {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {a : Colouring S φ P.toGGraph}
  {b : Colouring S φ Q.toGGraph} (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
  (hU' : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ' r)) (U' r))

/-- The isomorphisms for the arcs, for any name of the image. -/
theorem arcIso_toPortion {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} (hr : arc r = r') :
    (toPortion F hc hj ho h h').arcIso (agree_toPortion F hc hj ho h h')
        (ρ' := fun r' => (τ' r').trans (startClass h' r'))
        (ρ := fun r => (τ r).trans (startClass h r))
        (fun r => arcIso E f.toFrame f'.toFrame rfl
          (quot_eq_arcElem_toPortion F hc hj ho h h' φ rfl (τ' (arc r)) (τ r))) hr =
      arcIso E f.toFrame f'.toFrame hr.symm
        (quot_eq_arcElem_toPortion F hc hj ho h h' φ hr (τ' r') (τ r)) := by
  subst hr
  rfl

/-- **The colouring of a part is that of the larger graph**, in the language of upright graphs. -/
def portionIso : (toPortion F hc hj ho h h').ColouringIso (agree_toPortion F hc hj ho h h')
    (UprightGraph.Colouring.ofSystem h' hU' m') (UprightGraph.Colouring.ofSystem h hU m) where
  iso r := arcIso E f.toFrame f'.toFrame rfl
    (quot_eq_arcElem_toPortion F hc hj ho h h' φ rfl (τ' (arc r)) (τ r))
  hom_comp c := by
    have hB : ∀ top, (toPortion F hc hj ho h h').baseIso (agree_toPortion F hc hj ho h h')
        (ρ' := fun r' => (τ' r').trans (startClass h' r'))
        (ρ := fun r => (τ r).trans (startClass h r)) (fun r => arcIso E f.toFrame f'.toFrame rfl
          (quot_eq_arcElem_toPortion F hc hj ho h h' φ rfl (τ' (arc r)) (τ r))) (τ' := σ') (τ := σ)
            c top =
      uprightBaseIso h h' E f f' (fun top i => quot_eq_arcElem_toPortion F hc hj ho h h' φ
        ((toPortion F hc hj ho h h').arc_leg top c i) (τ' _) (τ _))
          (fun top i => ((toPortion F hc hj ho h h').elem_mul_arcElem
            (agree_toPortion F hc hj ho h h') φ top c i _ _ _ _).symm) top := fun top =>
      congrArg (tensorIso _ _) (funext fun i => congrArg (S.action.moveIso _)
        (arcIso_toPortion hc hj ho h h' E f f' _))
    have := hom_comp_upright h h' E f f'
      (quot_eq_couponElem_toPortion F hc hj ho h h' φ (σ' (coupon c)) (σ c))
      (fun top i => quot_eq_arcElem_toPortion F hc hj ho h h' φ
        ((toPortion F hc hj ho h h').arc_leg top c i) (τ' _) (τ _))
      (fun top i => ((toPortion F hc hj ho h h').elem_mul_arcElem
        (agree_toPortion F hc hj ho h h') φ top c i _ _ _ _).symm) hU hU'
    rw [← hB, ← hB] at this
    exact this

end FurtherTheorems.GraphHQFT.GraphPart

end

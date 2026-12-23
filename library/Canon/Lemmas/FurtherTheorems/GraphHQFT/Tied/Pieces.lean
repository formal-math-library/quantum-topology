/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Tied.Maps

/-!
# Graphs that consist of two parts, without coupons that carry no arcs

Composites and disjoint unions of coloured cobordisms consist of two parts.  Without the coupons
that carry no arcs they have only the base points in components with arcs.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.IsPart.tiedPoints_eq`: the base points.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Carries.tied`: the identifications of the ends.
-/

open Set RibbonGraphB
open FieldTheoryResults.SurgeryHQFT (box)
open scoped ContDiff Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- A bijection onto the coupons gives one onto the coupons with arcs. -/
theorem bijective_tied {A B : Type*} {f : A → Fin Γ.coupons} (hf : Function.Bijective f) {e : B → A}
    (he : Function.Injective e) (hr : ∀ a, ¬Γ.IsLone (f a) → a ∈ range e)
    {f' : B → Fin Γ.dropLone.coupons} (h : ∀ b, (Γ.tied (f' b) : Fin Γ.coupons) = f (e b)) :
    Function.Bijective f' := by
  refine ⟨fun a b hab => he (hf.1 ((h a).symm.trans (hab ▸ h b))), fun c => ?_⟩
  obtain ⟨a, ha⟩ := hf.2 (Γ.tied c)
  obtain ⟨b, rfl⟩ := hr a (ha ▸ (Γ.tied c).2)
  exact ⟨b, Γ.tied.injective (Subtype.ext ((h b).trans ha))⟩

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {P P' Q : GGraph X x} {g : P.mapClass.Rep}
  {g' : P'.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {j' : P'.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {arc' : Fin P'.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {coupon' : Fin P'.graph.coupons → Fin Q.graph.coupons}

namespace GGraph.IsPart

/-- The base points of a part that are in components with arcs. -/
private theorem mem_tiedPoints_iff (F : IsPart g h j arc coupon) (F' : IsPart g' h j' arc' coupon')
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hi : Function.Injective j)
    (ho : P.space.orientation.IsPreserving Q.space.orientation j)
    (hd : Disjoint (j '' (𝓡∂ (2 + 1)).interior P.space.W) (range j'))
    (ha : ∀ r, r ∈ range arc ∨ r ∈ range arc') {p : P.space.W} (hp : p ∈ P.points)
    (hq : j p ∈ Q.points) : j p ∈ Q.tiedPoints ↔ p ∈ P.tiedPoints := by
  have h₀ : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ box := by norm_num [box]
  have hb := (P.point_mem p hp).2.1
  have hc := (image_connectedComponent hj ho hb).1
  have key : ∀ r, Q.graph.arc (arc r) (1 / 2, 1 / 2, 0) ∈ connectedComponent (j p) ↔
      P.graph.arc r (1 / 2, 1 / 2, 0) ∈ connectedComponent p := fun r => by
    obtain ⟨t, ht, e⟩ := F.exists_arc_eq r
    rw [e, ← hc, hi.mem_set_image]
    exact P.graph.thick_mem_connectedComponent_iff (.inl r) ⟨by norm_num, ht, by norm_num⟩ h₀
  refine (and_iff_right hq).trans (Iff.trans ?_ (and_iff_right hp).symm)
  rw [RibbonGraph.nonempty_inter_dropLone_iff, RibbonGraph.nonempty_inter_dropLone_iff]
  refine ⟨fun ⟨r', hr⟩ => ?_, fun ⟨r, hr⟩ => ⟨_, (key r).2 hr⟩⟩
  obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ := ha r'
  · exact ⟨r, (key r).1 hr⟩
  · obtain ⟨t, -, e⟩ := F'.exists_arc_eq r
    refine (disjoint_left.1 hd (image_mono (fun y hy => ?_) (hc ▸ hr)) ⟨_, e.symm⟩).elim
    rw [← ModelWithCorners.compl_boundary]
    exact disjoint_left.1 hb hy

/-- **The base points in components with arcs** for a graph that consists of two parts. -/
theorem tiedPoints_eq (F : IsPart g h j arc coupon) (F' : IsPart g' h j' arc' coupon')
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hj' : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j')
    (hi : Function.Injective j) (hi' : Function.Injective j')
    (ho : P.space.orientation.IsPreserving Q.space.orientation j)
    (ho' : P'.space.orientation.IsPreserving Q.space.orientation j')
    (hd : Disjoint (j '' (𝓡∂ (2 + 1)).interior P.space.W) (range j'))
    (hd' : Disjoint (j' '' (𝓡∂ (2 + 1)).interior P'.space.W) (range j))
    (ha : ∀ r, r ∈ range arc ∨ r ∈ range arc') {p : Set Q.space.W}
    (hp : Q.points = j '' P.points ∪ j' '' P'.points ∪ p) :
    Q.tiedPoints = j '' P.tiedPoints ∪ j' '' P'.tiedPoints ∪ (p ∩ Q.tiedPoints) := by
  have h₀ : ∀ y ∈ P.points, j y ∈ Q.tiedPoints ↔ y ∈ P.tiedPoints := fun y hy =>
    F.mem_tiedPoints_iff F' hj hi ho hd ha hy (hp ▸ .inl (.inl ⟨y, hy, rfl⟩))
  have h₁ : ∀ y ∈ P'.points, j' y ∈ Q.tiedPoints ↔ y ∈ P'.tiedPoints := fun y hy =>
    F'.mem_tiedPoints_iff F hj' hi' ho' hd' (fun r => (ha r).symm) hy
      (hp ▸ .inl (.inr ⟨y, hy, rfl⟩))
  refine Set.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain (⟨y, hy', rfl⟩ | ⟨y, hy', rfl⟩) | hy' := hp ▸ hy.1
    exacts [.inl (.inl ⟨y, (h₀ y hy').1 hy, rfl⟩), .inl (.inr ⟨y, (h₁ y hy').1 hy, rfl⟩),
      .inr ⟨hy', hy⟩]
  · rintro ((⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) | hy)
    exacts [(h₀ y hy.1).2 hy, (h₁ y hy.1).2 hy, hy.2]

/-- A coupon of a part with an image that has arcs. -/
theorem exists_tied_eq (F : IsPart g h j arc coupon) {c : Fin P.graph.coupons}
    (hc : ¬Q.graph.IsLone (coupon c)) : ∃ c', (P.graph.tied c' : Fin P.graph.coupons) = c :=
  ⟨P.graph.tied.symm ⟨c, mt F.isLone_iff.2 hc⟩, by simp⟩

end GGraph.IsPart

open GGraph CategoryTheory MonoidalCategory TensorCat

/-- The identification of an end by the map of a part, without the coupons that carry no arcs. -/
theorem ColouredSurface.EndIso.Carries.tied {k : Type w} [Field k] {G : Type w'} [Group G]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] {S : BraidedGCrossed k G C} {T : PointedEilenbergMacLaneOne G X x}
    {M N : ColouredSurface S T.fundamentalGroupEquiv}
    {P Q : ColouredXGraph S T.fundamentalGroupEquiv} {o : Bool} {r : M.EndIso P o}
    {s : N.EndIso Q o} {U : Set N.M} {e : M.IsoOnto N U} {h : Q.mapClass.Rep}
    {j : P.space.W → Q.space.W} {F : P.Part Q h j} (hF : r.Carries s e j F.Keeps)
    {g' : P.tied.mapClass.Rep} {h' : Q.tied.mapClass.Rep} (K : Extends F.map g')
    (H : Extends h h')
    (hm : ∀ (w : ↥P.graph.dropLone.supportᶜ) (w' : ↥Q.graph.dropLone.supportᶜ),
      (w' : Q.space.W) = j w → h'.1.1 w' = g'.1.1 w) :
    r.tied.Carries s.tied e j (F.tied K H hm).Keeps :=
  ⟨hF.1, fun γ _ _ τ h τ' h' f ⟨hr, ha, hf⟩ => hF.2 γ (liftTrack τ)
    (.liftTrack (P := P.toXGraph) r.mem_boundary h) (liftTrack τ')
      (.liftTrack (P := Q.toXGraph) s.mem_boundary h') f
        ⟨hr, ha.lift K H (e' := .inl _) (e := .inl _), hf⟩⟩

end FurtherTheory.GraphHQFT

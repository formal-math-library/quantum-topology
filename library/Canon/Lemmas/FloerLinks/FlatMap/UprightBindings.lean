/-
Foams whose bindings stand upright over the vertices of the lower web.
-/
import Canon.Lemmas.FloerLinks.OneLine.Walls
import Canon.Lemmas.FloerLinks.TraceSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarFacets
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneWebs
import Canon.FoamCategories.Lasagna.MoveFoams

/-!
# Upright bindings

In some foams between webs, such as walls over a web with a piece of thickness one put in, the
bindings are exactly the upright lines over the vertices of the lower web.  If two such foams have
homeomorphic point sets, the homeomorphism fixing these lines and the two planes, their facets
correspond: away from the lines the facet of a point is locally constant.

## Main definitions

* `FloerLinks.FlatMap.HasUprightBindings`: the bindings stand over the vertices.
* `FloerLinks.FlatMap.IsRelHomeomorph`: a homeomorphism of two sets that fixes a third.
* `FloerLinks.FlatMap.imageFacet`: the facet of the images of the points of a triangle.
* `FloerLinks.FlatMap.SameShape.facetEquiv`: the bijection of facets.

## Main results

* `FloerLinks.FlatMap.SameShape.facetEquiv_facet`: partner facets contain partner points.
-/

open GlFoam GlFoam.Triangulation FoamCat Set Filter Topology

namespace FloerLinks.FlatMap

open Trace

variable {Γ Γ' : PlaneWeb} {W W' : FoamBetween Γ Γ'} {f g : Trace.Space → Trace.Space}

/-- The facets along the edge of a side. -/
def facetsAlong (W : FoamBetween Γ Γ') (s : W.toFoam.Side) : Set (Facet W.vertex) :=
  {F | ∃ x ∈ sidesAlong W.vertex s, W.toFoam.facet x.1 = F}

/-- The facets over the segments at a point of the lower web. -/
def facetsAt (W : FoamBetween Γ Γ') (p : ℝ × ℝ) : Set (Facet W.vertex) :=
  {F | ∃ e ∈ Γ.segmentsThrough p, W.toFoam.facet (W.bottomSide e).1 = F}

/-- The bindings are the upright lines over the vertices of the lower web, where the facets over
the segments there meet, and a facet that misses the lower web has thickness one. -/
structure HasUprightBindings (W : FoamBetween Γ Γ') : Prop where
  /-- A binding stands upright over a vertex. -/
  upright : ∀ s, IsBinding W.vertex s →
    (head W.vertex s).1 = (tail W.vertex s).1 ∧ Γ.IsVertex (tail W.vertex s).1
  /-- Over a vertex there is a binding of the facets over the segments there. -/
  column : ∀ p, Γ.IsVertex p → ∀ z ∈ Ioo (0 : ℝ) 1, (p, z) ∉ points W.vertex →
    ∃ s, ∃ θ ∈ Ioo (0 : ℝ) 1,
      tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) = (p, z) ∧
        IsBinding W.vertex s ∧ facetsAlong W s = facetsAt W p
  /-- A facet that misses the lower web has thickness one. -/
  thin : ∀ t, (∃ e, W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1) ∨
    W.thickness (W.toFoam.facet t) = 1

/-- A vertex of a web is a point with three segments. -/
theorem isVertex_iff (p : ℝ × ℝ) : Γ.IsVertex p ↔ (Γ.segmentsThrough p).card = 3 := by
  classical
  unfold PlaneWeb.IsVertex PlaneWeb.segmentsThrough
  exact Iff.of_eq (by congr)

/-- The points of a foam between webs lie in the slab. -/
theorem snd_mem_of_mem (W : FoamBetween Γ Γ') {x : Trace.Space} (hx : x ∈ foamSupport W) :
    x.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨t, ht⟩ := mem_iUnion.1 hx
  exact convexHull_min (t := {v : Trace.Space | v.2 ∈ Icc (0 : ℝ) 1})
    (range_subset_iff.2 fun i => W.mem_slab _ (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩))
    ((convex_Icc (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ (ℝ × ℝ) ℝ)) ht

/-- The points of a foam between webs form a closed set. -/
theorem isClosed_foamSupport (W : FoamBetween Γ Γ') : IsClosed (foamSupport W) :=
  isClosed_iUnion_of_finite fun t => isClosed_hull t

namespace HasUprightBindings

/-- A binding point lies over a vertex, inside the slab. -/
theorem of_isBindingPoint (H : HasUprightBindings W) {x : Trace.Space}
    (hx : IsBindingPoint W.vertex x) : Γ.IsVertex x.1 ∧ x.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨s, θ, hθ, rfl, hs⟩ := hx
  obtain ⟨h1, h2⟩ := H.upright s hs
  refine ⟨by simpa [h1] using h2, ?_⟩
  have hne : (tail W.vertex s).2 ≠ (head W.vertex s).2 := fun e =>
    Foam.tail_ne_head s (Prod.ext h1.symm e)
  have ha := W.mem_slab _ (Finset.mem_image.2 ⟨(s.1, s.2), Finset.mem_univ _, rfl⟩)
  have hb := W.mem_slab _ (Finset.mem_image.2 ⟨(s.1, s.2 + 1), Finset.mem_univ _, rfl⟩)
  change (tail W.vertex s).2 ∈ _ at ha
  change (head W.vertex s).2 ∈ _ at hb
  simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
  rcases lt_or_gt_of_ne hne with h | h <;> constructor <;>
    nlinarith [hθ.1, hθ.2, ha.1, ha.2, hb.1, hb.2]

/-- The facets along a binding are those over the segments at its point of the web. -/
theorem facetsAlong_eq (H : HasUprightBindings W) {s : W.toFoam.Side}
    (hs : IsBinding W.vertex s) : facetsAlong W s = facetsAt W (tail W.vertex s).1 := by
  have h := IsSpatial.of_isEmbedded W.embedded
  have hθ : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  set x := tail W.vertex s + (1 / 2 : ℝ) • (head W.vertex s - tail W.vertex s) with hx
  obtain ⟨hv, hz⟩ := H.of_isBindingPoint ⟨s, _, hθ, rfl, hs⟩
  obtain ⟨s₀, θ₀, hθ₀, he, -, hf⟩ := H.column x.1 hv x.2 hz (param_not_mem_points h s hθ)
  have hedge := edge_eq_of_param_eq h hθ₀ hθ (he.trans (rfl : (x.1, x.2) = x))
  rw [show (tail W.vertex s).1 = x.1 by simp [hx, (H.upright s hs).1], ← hf, facetsAlong,
    facetsAlong, Foam.sidesAlong_congr hedge]

/-- No inner point of a triangle lies over a vertex. -/
theorem not_isVertex_of_inner (H : HasUprightBindings W) {t : Fin W.numTriangles} {y : Trace.Space}
    (hy : y ∈ inner W.vertex t) : ¬ Γ.IsVertex y.1 := by
  intro hv
  have h := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨w, hw₀, hw, rfl⟩ := id hy
  have hz : (comb W.vertex t w).2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨⟨k, hk⟩, l, hl⟩ := OneLine.exists_height_mem (W := W) t
    have hb := fun m => W.mem_slab _ (Finset.mem_image.2 ⟨(t, m), Finset.mem_univ _, rfl⟩)
    simp only [comb, Fin.sum_univ_three, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
    have := hw₀ 0
    have := hw₀ 1
    have := hw₀ 2
    constructor
    · rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        nlinarith [(hb 0).1, (hb 1).1, (hb 2).1]
    · rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;>
        nlinarith [(hb 0).2, (hb 1).2, (hb 2).2]
  obtain ⟨s, θ, hθ, he, hs, -⟩ := H.column _ hv _ hz (h.inner_not_vertex hy)
  exact h.inner_not_binding hy ⟨s, θ, hθ, he, hs⟩

end HasUprightBindings

/-- The maps are inverse homeomorphisms of the sets `S` and `S'` and fix the points of `K`. -/
structure IsRelHomeomorph {X : Type*} [TopologicalSpace X] (K S S' : Set X) (f g : X → X) :
    Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn f S
  /-- The inverse is continuous. -/
  continuousOn' : ContinuousOn g S'
  /-- The map goes into the second set. -/
  mapsTo : MapsTo f S S'
  /-- The inverse goes into the first set. -/
  mapsTo' : MapsTo g S' S
  /-- Going forth and back. -/
  leftInvOn : LeftInvOn g f S
  /-- Going back and forth. -/
  rightInvOn : LeftInvOn f g S'
  /-- The map fixes the third set. -/
  fixes : EqOn f id (S ∩ K)
  /-- The inverse fixes the third set. -/
  fixes' : EqOn g id (S' ∩ K)

/-- The inverse of a relative homeomorphism. -/
theorem IsRelHomeomorph.symm {X : Type*} [TopologicalSpace X] {K S S' : Set X} {f g : X → X}
    (h : IsRelHomeomorph K S S' f g) : IsRelHomeomorph K S' S g f :=
  ⟨h.continuousOn', h.continuousOn, h.mapsTo', h.mapsTo, h.rightInvOn, h.leftInvOn, h.fixes',
    h.fixes⟩

/-- The lines over the vertices of a web and the two planes. -/
def fixedPoints (Γ : PlaneWeb) : Set Trace.Space :=
  {x | Γ.IsVertex x.1 ∨ x.2 = 0 ∨ x.2 = 1}

/-- Two foams with upright bindings and a homeomorphism of their points that fixes the lines over
the vertices and the planes. -/
structure SameShape (W W' : FoamBetween Γ Γ') (f g : Trace.Space → Trace.Space) : Prop where
  /-- The first has upright bindings. -/
  left : HasUprightBindings W
  /-- The second has upright bindings. -/
  right : HasUprightBindings W'
  /-- The point sets are homeomorphic. -/
  rel : IsRelHomeomorph (fixedPoints Γ) (foamSupport W) (foamSupport W') f g

/-- A point off the lines whose facets in both foams are locally constant. -/
structure IsGood (W W' : FoamBetween Γ Γ') (f : Trace.Space → Trace.Space) (x : Trace.Space) : Prop where
  /-- It is a point of the foam. -/
  mem : x ∈ foamSupport W
  /-- It is over no vertex of the web. -/
  fst : ¬ Γ.IsVertex x.1
  /-- It is no vertex. -/
  notMem : x ∉ points W.vertex
  /-- Its image is no vertex. -/
  notMem' : f x ∉ points W'.vertex

namespace SameShape

variable (h : SameShape W W' f g)
include h

theorem symm : SameShape W' W g f :=
  ⟨h.right, h.left, h.rel.symm⟩

/-- A point over no vertex goes to one. -/
theorem not_isVertex_image {x : Trace.Space} (hx : x ∈ foamSupport W) (hv : ¬ Γ.IsVertex x.1) :
    ¬ Γ.IsVertex (f x).1 := fun hv' => by
  have := h.rel.fixes' ⟨h.rel.mapsTo hx, Or.inl hv'⟩
  rw [h.rel.leftInvOn hx, id_eq] at this
  exact hv (this ▸ hv')

/-- Good points go to good points. -/
theorem isGood_image {x : Trace.Space} (hx : IsGood W W' f x) : IsGood W' W g (f x) :=
  ⟨h.rel.mapsTo hx.mem, h.not_isVertex_image hx.mem hx.fst, hx.notMem',
    (h.rel.leftInvOn hx.mem).symm ▸ hx.notMem⟩

/-- The triangles at the image of a good point lie in one facet. -/
theorem facet_eq_image {x : Trace.Space} (hx : IsGood W W' f x) {t₁ t₂ : Fin W'.numTriangles}
    (h₁ : f x ∈ convexHull ℝ (range (W'.vertex t₁)))
    (h₂ : f x ∈ convexHull ℝ (range (W'.vertex t₂))) :
    W'.toFoam.facet t₁ = W'.toFoam.facet t₂ :=
  facet_eq_at (IsSpatial.of_isEmbedded W'.embedded) hx.notMem'
    (fun hb => h.not_isVertex_image hx.mem hx.fst (h.right.of_isBindingPoint hb).1) h₁ h₂

/-- Near a point the triangles at the images pass through its image. -/
theorem eventually_image {x : Trace.Space} (hx : x ∈ foamSupport W) :
    ∀ᶠ y in 𝓝[foamSupport W] x, ∀ t', f y ∈ convexHull ℝ (range (W'.vertex t')) →
      f x ∈ convexHull ℝ (range (W'.vertex t')) :=
  (h.rel.continuousOn x hx).eventually (eventually_mem_hull (V := W'.vertex) (f x))

omit h in
open Classical in
/-- The finitely many points at which a triangulation is not locally one facet. -/
noncomputable def exceptional (W W' : FoamBetween Γ Γ') (g : Trace.Space → Trace.Space) : Finset Trace.Space :=
  points W.vertex ∪ (points W'.vertex).image g ∪
    (Γ.points ×ˢ ({0, 1} : Finset ℝ))

/-- Other points off the lines inside the slab are good. -/
theorem isGood_of_notMem {x : Trace.Space} (hx : x ∈ foamSupport W)
    (hv : x.2 ∈ Ioo (0 : ℝ) 1 → ¬ Γ.IsVertex x.1) (he : x ∉ exceptional W W' g) :
    IsGood W W' f x := by
  classical
  simp only [exceptional, Finset.mem_union, Finset.mem_image, Finset.mem_product, not_or,
    not_exists, not_and] at he
  refine ⟨hx, fun hvx => ?_, he.1.1, fun hm => he.1.2 (f x) hm (h.rel.leftInvOn hx)⟩
  obtain ⟨hz₀, hz₁⟩ := snd_mem_of_mem W hx
  rcases hz₀.eq_or_lt with e | hz₀
  swap
  rcases hz₁.eq_or_lt with e | hz₁
  swap
  · exact hv ⟨hz₀, hz₁⟩ hvx
  all_goals
    refine he.2 ?_ (by simp [e])
    obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [(isVertex_iff x.1).1 hvx]; norm_num :
      0 < (Γ.segmentsThrough x.1).card)
    simpa [PlaneWeb.points] using (PlaneWeb.mem_segmentsThrough.1 ha).imp
      (fun e => ⟨a, e⟩) fun e => ⟨a, e⟩

/-- Inner points outside the exceptional ones are good. -/
theorem isGood_of_inner {t : Fin W.numTriangles} {y : Trace.Space} (hy : y ∈ inner W.vertex t)
    (he : y ∉ exceptional W W' g) : IsGood W W' f y :=
  h.isGood_of_notMem (mem_iUnion.2 ⟨t, inner_subset_hull t hy⟩)
    (fun _ => h.left.not_isVertex_of_inner hy) he

/-- Every triangle has good inner points. -/
theorem exists_isGood (t : Fin W.numTriangles) : ∃ y ∈ inner W.vertex t, IsGood W W' f y := by
  obtain ⟨y, hy, he⟩ := (inner_infinite (IsSpatial.of_isEmbedded W.embedded) t).exists_notMem_finset
    (exceptional W W' g)
  exact ⟨y, hy, h.isGood_of_inner hy he⟩

/-- Good inner points of one triangle have images in one facet. -/
theorem facet_eq_of_inner {t : Fin W.numTriangles} {y₁ y₂ : Trace.Space} (hy₁ : y₁ ∈ inner W.vertex t)
    (hy₂ : y₂ ∈ inner W.vertex t) (g₁ : IsGood W W' f y₁) (g₂ : IsGood W W' f y₂)
    {t₁ t₂ : Fin W'.numTriangles} (h₁ : f y₁ ∈ convexHull ℝ (range (W'.vertex t₁)))
    (h₂ : f y₂ ∈ convexHull ℝ (range (W'.vertex t₂))) :
    W'.toFoam.facet t₁ = W'.toFoam.facet t₂ := by
  classical
  rcases eq_or_ne y₁ y₂ with rfl | hne
  · exact h.facet_eq_image g₁ h₁ h₂
  have hW := IsSpatial.of_isEmbedded W.embedded
  have hconv : Convex ℝ (inner W.vertex t) := by
    rintro _ ⟨u, hu, hu₁, rfl⟩ _ ⟨v, hv, hv₁, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, fun k => ?_, ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha'
      · rw [zero_add] at hab; simp [hab, hv k]
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hu k)) (mul_nonneg hb (hv k).le)
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hu₁, hv₁, hab]
    · simp [comb, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
  -- along a segment free of exceptional points the facet is constant
  have seg : ∀ a b : Trace.Space, (∀ z ∈ segment ℝ a b, z ∈ inner W.vertex t ∧ IsGood W W' f z) →
      ∀ {ta tb : Fin W'.numTriangles}, f a ∈ convexHull ℝ (range (W'.vertex ta)) →
        f b ∈ convexHull ℝ (range (W'.vertex tb)) →
          W'.toFoam.facet ta = W'.toFoam.facet tb := by
    intro a b hz ta tb hta htb
    let Q : segment ℝ a b → Prop := fun z =>
      ∀ t', f z ∈ convexHull ℝ (range (W'.vertex t')) → W'.toFoam.facet t' = W'.toFoam.facet ta
    have hsub : segment ℝ a b ⊆ foamSupport W := fun z hm =>
      mem_iUnion.2 ⟨t, inner_subset_hull t (hz z hm).1⟩
    have hloc : IsLocallyConstant Q := IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => by
      have hin : Tendsto (Subtype.val : segment ℝ a b → Trace.Space) (𝓝 z)
          (𝓝[foamSupport W] (z : Trace.Space)) :=
        tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun w => hsub w.2⟩
      filter_upwards [hin.eventually (h.eventually_image (hsub z.2))] with w hw
      obtain ⟨tw, htw⟩ := mem_iUnion.1 (h.rel.mapsTo (hsub w.2))
      refine propext ⟨fun hQ t' ht' => ?_, fun hQ t' ht' => hQ t' (hw t' ht')⟩
      exact (h.facet_eq_image (hz z z.2).2 ht' (hw tw htw)).trans (hQ tw htw)
    have : PreconnectedSpace (segment ℝ a b) :=
      Subtype.preconnectedSpace (convex_segment a b).isPreconnected
    have hQ : Q ⟨b, right_mem_segment ℝ _ _⟩ := by
      rw [hloc.apply_eq_of_preconnectedSpace _ ⟨a, left_mem_segment ℝ _ _⟩]
      exact fun t' ht' => h.facet_eq_image (hz a (left_mem_segment ℝ _ _)).2 ht' hta
    exact (hQ tb htb).symm
  -- a corner from which both points are seen past the exceptional ones
  obtain ⟨m, hm, hgood⟩ : ∃ m ∈ inner W.vertex t, ∀ z ∈ segment ℝ y₁ m ∪ segment ℝ y₂ m,
      IsGood W W' f z := by
    obtain ⟨d, hd, hpar⟩ : ∃ d, (∃ a b : ℝ, d = a • (W.vertex t 1 - W.vertex t 0) +
        b • (W.vertex t 2 - W.vertex t 0)) ∧
        ∀ p q : ℝ, p • (y₂ - y₁) + q • d = 0 → q = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨p, q, e₁, hq⟩ := hno _ ⟨1, 0, rfl⟩
      obtain ⟨p', q', e₂, hq'⟩ := hno _ ⟨0, 1, rfl⟩
      obtain ⟨w, hw⟩ := hW.exists_turnOf_ne_zero t
      refine hw ?_
      have k₁ : W.vertex t 1 - W.vertex t 0 = (-p / q) • (y₂ - y₁) := by
        refine smul_right_injective Trace.Space hq ?_
        simp only [smul_smul, mul_div_cancel₀ _ hq]
        linear_combination (norm := module) e₁
      have k₂ : W.vertex t 2 - W.vertex t 0 = (-p' / q') • (y₂ - y₁) := by
        refine smul_right_injective Trace.Space hq' ?_
        simp only [smul_smul, mul_div_cancel₀ _ hq']
        linear_combination (norm := module) e₂
      rw [turnOf, k₁, k₂]
      simp [det3]
      ring
    set c := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ with hc
    have hcin : c ∈ inner W.vertex t :=
      hconv hy₁ hy₂ (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (IsSpatial.eventually_mem_inner hcin hd)
    by_contra hall
    push Not at hall
    choose! z hz hbad using fun r (hr : r ∈ Ioo 0 δ) => hall (c + r • d) (hsub hr)
    have hzP : ∀ r ∈ Ioo 0 δ, z r ∈ exceptional W W' g := fun r hr => by
      by_contra hn
      refine hbad r hr (h.isGood_of_inner (t := t) ?_ hn)
      rcases hz r hr with hm | hm
      exacts [hconv.segment_subset hy₁ (hsub hr) hm, hconv.segment_subset hy₂ (hsub hr) hm]
    have hend : ∀ r ∈ Ioo 0 δ, z r ≠ y₁ ∧ z r ≠ y₂ := fun r hr =>
      ⟨fun e => hbad r hr (e ▸ g₁), fun e => hbad r hr (e ▸ g₂)⟩
    have form : ∀ r ∈ Ioo 0 δ, ∃ u v : ℝ, z r = y₁ + u • (y₂ - y₁) + (v * r) • d ∧
        (v = 2 * u ∨ v = 2 * (1 - u)) ∧ v ≠ 0 := by
      intro r hr
      obtain ⟨he₁, he₂⟩ := hend r hr
      rcases hz r hr with hm | hm <;> rw [segment_eq_image'] at hm <;>
        obtain ⟨κ, -, hκ⟩ := hm <;> simp only at hκ
      · exact ⟨κ / 2, κ, by rw [← hκ, hc]; module, Or.inl (by ring),
          fun e => he₁ (by rw [← hκ, e, zero_smul, add_zero])⟩
      · exact ⟨1 - κ / 2, κ, by rw [← hκ, hc]; module, Or.inr (by ring),
          fun e => he₂ (by rw [← hκ, e, zero_smul, add_zero])⟩
    have hfinite : ∀ q : Trace.Space, {r ∈ Ioo (0 : ℝ) δ | z r = q}.Finite := by
      intro q
      rcases Set.eq_empty_or_nonempty {r ∈ Ioo (0 : ℝ) δ | z r = q} with e | ⟨r₀, hr₀, e₀⟩
      · rw [e]; exact finite_empty
      obtain ⟨u₀, v₀, hz₀, -, -⟩ := form r₀ hr₀
      refine (Set.toFinite ({v₀ * r₀ / (2 * u₀), v₀ * r₀ / (2 * (1 - u₀))} : Set ℝ)).subset ?_
      rintro r ⟨hr, e⟩
      obtain ⟨u, v, hzr, hv, hv0⟩ := form r hr
      have hlin : (u - u₀) • (y₂ - y₁) + (v * r - v₀ * r₀) • d = 0 := by
        linear_combination (norm := module) hz₀ - hzr - e₀.trans e.symm
      have h2 := hpar _ _ hlin
      rw [h2, zero_smul, add_zero, smul_eq_zero] at hlin
      obtain rfl : u = u₀ := sub_eq_zero.1 (hlin.resolve_right (sub_ne_zero.2 hne.symm))
      rw [mem_insert_iff, mem_singleton_iff]
      rcases hv with rfl | rfl
      · exact Or.inl (by rw [eq_div_iff hv0]; linarith)
      · exact Or.inr (by rw [eq_div_iff hv0]; linarith)
    refine Ioo_infinite (mem_Ioi.1 hδ) (((exceptional W W' g).finite_toSet.biUnion
      fun q _ => hfinite q).subset fun r hr => ?_)
    exact mem_biUnion (hzP r hr) ⟨hr, rfl⟩
  obtain ⟨tm, htm⟩ := mem_iUnion.1
    (h.rel.mapsTo (mem_iUnion.2 ⟨t, inner_subset_hull t hm⟩))
  exact (seg y₁ m (fun z hz => ⟨hconv.segment_subset hy₁ hm hz, hgood z (Or.inl hz)⟩) h₁ htm).trans
    (seg y₂ m (fun z hz => ⟨hconv.segment_subset hy₂ hm hz, hgood z (Or.inr hz)⟩) h₂ htm).symm

/-- Close to a point inside an edge and inside one of its triangles there are good points whose
image triangles pass through its image. -/
theorem exists_near {s s' : W.toFoam.Side} (hs' : s' ∈ sidesAlong W.vertex s) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ y ∈ inner W.vertex s'.1, IsGood W W' f y ∧
      ∀ t', f y ∈ convexHull ℝ (range (W'.vertex t')) →
        f (tail W.vertex s + θ • (head W.vertex s - tail W.vertex s)) ∈
          convexHull ℝ (range (W'.vertex t')) := by
  have hW := IsSpatial.of_isEmbedded W.embedded
  set x := tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) with hx
  set v := apexFrom W.vertex x s'
  have hxS : x ∈ foamSupport W :=
    mem_iUnion.2 ⟨s'.1, IsSpatial.mem_hull_of_mem_sidesAlong hs' ⟨hθ.1.le, hθ.2.le⟩⟩
  have hne : v ≠ 0 := fun e => by
    obtain ⟨w, hw⟩ := hW.exists_turnOf_ne_zero s'.1
    obtain ⟨η, hη, hxη⟩ := exists_param_of_mem_sidesAlong hs' hθ
    refine hw ?_
    rw [turnOf_side s' η w, hxη, ← hx, show apexFrom W.vertex x s' = 0 from e]
    simp [det3]
  have hin : ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • v ∈ inner W.vertex s'.1 := by
    filter_upwards [IsSpatial.eventually_mem_inner_of_side hs' hθ 0 (b := 1) one_pos] with r hr
    simpa [← hx] using hr
  have hto : Tendsto (fun r : ℝ => x + r • v) (𝓝[>] 0) (𝓝[foamSupport W] x) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_ray x v,
      hin.mono fun r hr => mem_iUnion.2 ⟨s'.1, inner_subset_hull _ hr⟩⟩
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hin.and (hto.eventually (h.eventually_image hxS)))
  obtain ⟨r, hr, hrP⟩ := ((Ioo_infinite (mem_Ioi.1 hδ)).sdiff
    ((exceptional W W' g).finite_toSet.preimage
      ((add_right_injective x).comp (smul_left_injective ℝ hne)).injOn)).nonempty
  exact ⟨_, (hsub hr).1, h.isGood_of_inner (hsub hr).1 hrP, (hsub hr).2⟩

/-- The facet of the images of the points inside a triangle. -/
noncomputable def imageFacet (t : Fin W.numTriangles) : Facet W'.vertex :=
  W'.toFoam.facet (mem_iUnion.1 (h.rel.mapsTo (h.exists_isGood t).choose_spec.2.mem)).choose

/-- The image facet contains the image of every good point of the triangle. -/
theorem imageFacet_eq {t : Fin W.numTriangles} {x : Trace.Space} (hg : IsGood W W' f x)
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) {t' : Fin W'.numTriangles}
    (ht' : f x ∈ convexHull ℝ (range (W'.vertex t'))) :
    h.imageFacet t = W'.toFoam.facet t' := by
  have hW := IsSpatial.of_isEmbedded W.embedded
  have inside : ∀ {y}, y ∈ inner W.vertex t → IsGood W W' f y → ∀ {j},
      f y ∈ convexHull ℝ (range (W'.vertex j)) → h.imageFacet t = W'.toFoam.facet j :=
    fun hy hgy _ hj => h.facet_eq_of_inner (h.exists_isGood t).choose_spec.1 hy
      (h.exists_isGood t).choose_spec.2 hgy
      (mem_iUnion.1 (h.rel.mapsTo (h.exists_isGood t).choose_spec.2.mem)).choose_spec hj
  rcases IsSpatial.exists_weights_or_side (mem_iUnion.2 ⟨t, hx⟩) hg.notMem with
    ⟨u, w, hw₀, hw, rfl⟩ | ⟨s, θ, hθ, rfl⟩
  · obtain rfl := hW.eq_of_mem hw₀ hw hx
    exact inside ⟨w, hw₀, hw, rfl⟩ hg ht'
  obtain ⟨s', hs', rfl⟩ := hW.exists_side_of_mem hθ hx
  obtain ⟨y, hy, hgy, hnear⟩ := h.exists_near hs' hθ
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h.rel.mapsTo hgy.mem)
  exact (inside hy hgy hj).trans (h.facet_eq_image hg (hnear j hj) ht')

/-- Neighbours have one image facet. -/
theorem imageFacet_congr {t₁ t₂ : Fin W.numTriangles} (hadj : RegularAdj W.vertex t₁ t₂) :
    h.imageFacet t₁ = h.imageFacet t₂ := by
  classical
  have hW := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨-, k, k', he, hreg⟩ := hadj
  obtain ⟨θ, hθ, hP⟩ := exists_param_not_mem hW (t₁, k) (exceptional W W' g)
  set x := tail W.vertex (t₁, k) + θ • (head W.vertex (t₁, k) - tail W.vertex (t₁, k)) with hx
  have hx₁ := IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self (V := W.vertex) (t₁, k)) ⟨hθ.1.le, hθ.2.le⟩
  have hx₂ := IsSpatial.mem_hull_of_mem_sidesAlong
    (show (t₂, k') ∈ sidesAlong W.vertex (t₁, k) from
      Finset.mem_filter.2 ⟨Finset.mem_univ _, he.symm⟩) ⟨hθ.1.le, hθ.2.le⟩
  have hg : IsGood W W' f x := h.isGood_of_notMem (mem_iUnion.2 ⟨t₁, hx₁⟩) (fun hz hv => by
    obtain ⟨s, φ, hφ, e, hs, -⟩ := h.left.column _ hv _ hz (param_not_mem_points hW _ hθ)
    have hedge := edge_eq_of_param_eq hW hφ hθ (e.trans (rfl : (x.1, x.2) = x))
    rw [IsBinding, Foam.sidesAlong_congr hedge, show (sidesAlong W.vertex (t₁, k)).card = 2 from
      hreg] at hs
    omega) hP
  obtain ⟨j, hj⟩ := mem_iUnion.1 (h.rel.mapsTo hg.mem)
  exact (h.imageFacet_eq hg hx₁ hj).trans (h.imageFacet_eq hg hx₂ hj).symm

/-- The facet of the second foam with the images of the points. -/
noncomputable def facetMap : Facet W.vertex → Facet W'.vertex :=
  Quot.lift h.imageFacet fun _ _ hadj => h.imageFacet_congr hadj

/-- **Facets correspond.** -/
noncomputable def facetEquiv : Facet W.vertex ≃ Facet W'.vertex where
  toFun := h.facetMap
  invFun := h.symm.facetMap
  left_inv F := by
    induction F using Quot.ind with
    | _ t =>
      obtain ⟨y, hy, hg⟩ := h.exists_isGood t
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h.rel.mapsTo hg.mem)
      exact (congrArg h.symm.facetMap (h.imageFacet_eq hg (inner_subset_hull t hy) hj)).trans
        (h.symm.imageFacet_eq (h.isGood_image hg) hj
          ((h.rel.leftInvOn hg.mem).symm ▸ inner_subset_hull t hy))
  right_inv F := by
    induction F using Quot.ind with
    | _ t =>
      obtain ⟨y, hy, hg⟩ := h.symm.exists_isGood t
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h.rel.mapsTo' hg.mem)
      exact (congrArg h.facetMap (h.symm.imageFacet_eq hg (inner_subset_hull t hy) hj)).trans
        (h.imageFacet_eq (h.symm.isGood_image hg) hj
          ((h.rel.rightInvOn hg.mem).symm ▸ inner_subset_hull t hy))

/-- Facets of partner points are partners. -/
theorem facetEquiv_facet {t : Fin W.numTriangles} {x : Trace.Space} (hg : IsGood W W' f x)
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) {t' : Fin W'.numTriangles}
    (ht' : f x ∈ convexHull ℝ (range (W'.vertex t'))) :
    h.facetEquiv (W.toFoam.facet t) = W'.toFoam.facet t' :=
  h.imageFacet_eq hg hx ht'

/-- A common side in one of the planes has partner facets. -/
theorem facetEquiv_of_side {s : W.toFoam.Side} {s' : W'.toFoam.Side}
    (ht : tail W'.vertex s' = tail W.vertex s) (hh : head W'.vertex s' = head W.vertex s)
    {z : ℝ} (hz : z = 0 ∨ z = 1) (hs₀ : (tail W.vertex s).2 = z) (hs₁ : (head W.vertex s).2 = z) :
    h.facetEquiv (W.toFoam.facet s.1) = W'.toFoam.facet s'.1 := by
  classical
  have hW := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨θ, hθ, hP⟩ := exists_param_not_mem hW s (exceptional W W' g)
  set x := tail W.vertex s + θ • (head W.vertex s - tail W.vertex s) with hx
  have hx₁ := IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self (V := W.vertex) s) ⟨hθ.1.le, hθ.2.le⟩
  have hx₂ := IsSpatial.mem_hull_of_mem_sidesAlong (mem_sidesAlong_self (V := W'.vertex) s') ⟨hθ.1.le, hθ.2.le⟩
  have hx2 : x.2 = z := by simp [hx, hs₀, hs₁]
  have hg : IsGood W W' f x := h.isGood_of_notMem (mem_iUnion.2 ⟨s.1, hx₁⟩)
    (fun hI => by rcases hz with rfl | rfl <;> simp [hx2] at hI) hP
  refine h.facetEquiv_facet hg hx₁ ?_
  rw [h.rel.fixes ⟨hg.mem, Or.inr (hx2.symm ▸ hz)⟩, id_eq, hx]
  rwa [ht, hh] at hx₂

/-- The facets over a segment of the lower web are partners. -/
theorem facetEquiv_bottomSide (e : Fin Γ.numEdges) :
    h.facetEquiv (W.toFoam.facet (W.bottomSide e).1) = W'.toFoam.facet (W'.bottomSide e).1 := by
  obtain ⟨a, b, -⟩ := W.bottomSide_spec e
  obtain ⟨a', b', -⟩ := W'.bottomSide_spec e
  exact h.facetEquiv_of_side (a'.trans a.symm) (b'.trans b.symm) (Or.inl rfl)
    (by rw [a]) (by rw [b])

/-- The facets under a segment of the upper web are partners. -/
theorem facetEquiv_topSide (e : Fin Γ'.numEdges) :
    h.facetEquiv (W.toFoam.facet (W.topSide e).1) = W'.toFoam.facet (W'.topSide e).1 := by
  obtain ⟨a, b, -⟩ := W.topSide_spec e
  obtain ⟨a', b', -⟩ := W'.topSide_spec e
  exact h.facetEquiv_of_side (a'.trans a.symm) (b'.trans b.symm) (Or.inr rfl)
    (by rw [a]) (by rw [b])

/-- Partner facets are equally thick. -/
theorem thickness_facetEquiv (F : Facet W.vertex) :
    W'.thickness (h.facetEquiv F) = W.thickness F := by
  have base : ∀ e, W'.thickness (h.facetEquiv (W.toFoam.facet (W.bottomSide e).1)) =
      W.thickness (W.toFoam.facet (W.bottomSide e).1) := fun e => by
    rw [h.facetEquiv_bottomSide e]
    exact (W'.bottomSide_spec e).2.2.trans (W.bottomSide_spec e).2.2.symm
  induction F using Quot.ind with
  | _ t =>
    change W'.thickness (h.facetEquiv (W.toFoam.facet t)) = W.thickness (W.toFoam.facet t)
    rcases h.left.thin t with ⟨e, he⟩ | h1
    · rw [he]
      exact base e
    obtain ⟨t', ht'⟩ := Quot.exists_rep (h.facetEquiv (W.toFoam.facet t))
    rcases h.right.thin t' with ⟨e, he⟩ | h1'
    · rw [← h.facetEquiv_bottomSide] at he
      rw [h.facetEquiv.injective (ht'.symm.trans he)]
      exact base e
    · exact (congrArg W'.thickness ht'.symm).trans (h1'.trans h1.symm)

end SameShape

end FloerLinks.FlatMap

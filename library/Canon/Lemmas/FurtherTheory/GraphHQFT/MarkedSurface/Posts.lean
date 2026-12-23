/-
The segments over the marked points of a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Tiles

/-!
# The segments over the marked points of a surface

The segments over the marked points of a surface are a ribbon graph in its cylinder.

## Main definitions

* `MarkedSurface.posts`: the segments over the marked points, as a graph.
* `MarkedSurface.postGraph`: the same with the class of maps of the surface.
-/

open Set HQFT RibbonGraphB
open scoped Manifold ContDiff Topology

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace MarkedSurface

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : MarkedSurface X x} {a : M.marks}

theorem IsSmall.mono {r r' : ℝ} (hr : IsSmall a r) (h₀ : 0 < r') (h : r' ≤ r) : IsSmall a r' :=
  ⟨h₀, fun y hy => hr.2 y (Metric.ball_subset_ball h hy)⟩

variable (M) in
/-- The squares of the sizes `r` around the marked points are disjoint. -/
def AreSizes (r : M.marks → ℝ) : Prop :=
  (∀ a, IsSmall a (r a)) ∧ ∀ a b, a ≠ b →
    Disjoint (tile a (r a) '' (Icc 0 1 ×ˢ Icc (-1) 1)) (tile b (r b) '' (Icc 0 1 ×ˢ Icc (-1) 1))

theorem exists_areSizes (M : MarkedSurface X x) : ∃ r, M.AreSizes r := by
  obtain ⟨U, hU, hd⟩ := M.finite_marks.t2_separation
  have h : ∀ a : M.marks, ∃ r, IsSmall a r ∧ ∀ q ∈ patch a r, tile a r q ∈ U a := fun a => by
    obtain ⟨r, hr⟩ := exists_isSmall a
    have hn : (extChartAt (𝓡 2) (a : M.M)).symm ⁻¹' U a ∈ 𝓝 (extChartAt (𝓡 2) (a : M.M) a) :=
      extChartAt_preimage_mem_nhds (I := 𝓡 2) ((hU a).2.mem_nhds (hU a).1)
    obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.1 hn
    refine ⟨min r s, hr.mono (lt_min hr.1 hs) (min_le_left _ _), fun q hq => hb ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact lt_of_lt_of_le hq (min_le_right _ _)
  choose r hr hr' using h
  refine ⟨r, hr, fun a b hab => ?_⟩
  refine (hd a.2 b.2 (Subtype.coe_injective.ne hab)).mono ?_ ?_ <;> rintro _ ⟨q, hq, rfl⟩
  exacts [hr' a q (subset_patch (hr a).1 hq), hr' b q (subset_patch (hr b).1 hq)]

variable {r : M.marks → ℝ} (hr : M.AreSizes r) {n : ℕ} (e : M.marks ≃ Fin n)

/-- The segments over the marked points, as a ribbon graph in the cylinder over the surface. -/
def posts : RibbonGraph M.bare.cylinderCobordism.toCobordism where
  arcs := n
  coupons := 0
  legs c := c.elim0
  arc i := boxOver M.bare (M.sign (e.symm i)) (tile (e.symm i) (r (e.symm i)))
  coupon c := c.elim0
  isThick_arc i := by
    rw [show {e | ∀ c : Fin 0, _} = (univ : Set Bool) from eq_univ_of_forall fun _ c => c.elim0]
    exact isThick_tile (hr.1 _)
  isThick_coupon c := c.elim0
  arc_eq_coupon c := c.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint i j h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    exact (hr.2 _ _ (e.symm.injective.ne h)).ne_of_mem ⟨(p.1, p.2.2), ⟨hp.1, hp.2.2⟩, rfl⟩
      ⟨(q.1, q.2.2), ⟨hq.1, hq.2.2⟩, rfl⟩ (congrArg (fun w => (pair (M := M.bare) w).2) h').symm
  arc_coupon _ c := c.elim0
  end_notMem i _ _ := slice_notMem_boundaryPoints M.bare
    (fun h => disjoint_left.1 M.disjoint_marks (e.symm i).2 (tile_centre (a := e.symm i) ▸ h)) _

theorem mem_support_posts {w : M.bare.cylinderCobordism.W} :
    w ∈ (posts hr e).support ↔ (pair (M := M.bare) w).2 ∈ M.marks := by
  constructor
  · rintro (hw | hw) <;> simp only [mem_iUnion, mem_image] at hw
    · exact hw.choose.elim0
    · obtain ⟨i, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, rfl⟩ := hw
      exact (congrArg (· ∈ M.marks) (tile_centre (a := e.symm i))).mpr (e.symm i).2
  · intro hw
    have ht := (pair (M := M.bare) w).1.2
    obtain ⟨i, hi⟩ := e.symm.surjective ⟨_, hw⟩
    refine .inr (mem_iUnion.2 ⟨i, (1 / 2, turned (M.sign (e.symm i)) (pair (M := M.bare) w).1, 0),
      ⟨rfl, turned_mem ht, rfl⟩, ?_⟩)
    change M.bare.slice (projIcc 0 1 zero_le_one (turned _ (turned _ _)))
      (tile (e.symm i) _ (1 / 2, 0)) = w
    rw [turned_turned, projIcc_val, tile_centre, hi]
    rfl

/-- The projection of the cylinder off the segments to the surface off the marked points. -/
def postProj : C(↥(posts hr e).supportᶜ, ↥M.marksᶜ) :=
  ⟨fun w => ⟨(pair (M := M.bare) w.1).2, fun ha => w.2 ((mem_support_posts hr e).2 ha)⟩,
    (by fun_prop : Continuous fun w : ↥(posts hr e).supportᶜ =>
      (pair (M := M.bare) w.1).2).subtype_mk _⟩

theorem postProj_mem (w : ↥(posts hr e).supportᶜ)
    (hw : (w : M.bare.cylinderCobordism.W) ∈
      boundaryPoints M.bare.cylinderCobordism.toCobordism ∪ ∅) :
    (postProj hr e w : M.M) ∈ M.basepoints := by
  obtain ⟨w, hw'⟩ := w
  obtain (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h := hw
  exacts [hm, hm, h.elim]

/-- The cylinder with the segments over the marked points and the class of maps of the surface. -/
def postGraph : GGraph X x where
  space := M.bare.cylinderCobordism.toCobordism
  graph := posts hr e
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w _ h := (not_disjoint_boundary (M := M.bare) w h).elim
  mapClass := M.mapClass.comap (postProj hr e) fun w hw => postProj_mem hr e w hw

end MarkedSurface

end FurtherTheory.GraphHQFT

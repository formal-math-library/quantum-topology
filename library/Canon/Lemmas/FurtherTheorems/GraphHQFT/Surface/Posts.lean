/-
The segments over the marked points of a surface.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedPoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Column
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Degree

/-!
# The segments over the marked points of a surface

The segments over the marked points of a surface are a ribbon graph in its cylinder.  An arc that
ends in a marked point has the degree of this point.

## Main definitions

* `FurtherTheorems.GraphHQFT.TiledSurface.posts`: the segments over the marked points, as a graph.
* `FurtherTheorems.GraphHQFT.TiledSurface.postGraph`: the same with the map of the surface.

## Main results

* `FurtherTheorems.GraphHQFT.TiledSurface.exists_track`: every marked point has a track.
* `FurtherTheorems.GraphHQFT.TiledSurface.degree_track`: arcs that end in marked points.
-/

open Set HQFT RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

namespace TiledSurface

variable (M : TiledSurface X x)

/-- The segments over the marked points, as a ribbon graph in the cylinder over the surface. -/
def posts : RibbonGraph M.bare.cylinderCobordism.toCobordism where
  arcs := M.marks
  coupons := 0
  legs c := c.elim0
  arc a := overTile M.bare (M.sign a) (M.tile a)
  coupon c := c.elim0
  isThick_arc a := by
    rw [show {e | ∀ c : Fin 0, _} = (univ : Set Bool) from eq_univ_of_forall fun _ c => c.elim0]
    exact isThick_overTile (M.isTile a)
  isThick_coupon c := c.elim0
  arc_eq_coupon c := c.elim0
  coupon_disjoint c := c.elim0
  arc_disjoint a b h := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h'⟩
    exact (M.tile_disjoint a b h).ne_of_mem ⟨(p.1, p.2.2), ⟨hp.1, hp.2.2⟩, rfl⟩
      ⟨(q.1, q.2.2), ⟨hq.1, hq.2.2⟩, rfl⟩ (congrArg (fun w => (pair (M := M.bare) w).2) h').symm
  arc_coupon _ c := c.elim0
  end_notMem a _ _ := slice_notMem_boundaryPoints M.bare (M.mark_notMem a) _

theorem mem_support_posts {w : M.bare.cylinderCobordism.W} :
    w ∈ M.posts.support ↔ ∃ a, M.tile a (1 / 2, 0) = (pair (M := M.bare) w).2 := by
  constructor
  · rintro (hw | hw) <;> simp only [mem_iUnion, mem_image] at hw
    · exact hw.choose.elim0
    · obtain ⟨a, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, -, rfl : z = 0⟩, rfl⟩ := hw
      exact ⟨a, rfl⟩
  · rintro ⟨a, ha⟩
    have ht := (pair (M := M.bare) w).1.2
    refine .inr (mem_iUnion.2 ⟨a, (1 / 2, turned (M.sign a) (pair (M := M.bare) w).1, 0),
      ⟨rfl, turned_mem ht, rfl⟩, ?_⟩)
    change M.bare.slice (projIcc 0 1 zero_le_one (turned _ (turned _ _))) (M.tile a (1 / 2, 0)) = w
    rw [turned_turned, projIcc_val, ha]
    rfl

/-- The projection of the cylinder off the segments to the surface off the marked points. -/
def postProj : C(↥M.posts.supportᶜ, M.Off) :=
  ⟨fun w => ⟨(pair (M := M.bare) w.1).2, fun a ha => w.2 (M.mem_support_posts.2 ⟨a, ha⟩)⟩,
    (by fun_prop : Continuous fun w : ↥M.posts.supportᶜ => (pair (M := M.bare) w.1).2).subtype_mk _⟩

theorem postProj_mem (w : ↥M.posts.supportᶜ)
    (hw : (w : M.bare.cylinderCobordism.W) ∈
      boundaryPoints M.bare.cylinderCobordism.toCobordism ∪ ∅) :
    (M.postProj w : M.M) ∈ M.basepoints := by
  obtain ⟨w, hw'⟩ := w
  obtain (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) | h := hw
  exacts [hm, hm, h.elim]

/-- The cylinder with the segments over the marked points and the map of the surface. -/
def postGraph : MappedGraph X x where
  space := M.bare.cylinderCobordism.toCobordism
  graph := M.posts
  points := ∅
  point_mem _ h := h.elim
  existsUnique_point w _ h := (not_disjoint_boundary (M := M.bare) w h).elim
  map := M.charMap.1.comp M.postProj
  map_basepoint w hw := M.charMap.2 _ (M.postProj_mem w hw)
  mapClass := _
  mk_map := rfl

/-- **Every marked point has a track.** -/
theorem exists_track (a : Fin M.marks) : ∃ p : M.Point, Nonempty (M.Track p a) := by
  obtain ⟨⟨w, hw⟩, ⟨γ⟩⟩ := M.postGraph.exists_track (.inl a)
  exact ⟨⟨M.postProj w, M.postProj_mem w hw⟩, ⟨γ.map M.postProj⟩⟩

variable {M} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- An arc that ends in a marked point has the degree of this point. -/
theorem degree_track {P : GGraph X x} (g : P.mapClass.Rep) {i : M.M → P.space.W} (hc : Continuous i)
    (hi : ∀ m : M.Off, i m.1 ∈ P.graph.supportᶜ)
    (hg : ∀ m : M.Off, g.1.1 ⟨i m.1, hi m⟩ = M.charMap.1 m)
    {a : Fin M.marks} {r : Fin P.graph.arcs × Bool}
    (ht : ∀ q ∈ unitTile, i (M.tile a q) = P.graph.arc r.1 (q.1, level r.2, q.2)) {p : M.Point}
    {p' : P.Point} {γ : M.Track p a} {γ' : P.TipTrack p' r} (h : Carries i γ γ') :
    GGraph.degree φ γ'.track = degree φ γ := by
  obtain ⟨δ, δ', rfl, rfl, H⟩ := h
  let P₀ : MappedGraph X x := ⟨P, g.1.1, g.1.2, g.2⟩
  let j : C(M.Off, ↥P.graph.supportᶜ) :=
    ⟨fun m => ⟨i m.1, hi m⟩, (hc.comp continuous_subtype_val).subtype_mk _⟩
  have hj : ∀ s, δ' s = j (δ s) := fun s => Subtype.ext (H s)
  have he : P.graph.copyPoint (.inl r.1) (RibbonGraph.endPlace r.2) = j (M.pushed a) := by
    rw [← δ'.target, hj, δ.target]
  have hm := GGraph.degree_of_end φ (p := p') (r := r.1) (e := r.2) δ'
    (((M.loop a).map j.continuous).cast he he) fun s => ht _
      ⟨(RibbonGraph.meridian_mem_box s).1, (RibbonGraph.meridian_mem_box s).2.2⟩
  refine hm.trans ((MappedGraph.elem_eq (P := P₀) φ _).trans (congrArg
    (fun q => φ (.op (FundamentalGroup.fromPath q))) (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun s => ?_)))))
  have key : ∀ (w : ↥P.graph.supportᶜ) m, w = j m → P₀.map w = M.charMap.1 m := by
    rintro _ m rfl
    exact hg m
  simp only [Path.cast_coe, Path.map_coe, Function.comp_apply]
  refine key _ _ ?_
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  exacts [hj _, rfl, hj _]

end TiledSurface

end FurtherTheorems.GraphHQFT

end

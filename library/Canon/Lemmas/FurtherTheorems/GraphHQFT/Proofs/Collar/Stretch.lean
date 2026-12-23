/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.Push
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.InsertExists

/-!
# A graph with coupons near a surface

Coupons are inserted in the arcs of a graph near a marked surface, in the cylinder in a collar.  The
graph pushed out of this cylinder is then a part of the new graph.

## Main definitions

* `FurtherTheorems.GraphHQFT.TiledSurface.postBeads`: coupons on the segments over the marked points.
* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.beads`: the coupons near the surface.
-/

open Set Function Manifold HQFT RibbonGraphB
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W}

namespace TiledSurface

variable (L : TiledSurface X x) (o : Bool)

theorem exists_postBeads :
    ∃ B : L.uprightPosts.Beads, B.tips = {i | i.2 = (L.sign i.1 == o)} :=
  L.uprightPosts.exists_beads _

/-- Coupons on the segments over the marked points of a surface, near the ends at the height
`o`. -/
def postBeads : L.uprightPosts.Beads :=
  (L.exists_postBeads o).choose

theorem tips_postBeads : (L.postBeads o).tips = {i | i.2 = (L.sign i.1 == o)} :=
  (L.exists_postBeads o).choose_spec

variable {L o}

theorem eq_of_mem_tips {i : Fin L.marks × Bool} (hi : i ∈ (L.postBeads o).tips) :
    i.2 = (L.sign i.1 == o) :=
  (L.tips_postBeads o).subset hi

theorem neighbour_postBeads_eq_none_iff {a : Fin L.marks} {e : Bool} :
    (L.postBeads o).neighbour (.inl a) e = none ↔ e = !(L.sign a == o) := by
  refine (L.postBeads o).neighbour_inl_eq_none_iff.trans (Iff.trans (not_congr ?_) Bool.eq_not.symm)
  rw [tips_postBeads]
  rfl

end TiledSurface

namespace CutGraph.MarkedEnd

variable {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o) (c : Γ.Collar E.incl)

/-- **The coupons near the surface.** -/
def beads : Γ.toUpright.Beads :=
  (E.stubs c).beads fun _ hi => TiledSurface.eq_of_mem_tips (o := o) hi

theorem mem_tips {r : Γ.Strand} {e : Bool} :
    (r, e) ∈ (E.beads c).tips ↔ ∃ a, E.strand a = r ∧ e = (L.sign a == o) := by
  constructor
  · rintro ⟨⟨a, e⟩, hi, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨a, rfl, TiledSurface.eq_of_mem_tips hi⟩
  · rintro ⟨a, rfl, rfl⟩
    exact ⟨(a, L.sign a == o), (L.tips_postBeads o).superset rfl, rfl⟩

/-- A strand has a coupon near its end on the surface. -/
theorem neighbour_inl_eq_none_iff {r : Γ.Strand} {e : Bool} :
    (E.beads c).neighbour (.inl r) e = none ↔ ∀ a, E.strand a = r → e ≠ (L.sign a == o) := by
  refine (E.beads c).neighbour_inl_eq_none_iff.trans ((not_congr (E.mem_tips c)).trans ?_)
  push Not
  rfl

/-- The piece of a strand behind the coupon near the surface begins at a height in the collar less
than one. -/
theorem inward_pieceHeight_le {r : Γ.Strand} {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (H : ∀ a, E.strand a = r → ∀ u, 0 ≤ u → u < 1 → h ≠ E.strandHeight c a u) (e : Bool) :
    inward e ((E.beads c).pieceHeight (.inl r) (level e)) ≤ inward e h := by
  by_cases hn : (E.beads c).neighbour (.inl r) e = none
  · rw [(E.beads c).pieceHeight_of_none hn, inward_level, Bool.xor_self]
    exact (inward_mem hh).1
  · have hn' := mt (E.neighbour_inl_eq_none_iff c).2 hn
    push Not at hn'
    obtain ⟨a, rfl, rfl⟩ := hn'
    have hn₁ : (L.postBeads o).neighbour (.inl a) (L.sign a == o) ≠ none := fun h =>
      Bool.not_ne_self _ (TiledSurface.neighbour_postBeads_eq_none_iff.1 h).symm
    have h₁ := ((E.stubs c).pieceHeight_piece (fun _ hi => TiledSurface.eq_of_mem_tips hi) (.inl a)
      (L.sign a == o)).trans (if_neg hn₁)
    obtain ⟨w₀, w₁⟩ : inward (L.sign a == o) ((L.postBeads o).pieceHeight (.inl a)
        (level (L.sign a == o))) ∈ Ioo (0 : ℝ) 1 := by
      have hw := (L.postBeads o).germ_mem_Ioo hn₁
      rw [← (L.postBeads o).pieceHeight_level] at hw
      generalize (L.sign a == o) = e at hw
      cases e
      exacts [hw, ⟨sub_pos.2 hw.2, sub_lt_self _ hw.1⟩]
    refine (congrArg (inward _) h₁).trans_le
      ((inward_inward _ _).trans_le (le_of_not_gt fun hlt => ?_))
    obtain ⟨u, hu, e⟩ := intermediate_value_Icc w₀.le c.contDiff_height.continuous.continuousOn
      ⟨c.height_zero.trans_le (inward_mem hh).1, hlt.le⟩
    exact H a rfl u hu.1 (hu.2.trans_lt w₁) (by rw [strandHeight, e, inward_inward])

theorem exists_pieceHeight_eq {r : Γ.Strand} {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1)
    (H : ∀ a, E.strand a = r → ∀ u, 0 ≤ u → u < 1 → h ≠ E.strandHeight c a u) :
    ∃ t ∈ Icc (0 : ℝ) 1, (E.beads c).pieceHeight (.inl r) t = h :=
  intermediate_value_Icc zero_le_one
    ((E.beads c).contDiff_pieceHeight (.inl r)).continuous.continuousOn
    ⟨E.inward_pieceHeight_le c hh H false, sub_le_sub_iff_left 1 |>.1
      (E.inward_pieceHeight_le c hh H true)⟩

theorem push_coupon (d : Fin Γ.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    E.push c (Γ.coupon d p) = Γ.coupon d p :=
  E.twist_coupon c d hp

theorem strandHeight_injective (a : Fin L.marks) : Injective (E.strandHeight c a) := fun t u h => by
  have h := congrArg (inward (L.sign a == o)) h
  rw [strandHeight, strandHeight, inward_inward, inward_inward] at h
  exact (strictMono_of_deriv_pos c.deriv_height_pos).injective h

/-- **The graph pushed away from the surface is a part of the graph with coupons there.** -/
theorem exists_push_thick (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    E.push c (Γ.thick r p) = (E.beads c).arc (.inl r) (p.1, t, p.2.2) := by
  rcases E.twist_thick c (φ := pushHeight) (fun _ ht => zero_le_one.trans (one_le_pushHeight ht)) r
    hp with ⟨a, rfl, u, hu, -, h⟩ | ⟨H, h⟩
  · have hu' := one_le_pushHeight hu
    obtain ⟨t, ht, e⟩ := E.exists_pieceHeight_eq c
      (E.strandHeight_mem c a (zero_le_one.trans hu')) fun b hb v _ hv e => by
        obtain rfl := E.injective_strand hb
        exact (hv.trans_le hu').ne' (E.strandHeight_injective c _ e)
    exact ⟨t, ht, h.trans (congrArg (fun t => Γ.thick _ (p.1, t, p.2.2)) e.symm)⟩
  · obtain ⟨t, ht, e⟩ := E.exists_pieceHeight_eq c hp.2.1 fun a ha u hu _ => H a ha u hu
    exact ⟨t, ht, h.trans (congrArg (fun t => Γ.thick _ (p.1, t, p.2.2)) e.symm)⟩

/-- The ends on the rest of the boundary stay fixed. -/
theorem push_end (r : Γ.Strand) {e : Bool} (he : .inl r ∉ range ((E.beads c).leg !e)) {s z : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) : E.push c (Γ.thick r (s, level e, z)) =
      (E.beads c).arc (.inl r) (s, level e, z) := by
  rw [(E.beads c).mem_range_leg, not_or, not_not] at he
  refine Eq.trans ?_ (congrArg (fun t => Γ.thick r (s, t, z))
    ((E.beads c).pieceHeight_of_none he.2).symm)
  rcases E.twist_thick c (φ := pushHeight) (fun _ ht => zero_le_one.trans (one_le_pushHeight ht)) r
    (p := (s, level e, z)) ⟨hs, level_mem e, hz⟩ with ⟨a, rfl, u, hu, h, -⟩ | ⟨-, h⟩
  · refine ((E.neighbour_inl_eq_none_iff c).1 he.2 a rfl ?_).elim
    have h₁ := (E.height_mem c hu).2
    have h := congrArg (inward (L.sign a == o)) h
    rw [strandHeight, inward_inward, inward_level] at h
    by_contra hne
    rw [← h, Bool.eq_not.2 hne, Bool.xor_not_self] at h₁
    norm_num [level] at h₁
  · exact h

/-- **The cylinder in the collar**, with its coupons, as a part of the graph with coupons. -/
def cylinderEmbedding : (L.postBeads o).graph.Embedding (E.beads c).graph where
  map := ⟨E.cylinderMap c, (E.contMDiff_cylinderMap c).continuous⟩
  injective_map := E.injective_cylinderMap c
  isLocalCycleAt v hv _ := isLocalCycleAt_of_preservesAt (E.injective_cylinderMap c) hv
    ((E.contMDiff_cylinderMap c v).mdifferentiableAt (by simp))
    ((ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 (E.isPreserving_cylinderMap c v))
  coupon
    | .inl d => d.elim0
    | .inr i => .inr ((E.stubs c).beadEquiv _ i)
  size_eq
    | .inl d => d.elim0
    | .inr _ => rfl
  arc := (E.stubs c).piece _
  leg_eq top
    | .inl d => d.elim0
    | .inr i => fun _ => (E.stubs c).side_beadEquiv _ i top
  map_coupon
    | .inl d => d.elim0
    | .inr i => fun p _ => ((E.stubs c).coupon_beadEquiv _ i p).symm
  exists_map_arc r _ hp := (E.stubs c).exists_map_arc _ r hp
  map_end r _ he _ hs _ hz := (E.stubs c).map_end _ r he hs hz

/-- **The graph pushed away from the surface** as a part of the graph with coupons. -/
def pushEmbedding : Γ.toUpright.Embedding (E.beads c).graph where
  map := E.push c
  injective_map := E.injective_push c
  isLocalCycleAt _ hv _ hz := E.isLocalCycleAt_push c hv hz
  coupon := .inl
  size_eq _ := rfl
  arc := .inl
  leg_eq top d i := (E.beads c).tip_of_notMem fun h => by
    obtain ⟨a, h, ht⟩ := (E.mem_tips c).1 h
    have hb : (!(E.stubs c).tip a) = top := (congrArg not ht.symm).trans (Bool.not_not top)
    exact (E.stubs c).notMem_range a ⟨⟨d, i⟩, (congrArg (Γ.toUpright.leg · ⟨d, i⟩) hb).trans h.symm⟩
  map_coupon d _ hp := E.push_coupon c d hp
  exists_map_arc r _ hp := E.exists_push_thick c r hp
  map_end r _ he _ hs _ hz := E.push_end c r he hs hz

/-- A strand at a marked point goes on behind the coupon near the surface. -/
theorem cylinderMap_arc (a : Fin L.marks) {s z : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    E.cylinderMap c ((L.postBeads o).arc (.inl a) (s, level !(L.sign a == o), z)) =
      E.push c (Γ.thick (E.strand a) (s, level (L.sign a == o), z)) := by
  have h₁ : (L.postBeads o).arc (.inl a) (s, level !(L.sign a == o), z) =
      L.bare.slice (unitLevel !o) (L.tile a (s, z)) := by
    refine (congrArg (fun t => L.posts.arc a (s, t, z)) ((L.postBeads o).pieceHeight_of_none
      (TiledSurface.neighbour_postBeads_eq_none_iff.2 rfl))).trans
        (congrArg (L.bare.slice · (L.tile a (s, z))) ?_)
    rw [turned_level, projIcc_of_mem _ (level_mem _)]
    refine Subtype.ext (congrArg level ?_)
    cases L.sign a <;> cases o <;> rfl
  rw [h₁, (E.cylinderMap_eq_push_iff c).2 ⟨L.tile a (s, z), rfl, rfl⟩, E.tile_eq a _ ⟨hs, hz⟩,
    ← E.end_eq]
  rfl

theorem map_mem_boundary_iff {t : EuclideanHalfSpace 1} {m : L.M} :
    c.map (t, m) ∈ (𝓡∂ (2 + 1)).boundary W.W ↔ halfLineCoord t = 0 := by
  refine (IsLocalDiffeomorphAt.isBoundaryPoint_iff (by simp)
    (c.isLocalDiffeomorph (t, m))).symm.trans
      (Iff.trans ?_ (mem_boundary_euclideanHalfSpace_iff t))
  show _ ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary _ ↔ _
  rw [ModelWithCorners.boundary_of_boundaryless_right]
  exact and_iff_left trivial

/-- **The graph with coupons is glued** from the cylinder and the pushed graph. -/
theorem isGlued : (E.cylinderEmbedding c).IsGlued (E.pushEmbedding c) where
  bijective_coupon := by
    constructor
    · rintro ((d | i) | d) ((d' | i') | d') h
      all_goals first | exact d.elim0 | exact d'.elim0 | skip
      · rw [((E.stubs c).beadEquiv _).injective (Sum.inr_injective h)]
      · cases h
      · cases h
      · cases h
        rfl
    · rintro (d | i)
      · exact ⟨.inr d, rfl⟩
      · exact ⟨.inl (.inr (((E.stubs c).beadEquiv _).symm i)),
          congrArg Sum.inr (((E.stubs c).beadEquiv _).apply_symm_apply i)⟩
  range_union := E.range_union c
  mem_boundary v w h := by
    obtain ⟨m, rfl, rfl⟩ := (E.cylinderMap_eq_push_iff c).1 h
    refine ⟨?_, E.isEnd.mem_boundary m, ?_⟩
    · rw [← L.bare.cylinderCobordism.range_union]
      cases o
      exacts [.inr ⟨m, rfl⟩, .inl ⟨m, rfl⟩]
    · have h₁ : inward o (level !o) = 1 := by
        rw [inward_level]
        cases o <;> rfl
      refine fun hb => one_ne_zero (α := ℝ) ?_
      rw [← halfLineCoord_mk_of_nonneg zero_le_one, ← h₁]
      exact (E.map_mem_boundary_iff c).1 ((congrArg (· ∈ (𝓡∂ (2 + 1)).boundary W.W)
        (E.cylinderMap_slice c (unitLevel !o) m)).mp hb)
  goesOn r e hr h := by
    have hr' := (not_or.1 (mt (L.postBeads o).mem_range_leg.2 hr)).2
    rw [not_not] at hr'
    have hn := (E.stubs c).neighbour_piece (B := L.postBeads o)
      (fun _ hi => TiledSurface.eq_of_mem_tips hi) r e
    rw [hr', Option.map_none] at hn
    have h' := ((E.beads c).mem_range_leg.1 h).resolve_right (not_not.2 hn)
    rcases r with a | i
    · have he : e = !(L.sign a == o) := TiledSurface.neighbour_postBeads_eq_none_iff.1 hr'
      refine ⟨E.strand a, he ▸ (E.stubs c).notMem_range a, rfl, fun s hs z hz => ?_⟩
      rw [he, Bool.not_not]
      exact (E.cylinderMap_arc c a hs hz).symm
    · have he : e = i.1.2 := by
        by_contra he
        refine Option.eq_none_iff_forall_ne_some.1 hr' i ((L.postBeads o).neighbour_eq_some.2 ?_)
        rw [Bool.eq_not.2 he, Bool.not_not]
        exact if_pos rfl
      rw [he, TiledSurface.eq_of_mem_tips i.2] at h'
      exact ((E.stubs c).notMem_range i.1.1 h').elim
  goesOn' r e hr h := by
    have h' := ((E.beads c).mem_range_leg.1 h).resolve_left hr
    have h' := mt (E.neighbour_inl_eq_none_iff c).2 h'
    push Not at h'
    obtain ⟨a, rfl, rfl⟩ := h'
    refine ⟨.inl a, fun h => ?_, rfl, fun s hs z hz => E.cylinderMap_arc c a hs hz⟩
    have h := (L.postBeads o).mem_range_leg (e := !(L.sign a == o)) |>.1 (by rwa [Bool.not_not])
    exact h.elim (fun ⟨b, _⟩ => b.1.elim0) fun h => h
      (TiledSurface.neighbour_postBeads_eq_none_iff.2 rfl)

end CutGraph.MarkedEnd

end FurtherTheorems.GraphHQFT

end

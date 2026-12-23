/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Arcs
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Collar.End
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Cylinder
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Stubs

/-!
# Marked surfaces as ends of cut graphs

A marked surface is an end of the manifold of a cut graph, whose arcs end in the marked points
there.  In a collar that follows the arcs there is the cylinder over the surface, with the segments
over its marked points.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd`: a marked surface is an end of a cut graph.
* `FurtherTheorems.GraphHQFT.CutGraph.MarkedEnd.stubs`: the segments over the marked points as ends of
  arcs.
-/

open Set Function Manifold HQFT RibbonGraphB
open scoped Manifold ContDiff

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {W : HQFT.Cobordism.{0} 2}

/-- **A marked surface as an end** of the manifold of a cut graph, incoming (`false`) or outgoing:
the ends of arcs there are at its marked points. -/
structure MarkedEnd (Γ : CutGraph W) (L : TiledSurface X x) (o : Bool) where
  /-- The surface in the manifold. -/
  incl : L.M → W.W
  isEnd : IsEnd W L.toPointedClosedManifold o incl
  /-- The strand at a marked point. -/
  strand : Fin L.marks → Γ.Strand
  strand_mem : ∀ a, (strand a).1.1 ∈ Γ.cut
  end_eq : ∀ a, (strand a).1.2 = (L.sign a == o)
  tile_eq : ∀ a, ∀ q ∈ unitTile, incl (L.tile a q) = Γ.tile (strand a).1.1 (strand a).1.2 q
  exists_strand : ∀ a ∈ Γ.cut, ∀ e, ∀ q ∈ unitTile, Γ.tile a e q ∈ range incl →
    ∃ b, (strand b).1 = (a, e)

namespace MarkedEnd

variable {Γ : CutGraph W} {L : TiledSurface X x} {o : Bool} (E : Γ.MarkedEnd L o)

theorem injective_strand : Injective E.strand := fun a b h => by
  have hq : ((1 / 2, 0) : ℝ × ℝ) ∈ unitTile := ⟨by norm_num, by norm_num⟩
  by_contra hab
  refine (L.tile_disjoint a b hab).ne_of_mem ⟨_, hq, rfl⟩ ⟨_, hq, rfl⟩ (E.isEnd.injective ?_)
  rw [E.tile_eq a _ hq, E.tile_eq b _ hq, h]

variable (c : Γ.Collar E.incl)

theorem height_mem {t : ℝ} (ht : 0 ≤ t) : c.height t ∈ Ico (0 : ℝ) (1 / 2) :=
  ⟨c.height_zero ▸ (strictMono_of_deriv_pos c.deriv_height_pos).monotone ht, c.height_lt t⟩

/-- The height in the strand at a marked point of a height in the collar. -/
def strandHeight (a : Fin L.marks) (t : ℝ) : ℝ :=
  inward (L.sign a == o) (c.height t)

theorem strandHeight_mem (a : Fin L.marks) {t : ℝ} (ht : 0 ≤ t) :
    E.strandHeight c a t ∈ Icc (0 : ℝ) 1 :=
  have h := E.height_mem c ht
  inward_mem ⟨h.1, h.2.le.trans (by norm_num)⟩

theorem map_tile (a : Fin L.marks) {q : ℝ × ℝ} (hq : q ∈ unitTile) (t : EuclideanHalfSpace 1) :
    c.map (t, L.tile a q) =
      Γ.thick (E.strand a) (q.1, E.strandHeight c a (halfLineCoord t), q.2) := by
  rw [c.map_tile _ (E.strand_mem a) _ q hq _ (E.tile_eq a q hq), E.end_eq]
  exact congrArg (fun e => Γ.arc _ e _) (E.end_eq a).symm

/-- The collar meets the graph in the strands at the marked points. -/
theorem exists_tile_eq {t : EuclideanHalfSpace 1} {m : L.M} (h : c.map (t, m) ∈ Γ.body) :
    ∃ a, ∃ q ∈ unitTile, L.tile a q = m := by
  obtain ⟨a, ha, e, q, hq, h⟩ := c.mem_tile _ _ h
  obtain ⟨b, hb⟩ := E.exists_strand a ha e q hq ⟨m, h.symm⟩
  exact ⟨b, q, hq, E.isEnd.injective (by rw [E.tile_eq b q hq, hb, ← h])⟩

theorem exists_of_map_eq {t : EuclideanHalfSpace 1} {m : L.M} {r : Γ.Strand} {p : ℝ × ℝ × ℝ}
    (hp : p ∈ box) (h : c.map (t, m) = Γ.thick r p) : ∃ a, E.strand a = r ∧
      L.tile a (p.1, p.2.2) = m ∧ p.2.1 = E.strandHeight c a (halfLineCoord t) := by
  obtain ⟨a, q, hq, rfl⟩ := E.exists_tile_eq c
    (show c.map (t, m) ∈ Γ.body from h ▸ .inr (mem_iUnion₂.2 ⟨r.1.1, r.1.2, p, hp, rfl⟩))
  rw [E.map_tile c a hq] at h
  have hq' : (q.1, E.strandHeight c a (halfLineCoord t), q.2) ∈ box :=
    ⟨hq.1, E.strandHeight_mem c a (halfLineCoord_nonneg t), hq.2⟩
  obtain rfl : E.strand a = r := by
    by_contra ha
    exact (Γ.toUpright.arc_disjoint _ _ ha).ne_of_mem (mem_image_of_mem _ hq')
      (mem_image_of_mem _ hp) h
  obtain rfl := (Γ.toUpright.isThick_arc _).injOn_box hq' hp h
  exact ⟨a, rfl, rfl, rfl⟩

theorem map_notMem_coupon (t : EuclideanHalfSpace 1) (m : L.M) (d : Fin Γ.coupons) :
    c.map (t, m) ∉ Γ.coupon d '' box := fun ⟨p, hp, h⟩ => by
  obtain ⟨a, q, hq, rfl⟩ := E.exists_tile_eq c
    (show c.map (t, m) ∈ Γ.body from h ▸ .inl (mem_iUnion.2 ⟨d, p, hp, rfl⟩))
  rw [E.map_tile c a hq] at h
  obtain ⟨top, j, hj, ht⟩ := Γ.toUpright.arc_coupon (E.strand a) d _
    ⟨hq.1, E.strandHeight_mem c a (halfLineCoord_nonneg t), hq.2⟩ p hp h.symm
  have he := (Γ.exists_legStrand_iff (e := !top)).1 ⟨⟨d, j⟩, by rw [Bool.not_not]; exact hj⟩
    (E.strand_mem a)
  have he := Bool.ne_not.1 ((E.end_eq a).symm.trans_ne he)
  have ht : inward (L.sign a == o) (c.height _) = level !top := ht
  have h₁ := (E.height_mem c (halfLineCoord_nonneg t)).2
  rw [he] at ht
  rw [← inward_inward top (c.height _), ht, inward_level] at h₁
  norm_num [level] at h₁

/-- The cylinder in the collar. -/
def cylinderMap : L.bare.cylinderCobordism.W → W.W :=
  (E.isEnd.exists_cylinder_map (L := L.bare) c.isLocalDiffeomorph c.injective c.map_zero).choose

theorem contMDiff_cylinderMap : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (E.cylinderMap c) :=
  (E.isEnd.exists_cylinder_map (L := L.bare) c.isLocalDiffeomorph c.injective
    c.map_zero).choose_spec.1

theorem injective_cylinderMap : Injective (E.cylinderMap c) :=
  (E.isEnd.exists_cylinder_map (L := L.bare) c.isLocalDiffeomorph c.injective
    c.map_zero).choose_spec.2.1

theorem isPreserving_cylinderMap :
    L.bare.cylinderCobordism.orientation.IsPreserving W.orientation (E.cylinderMap c) :=
  (E.isEnd.exists_cylinder_map (L := L.bare) c.isLocalDiffeomorph c.injective
    c.map_zero).choose_spec.2.2.1

theorem cylinderMap_slice (t : Icc (0 : ℝ) 1) (m : L.M) :
    E.cylinderMap c (L.bare.slice t m) = c.map (halfLineMk (inward o t), m) :=
  (E.isEnd.exists_cylinder_map (L := L.bare) c.isLocalDiffeomorph c.injective
    c.map_zero).choose_spec.2.2.2 t m

theorem inward_turned (ε : Bool) (t : ℝ) : inward o (turned ε t) = inward (ε == o) t := by
  cases o <;> cases ε <;> simp [inward, turned]

/-- The height in the strand at a marked point of a height in the segment over it. -/
def stubHeight (a : Fin L.marks) (t : ℝ) : ℝ :=
  E.strandHeight c a (inward (L.sign a == o) t)

theorem cylinderMap_posts (a : Fin L.marks) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    E.cylinderMap c (L.posts.arc a p) = Γ.thick (E.strand a) (lift (E.stubHeight c a) p) := by
  have ht := turned_mem (ε := L.sign a) hp.2.1
  refine (E.cylinderMap_slice c _ _).trans ((E.map_tile c a (q := (p.1, p.2.2))
    ⟨hp.1, hp.2.2⟩ _).trans ?_)
  rw [projIcc_of_mem _ ht, halfLineCoord_mk_of_nonneg (inward_mem ht).1, inward_turned]
  rfl

/-- **The segments over the marked points as ends of arcs.** -/
def stubs : UprightGraph.Stubs L.uprightPosts Γ.toUpright where
  map := E.cylinderMap c
  contMDiff_map := E.contMDiff_cylinderMap c
  injective_map := E.injective_cylinderMap c
  isPreserving_map := E.isPreserving_cylinderMap c
  arc := E.strand
  injective_arc := E.injective_strand
  tip a := L.sign a == o
  notMem_range a h := Γ.exists_legStrand_iff.1 h (E.strand_mem a) (E.end_eq a)
  mem_range a := by
    have h := (Γ.exists_legStrand_iff (r := E.strand a) (e := !(L.sign a == o))).2 fun _ =>
      (E.end_eq a).trans_ne (Bool.not_ne_self _).symm
    rwa [Bool.not_not] at h
  height := E.stubHeight c
  contDiff_height a := (contDiff_inward _).comp (c.contDiff_height.comp (contDiff_inward _))
  deriv_height_pos a t := by
    have h := (hasDerivAt_inward (L.sign a == o) _).comp t
      ((c.contDiff_height.differentiable (by simp) _).hasDerivAt.comp t
        (hasDerivAt_inward (L.sign a == o) t))
    refine lt_of_lt_of_eq (c.deriv_height_pos (inward (L.sign a == o) t)) (Eq.trans ?_ h.deriv.symm)
    cases L.sign a == o <;> simp
  height_tip a := by
    show inward _ (c.height (inward _ _)) = _
    rw [inward_level, Bool.xor_self, show c.height (level false) = level false from c.height_zero,
      inward_level, Bool.xor_false]
  height_lt a := by
    show inward _ (inward _ (c.height _)) < _
    rw [inward_inward]
    exact c.height_lt _
  map_arc a p hp := E.cylinderMap_posts c a hp
  exists_of_map_eq v r p hp h := by
    obtain ⟨⟨t, m⟩, rfl⟩ : ∃ q : Icc (0 : ℝ) 1 × L.M, L.bare.slice q.1 q.2 = v :=
      ⟨FurtherTheory.GraphHQFT.pair (M := L.bare) v, rfl⟩
    obtain ⟨a, rfl, rfl, -⟩ := E.exists_of_map_eq c hp ((E.cylinderMap_slice c t m).symm.trans h)
    refine ⟨a, rfl, (p.1, turned (L.sign a) t, p.2.2), ⟨hp.1, turned_mem t.2, hp.2.2⟩, ?_⟩
    show L.bare.slice (projIcc 0 1 zero_le_one (turned _ (turned _ _))) _ = _
    rw [turned_turned, projIcc_val]
  map_notMem v := by
    obtain ⟨⟨t, m⟩, rfl⟩ : ∃ q : Icc (0 : ℝ) 1 × L.M, L.bare.slice q.1 q.2 = v :=
      ⟨FurtherTheory.GraphHQFT.pair (M := L.bare) v, rfl⟩
    rw [E.cylinderMap_slice]
    exact E.map_notMem_coupon c _ m

end MarkedEnd

end FurtherTheorems.GraphHQFT.CutGraph

end

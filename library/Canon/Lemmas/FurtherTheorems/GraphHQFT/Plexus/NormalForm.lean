/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.Labels

/-!
# Presentations in normal form

A presentation in which each half of an arc crosses two edges of the skeleton is a presentation by a
plexus, if the vertices behind the coupons come before those in front of them.

## Main definitions

* `FurtherTheory.GraphHQFT.StateSumPresentation.toPlexusPresentation`

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.IsLabel.toPlexusPresentation`: the labels of the
  faces are the same.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {d : ℕ}

/-- A simplex is given by its vertices. -/
theorem Simplex.ext_vertex {s t : T.Simplex d} (h : ∀ i, s.vertex i = t.vertex i) : s = t := by
  refine Subtype.ext (Finset.coe_injective ?_)
  rw [← Finset.range_orderEmbOfFin s.1 s.2.2, ← Finset.range_orderEmbOfFin t.1 t.2.2]
  exact congrArg range (funext h)

/-- Two vertices of a simplex are the vertices of an edge. -/
theorem exists_edge {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {u v : Fin T.numVertices} (hu : u ∈ s) (hv : v ∈ s) (h : u < v) :
    ∃ e : T.Simplex 1, e.vertex 0 = u ∧ e.vertex 1 = v := by
  let e : T.Simplex 1 := ⟨{u, v}, (T.complex.isRelLowerSet_faces hs).2
    (Finset.insert_subset hu (Finset.singleton_subset_iff.2 hv)) (Finset.insert_nonempty ..),
    Finset.card_pair h.ne⟩
  have h₁ := Finset.orderEmbOfFin_unique (s := e.1) e.2.2 (f := ![u, v])
    (fun i => by fin_cases i <;> simp [e]) (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all)
  exact ⟨e, (congrFun h₁ 0).symm, (congrFun h₁ 1).symm⟩

end TriangulationB

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : StateSumPresentation P)

/-- The vertices behind and in front of an arc or a coupon are those of an edge. -/
theorem exists_edge (h : ∀ c, Q.back (.inr c) < Q.front (.inr c)) (e : P.graph.Stratum) :
    ∃ s : Q.T.Simplex 1, s.vertex 0 = Q.back e ∧ s.vertex 1 = Q.front e := by
  obtain r | c := e
  · obtain ⟨l, hl⟩ := Q.exists_tip_eq r true
    obtain rfl : l.tip.1 = r := congrArg Prod.fst hl
    have hf := Q.far_vertex l
    have hm := (Q.far l).vertex.strictMono
    have hmem : ∀ i, (Q.far l).vertex i ∈ (Q.far l).1 := fun i => Finset.orderEmbOfFin_mem _ _ _
    by_cases hr : Q.rises l
    · simp only [hr, if_true] at hf
      have h₁ := hmem 1
      have h₂ := hmem 2
      have h₃ := hm (show (1 : Fin 3) < 2 by decide)
      simp only [hf] at h₁ h₂ h₃
      exact TriangulationB.exists_edge (Q.far l).2.1 h₁ h₂ h₃
    · simp only [hr] at hf
      have h₁ := hmem 0
      have h₂ := hmem 1
      have h₃ := hm (show (0 : Fin 3) < 1 by decide)
      simp only [hf] at h₁ h₂ h₃
      exact TriangulationB.exists_edge (Q.far l).2.1 h₁ h₂ h₃
  · obtain ⟨h₁, h₂⟩ := Q.coupon_pos c (1 / 2, 1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨s, hs, h₃⟩ := mem_iUnion₂.1
      (Q.T.toHomeomorph.symm (P.graph.coupon c (1 / 2, 1 / 2, 0))).2
    exact TriangulationB.exists_edge hs (by_contra fun hn => h₁.ne' (h₃.2 _ hn))
      (by_contra fun hn => h₂.ne' (h₃.2 _ hn)) (h c)

/-- The vertex behind a coupon with arcs comes before the one in front of it. -/
theorem back_lt_front (l : P.graph.Leg) : Q.back (.inr l.1) < Q.front (.inr l.1) := by
  have h := (Q.near l).vertex.strictMono (show (0 : Fin 3) < 2 by decide)
  rw [Q.near_vertex] at h
  split at h <;> exact h

variable {Q} in
/-- An edge between the vertices of another one is equal to it. -/
theorem eq_of_vertex {s t : Q.T.Simplex 1} (h₀ : s.vertex 0 = t.vertex 0)
    (h₁ : s.vertex 1 = t.vertex 1) : s = t :=
  TriangulationB.Simplex.ext_vertex fun i => by fin_cases i <;> assumption

/-- A presentation in normal form is a presentation by a plexus. -/
def toPlexusPresentation (h : ∀ c, Q.back (.inr c) < Q.front (.inr c)) : PlexusPresentation P where
  boundary_eq := Q.boundary_eq
  T := Q.T
  isOfClass := Q.isOfClass
  sign := Q.sign
  isFundamentalCycle := Q.isFundamentalCycle
  vertex_mem := Q.vertex_mem
  edge e := (Q.exists_edge h e).choose
  vertex_back e := by rw [(Q.exists_edge h e).choose_spec.1, Q.vertex_back]
  vertex_front e := by rw [(Q.exists_edge h e).choose_spec.2, Q.vertex_front]
  coupon_pos c q hq i := by
    fin_cases i
    · simpa [(Q.exists_edge h (.inr c)).choose_spec.1] using (Q.coupon_pos c q hq).1
    · simpa [(Q.exists_edge h (.inr c)).choose_spec.2] using (Q.coupon_pos c q hq).2
  number _ := 2
  strip l := ![(Q.near l, Q.rises l), (Q.far l, !Q.rises l)]
  isRow l := by
    have hn := Q.near_vertex l
    have hf := Q.far_vertex l
    have hc := (Q.exists_edge h (.inr l.1)).choose_spec
    have hr := (Q.exists_edge h (.inl l.tip.1)).choose_spec
    generalize (Q.exists_edge h (.inr l.1)).choose = a, (Q.exists_edge h (.inl l.tip.1)).choose = b
      at hc hr ⊢
    refine ⟨![a, (Q.far l).face 1, b], rfl, rfl, fun i => ?_⟩
    by_cases h' : Q.rises l <;> simp only [h', if_true, if_false, Bool.false_eq_true] at hn hf <;>
    fin_cases i <;> refine ⟨eq_of_vertex ?_ ?_, eq_of_vertex ?_ ?_⟩ <;>
    simp [h', TriangulationB.Simplex.face_vertex, hn, hf, hc.1, hc.2, hr.1, hr.2, Fin.succAbove]
  strip_eq l := by
    rw [Q.strip_eq]
    ext
    simp
  map := Q.map
  map_vertex := Q.map_vertex
  point := Q.point
  track := Q.track
  track_map := Q.track_map

variable {Q} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The labels of the faces are the same. -/
theorem IsLabel.toPlexusPresentation (h : ∀ c, Q.back (.inr c) < Q.front (.inr c))
    {s : Q.T.Simplex 3} {i : Fin 4} {j : Fin 3} {a : G}
    (ha : Q.IsLabel φ (Quot.mk _ (Q.side s i, j)) a) :
    (Q.toPlexusPresentation h).IsLabel φ (Quot.mk _ ((Q.toPlexusPresentation h).side s i, j)) a := by
  have hv : ∀ k, ((s.face i).face j).vertex k ∈ s.1 := fun k =>
    Finset.erase_subset _ _ (Finset.erase_subset _ _ (Finset.orderEmbOfFin_mem _ _ k))
  obtain ⟨b, hb, -⟩ := existsUnique_isValue φ s (hv 1) (hv 0)
  obtain rfl := (existsUnique_isLabel φ _).unique ha ⟨s, i, j, rfl, hb⟩
  exact ⟨s, i, j, rfl, hb⟩

end FurtherTheory.GraphHQFT.StateSumPresentation

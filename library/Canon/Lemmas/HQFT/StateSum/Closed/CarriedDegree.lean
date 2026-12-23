/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Degrees along a carried map of triangulations

Let `c` be a map of the realisations of two triangulations of a space under which their
homeomorphisms are homotopic.  For points `p u` whose segments `c` carries face to face, the
degrees at vertices `b u` of the faces of their images are those at vertices `a u` of their
faces, up to a gauge.

* `HQFT.StateSum.exists_gauge_edgeDegree_of_homotopy`,
  `HQFT.StateSum.exists_gauge_edgeDegree_of_carried`.
-/

open AbstractSimplicialComplex

universe u w' v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {M : Type u} [TopologicalSpace M]

/-- Three squares of paths in a row make a rectangle. -/
theorem homotopic_squares {a a' p p' q q' b b' : M} {e : Path a a'} {A : Path a p}
    {A' : Path a' p'} {L : Path p p'} {t : Path p q} {t' : Path p' q'} {L' : Path q q'}
    {B : Path q b} {B' : Path q' b'} {e' : Path b b'} (h₁ : (e.trans A').Homotopic (A.trans L))
    (h₂ : (L.trans t').Homotopic (t.trans L')) (h₃ : (L'.trans B').Homotopic (B.trans e')) :
    (e.trans (A'.trans (t'.trans B'))).Homotopic ((A.trans (t.trans B)).trans e') := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ h₃ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc] at *
  rw [← Path.Homotopic.Quotient.trans_assoc, h₁, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk L), h₂,
    Path.Homotopic.Quotient.trans_assoc, h₃]

/-- Across a map of the realisations under a given homotopy of the homeomorphisms, and points
whose segments it carries face to face, degrees change by a gauge; at a vertex that stays where
it is throughout the homotopy the gauge is that of the constant path. -/
theorem exists_gauge_edgeDegree_of_homotopy {T T' : TriangulationB M}
    {c : C(T'.complex.stdRealization, T.complex.stdRealization)}
    (H : ContinuousMap.Homotopy (T'.toHomeomorph : C(T'.complex.stdRealization, M))
      ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp c))
    (g : C(M, X)) (path' : ∀ v, Path (g (T'.vertex v)) x) (path : ∀ v, Path (g (T.vertex v)) x)
    {U : Type*} (a : U → Fin T'.numVertices) (b : U → Fin T.numVertices)
    (p : U → T'.complex.stdRealization)
    (hp : ∀ u, ∃ s ∈ T'.complex.faces, ∃ t ∈ T.complex.faces, a u ∈ s ∧ b u ∈ t ∧
      (p u : Fin T'.numVertices → ℝ) ∈ closedFace s ∧
        (c (p u) : Fin T.numVertices → ℝ) ∈ closedFace t) :
    ∃ l : U → G, (∀ u w, (∃ s ∈ T'.complex.faces, ∃ t ∈ T.complex.faces,
        (a u ∈ s ∧ a w ∈ s) ∧ (b u ∈ t ∧ b w ∈ t) ∧
        ((p u : Fin T'.numVertices → ℝ) ∈ closedFace s ∧
          (p w : Fin T'.numVertices → ℝ) ∈ closedFace s) ∧
        ∀ y : T'.complex.stdRealization,
          (y : Fin T'.numVertices → ℝ) ∈ segment ℝ (p u : Fin T'.numVertices → ℝ) (p w) →
            (c y : Fin T.numVertices → ℝ) ∈ closedFace t) →
      edgeDegree φ T g path (b u) (b w) =
        l w * edgeDegree φ T' g path' (a u) (a w) * (l u)⁻¹) ∧
      ∀ u (h : T'.vertex (a u) = T.vertex (b u)), p u = T'.complex.vertex (a u) →
        c (p u) = T.complex.vertex (b u) → (∀ t, H (t, p u) = T'.vertex (a u)) →
          l u = (holonomy φ g (path' (a u)) (path (b u)) ((Path.refl _).cast rfl h.symm))⁻¹ := by
  classical
  have line : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)},
      s ∈ K.faces → ∀ {y z : K.stdRealization}, (y : Fin n → ℝ) ∈ closedFace s →
        (z : Fin n → ℝ) ∈ closedFace s →
        ∃ q : Path y z, ∀ t, (q t : Fin n → ℝ) ∈ closedFace s ∧
          (q t : Fin n → ℝ) ∈ segment ℝ (y : Fin n → ℝ) z := fun {n K s} hs {y z} hy hz => by
    have hmem : ∀ t : unitInterval, (1 - (t : ℝ)) • (y : Fin n → ℝ) + (t : ℝ) • (z : Fin n → ℝ) ∈
        closedFace s := fun t =>
      convex_closedFace s hy hz (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)
    exact ⟨K.linePath y z fun t => closedFace_subset_realization K hs (hmem t), fun t =>
      ⟨hmem t, 1 - t, t, sub_nonneg.mpr t.2.2, t.2.1, sub_add_cancel _ _, rfl⟩⟩
  have hvertex : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {s : Finset (Fin n)} {v},
      v ∈ s → (K.vertex v : Fin n → ℝ) ∈ closedFace s := fun {n K s v} hv => by
    rw [coe_vertex]
    exact single_mem_closedFace hv
  choose s hs t ht has hbt hps hct using hp
  choose A hA using fun u => line (hs u) (hvertex (has u)) (hps u)
  choose B hB using fun u => line (ht u) (hct u) (hvertex (hbt u))
  let γ : ∀ u, Path (T'.vertex (a u)) (T.vertex (b u)) := fun u =>
    ((A u).map T'.toHomeomorph.continuous).trans
      ((H.evalAt (p u)).trans ((B u).map T.toHomeomorph.continuous))
  refine ⟨fun u => (holonomy φ g (path' (a u)) (path (b u)) (γ u))⁻¹, fun u w => ?_,
    fun u h hpu hcu hH => congrArg _ (holonomy_congr φ g (.refl _) (.refl _) ?_)⟩
  swap
  · refine (congrArg (fun q => Path.Homotopic (γ u) q) (Path.ext (funext fun t => ?_))).mp (.refl _)
    have h₀ : ∀ t, T'.toHomeomorph (A u t) = T'.vertex (a u) := fun t => by
      have hA' : (A u t : Fin T'.numVertices → ℝ) ∈
          segment ℝ (T'.complex.vertex (a u) : Fin T'.numVertices → ℝ) (p u) := (hA u t).2
      rw [show (p u : Fin T'.numVertices → ℝ) = T'.complex.vertex (a u) from congrArg Subtype.val hpu,
        segment_same] at hA'
      rw [show A u t = T'.complex.vertex (a u) from Subtype.ext hA']
      rfl
    have h₂ : ∀ t, T.toHomeomorph (B u t) = T'.vertex (a u) := fun t => by
      have hB' : (B u t : Fin T.numVertices → ℝ) ∈
          segment ℝ (c (p u) : Fin T.numVertices → ℝ) (T.complex.vertex (b u)) := (hB u t).2
      rw [show (c (p u) : Fin T.numVertices → ℝ) = T.complex.vertex (b u) from
        congrArg Subtype.val hcu, segment_same] at hB'
      rw [show B u t = T.complex.vertex (b u) from Subtype.ext hB', h]
      rfl
    have hconst : ∀ {y z w m : M} (r : Path y z) (r' : Path z w), (∀ t, r t = m) →
        (∀ t, r' t = m) → ∀ t, r.trans r' t = m := fun r r' hr hr' t => by
      rw [Path.trans_apply]
      split_ifs
      exacts [hr _, hr' _]
    exact hconst _ _ h₀ (hconst _ _ hH h₂) t
  rintro ⟨σ', hσ', σ, hσ, ⟨hau, haw⟩, ⟨hbu, hbw⟩, ⟨hpu, hpw⟩, hcσ⟩
  obtain ⟨L, hL⟩ := line hσ' hpu hpw
  have hcu := hcσ (p u) (left_mem_segment ℝ _ _)
  have hcw := hcσ (p w) (right_mem_segment ℝ _ _)
  have he' : {a u, a w} ∈ T'.complex.faces := T'.down_closed _ hσ' _
    (Finset.insert_subset hau (Finset.singleton_subset_iff.2 haw)) (Finset.insert_nonempty _ _)
  have he : {b u, b w} ∈ T.complex.faces := T.down_closed _ hσ _
    (Finset.insert_subset hbu (Finset.singleton_subset_iff.2 hbw)) (Finset.insert_nonempty _ _)
  -- the paths between two points of a face are homotopic, so those in the own faces can be moved
  have hedge : ∀ {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {v v' : Fin n} {s : Finset (Fin n)}
      (h), v ∈ s → v' ∈ s → ∀ t,
        (K.linePath (K.vertex v) (K.vertex v') h t : Fin n → ℝ) ∈ closedFace s :=
    fun {n K v v' s} h hv hv' t => by
      rw [linePath_apply]
      exact convex_closedFace s (hvertex hv) (hvertex hv') (sub_nonneg.mpr t.2.2) t.2.1
        (sub_add_cancel _ _)
  have hown : ∀ {n : ℕ} {s : Finset (Fin n)} {y z r : Fin n → ℝ},
      y ∈ closedFace s → z ∈ closedFace s → r ∈ segment ℝ y z → r ∈ closedFace s :=
    fun {n s y z r} hy hz hr => (convex_closedFace s).segment_subset hy hz hr
  have h₁ : ((T'.complex.linePath (T'.complex.vertex (a u)) (T'.complex.vertex (a w))
        (T'.segment_vertex_mem_realization he')).trans (A w)).Homotopic ((A u).trans L) :=
    T'.complex.homotopic_of_mem_closedFace hσ' _ _
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hedge _ hau haw _, hown (s := σ') (hvertex haw) hpw (hA w _).2])
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hown (s := σ') (hvertex hau) hpu (hA u _).2, (hL _).1])
  have h₂ : ((L.map c.continuous).trans (B w)).Homotopic ((B u).trans
      (T.complex.linePath (T.complex.vertex (b u)) (T.complex.vertex (b w))
        (T.segment_vertex_mem_realization he))) :=
    T.complex.homotopic_of_mem_closedFace hσ _ _
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hcσ _ (hL _).2, hown (s := σ) hcw (hvertex hbw) (hB w _).2])
      (fun t => by
        rw [Path.trans_apply]
        split_ifs
        exacts [hown (s := σ) hcu (hvertex hbu) (hB u _).2, hedge _ hbu hbw _])
  have key : ((T'.edgePath he').trans (γ w)).Homotopic ((γ u).trans (T.edgePath he)) := by
    have k₁ := h₁.map (T'.toHomeomorph : C(T'.complex.stdRealization, M))
    have k₂ := h₂.map (T.toHomeomorph : C(T.complex.stdRealization, M))
    rw [Path.map_trans, Path.map_trans] at k₁ k₂
    exact homotopic_squares k₁ (Path.Homotopic.map_trans_evalAt H L) k₂
  have hol := holonomy_congr φ g (.refl (path' (a u))) (.refl (path (b w))) key
  rw [holonomy_trans φ g _ (path' (a w)), holonomy_trans φ g _ (path (b u))] at hol
  rw [edgeDegree_of_mem φ T g path he, edgeDegree_of_mem φ T' g path' he']
  have hh := congrArg (·⁻¹) hol
  simp only [mul_inv_rev] at hh
  rw [inv_inv, hh, mul_assoc, inv_mul_cancel, mul_one]

/-- Across a map of the realisations under which the homeomorphisms are homotopic, and points
whose segments it carries face to face, degrees change by a gauge. -/
theorem exists_gauge_edgeDegree_of_carried {T T' : TriangulationB M}
    {c : C(T'.complex.stdRealization, T.complex.stdRealization)}
    (hH : ContinuousMap.Homotopic (T'.toHomeomorph : C(T'.complex.stdRealization, M))
      ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp c))
    (g : C(M, X)) (path' : ∀ v, Path (g (T'.vertex v)) x) (path : ∀ v, Path (g (T.vertex v)) x)
    {U : Type*} (a : U → Fin T'.numVertices) (b : U → Fin T.numVertices)
    (p : U → T'.complex.stdRealization)
    (hp : ∀ u, ∃ s ∈ T'.complex.faces, ∃ t ∈ T.complex.faces, a u ∈ s ∧ b u ∈ t ∧
      (p u : Fin T'.numVertices → ℝ) ∈ closedFace s ∧
        (c (p u) : Fin T.numVertices → ℝ) ∈ closedFace t) :
    ∃ l : U → G, ∀ u w, (∃ s ∈ T'.complex.faces, ∃ t ∈ T.complex.faces,
        (a u ∈ s ∧ a w ∈ s) ∧ (b u ∈ t ∧ b w ∈ t) ∧
        ((p u : Fin T'.numVertices → ℝ) ∈ closedFace s ∧
          (p w : Fin T'.numVertices → ℝ) ∈ closedFace s) ∧
        ∀ y : T'.complex.stdRealization,
          (y : Fin T'.numVertices → ℝ) ∈ segment ℝ (p u : Fin T'.numVertices → ℝ) (p w) →
            (c y : Fin T.numVertices → ℝ) ∈ closedFace t) →
      edgeDegree φ T g path (b u) (b w) =
        l w * edgeDegree φ T' g path' (a u) (a w) * (l u)⁻¹ := by
  obtain ⟨H⟩ := hH
  exact (exists_gauge_edgeDegree_of_homotopy φ H g path' path a b p hp).imp fun _ h => h.1

end HQFT.StateSum

end

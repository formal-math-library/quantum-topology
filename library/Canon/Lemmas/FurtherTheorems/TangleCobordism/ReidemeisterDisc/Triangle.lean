/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MoveCrossings

/-!
# The three arcs of a triangle, numbered

The third Reidemeister move changes a disc with three arcs that cross in pairs.  Here the arcs are
numbered from the top to the bottom, so that statements about one of them need one proof.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsLayered`: three numbered arcs in an open region.

## Main results

* `FurtherTheorems.TangleCobordism.isLayered_of_slidesTriangle`: those of a third move.
* `FurtherTheorems.TangleCobordism.IsLayered.exists_eq_of_mem_crossings`: the crossings on an arc.
-/

open Set Diagram Diagram.PlaneDiagram

namespace FurtherTheorems.TangleCobordism

variable {n : ℕ}

/-- Over the open region `V` the diagram `D` consists of the three open arcs from `A m` to `B m` of
the circles `I m`.  The arc `m` crosses the arc `l` at the parameter `P m l`, above it if `m <
l`. -/
structure IsLayered (D : PlaneDiagram n) (V : Set (EuclideanSpace ℝ (Fin 2))) (I : Fin 3 → Fin n)
    (A B : Fin 3 → ℝ) (P : Fin 3 → Fin 3 → ℝ) : Prop where
  /-- The arcs are all that there is over the region. -/
  mem_iff : ∀ j u, D j u ∈ V ↔ ∃ m, InArc (I m) (A m) (B m) j u
  /-- An arc does not cross itself. -/
  self : ∀ m, D.arcSelfMeet (I m) (A m) (B m) = ∅
  /-- Two arcs cross once. -/
  meet : ∀ {m l}, m ≠ l → D.arcMeet (I m) (A m) (B m) (I l) (A l) (B l) = {(P m l, P l m)}
  /-- The crossings are in the region. -/
  mem : ∀ {m l}, m ≠ l → D (I m) (P m l) ∈ V
  /-- At a crossing there are two different points of the circles. -/
  not_sameParam : ∀ {m l}, m ≠ l → ¬ SameParam (I m) (I l) (P m l) (P l m)
  /-- The arcs are numbered from the top to the bottom. -/
  isOver : ∀ {m l}, m < l → D.IsOver (I m) (P m l)

/-- The parameters at which three arcs cross, from the pairs `x` of the first and the second arc,
`y` of the first and the third, and `z` of the second and the third. -/
def crossingParameters (x y z : ℝ × ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![0, x.1, y.1], ![x.2, 0, z.1], ![y.2, z.2, 0]]

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n}
  {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- The three arcs of the first diagram of a third move. -/
theorem isLayered_of_slidesTriangle
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') :
    IsLayered D (Metric.ball c r) ![i, j, k] ![a, a', a''] ![b, b', b'']
      (crossingParameters x y z) := by
  have swap : ∀ {i j : Fin n} {a b a' b' : ℝ} {p : ℝ × ℝ}, D.arcMeet i a b j a' b' = {p} →
      D.arcMeet j a' b' i a b = {p.swap} := fun {i j a b a' b' p} h => by
    ext q
    have h1 := Set.ext_iff.1 h q.swap
    simp only [mem_singleton_iff] at h1 ⊢
    rw [← Prod.swap_inj, Prod.swap_swap, ← h1]
    exact ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  have swap' : ∀ {i j : Fin n} {s t : ℝ}, ¬ SameParam i j s t → ¬ SameParam j i t s :=
    fun h h' => h h'.symm
  refine ⟨fun l u => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.2.1.1.2]
    simp [Fin.exists_fin_succ]
  · exact fun
      | 0 => h.2.1.2.1
      | 1 => h.2.1.2.2.1
      | 2 => h.2.1.2.2.2.1
  · exact fun {m l} => match m, l with
      | 0, 0 | 1, 1 | 2, 2 => fun h => absurd rfl h
      | 0, 1 => fun _ => h.2.1.2.2.2.2.1
      | 0, 2 => fun _ => h.2.1.2.2.2.2.2.1
      | 1, 2 => fun _ => h.2.1.2.2.2.2.2.2.1
      | 1, 0 => fun _ => swap h.2.1.2.2.2.2.1
      | 2, 0 => fun _ => swap h.2.1.2.2.2.2.2.1
      | 2, 1 => fun _ => swap h.2.1.2.2.2.2.2.2.1
  · exact fun {m l} => match m, l with
      | 0, 0 | 1, 1 | 2, 2 => fun h => absurd rfl h
      | 0, 1 => fun _ => h.apply_top_middle_mem_ball
      | 0, 2 => fun _ => h.apply_top_bottom_mem_ball
      | 1, 2 => fun _ => h.apply_middle_bottom_mem_ball
      | 1, 0 => fun _ => h.2.1.mem_top_middle.2.2 ▸ h.apply_top_middle_mem_ball
      | 2, 0 => fun _ => h.2.1.mem_top_bottom.2.2 ▸ h.apply_top_bottom_mem_ball
      | 2, 1 => fun _ => h.2.1.mem_middle_bottom.2.2 ▸ h.apply_middle_bottom_mem_ball
  · exact fun {m l} => match m, l with
      | 0, 0 | 1, 1 | 2, 2 => fun h => absurd rfl h
      | 0, 1 => fun _ => h.not_sameParam_top_middle
      | 0, 2 => fun _ => h.not_sameParam_top_bottom
      | 1, 2 => fun _ => h.not_sameParam_middle_bottom
      | 1, 0 => fun _ => swap' h.not_sameParam_top_middle
      | 2, 0 => fun _ => swap' h.not_sameParam_top_bottom
      | 2, 1 => fun _ => swap' h.not_sameParam_middle_bottom
  · exact fun {m l} => match m, l with
      | 0, 1 => fun _ => h.2.1.2.2.2.2.2.2.2.1
      | 0, 2 => fun _ => h.2.1.2.2.2.2.2.2.2.2.1
      | 1, 2 => fun _ => h.2.1.2.2.2.2.2.2.2.2.2
      | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => fun h => absurd h (by decide)

/-- Along each arc the two crossings change their order in a third move. -/
theorem order_of_slidesTriangle
    (h : SlidesTriangle D D' c r i j k a b a' b' a'' b'' x y z x' y' z') {m l q : Fin 3}
    (hml : m ≠ l) (hmq : m ≠ q) (hlq : l ≠ q) :
    crossingParameters x y z m l < crossingParameters x y z m q ∧
        crossingParameters x' y' z' m q < crossingParameters x' y' z' m l ∨
      crossingParameters x y z m q < crossingParameters x y z m l ∧
        crossingParameters x' y' z' m l < crossingParameters x' y' z' m q :=
  match m, l, q with
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => absurd rfl hml
  | 0, 1, 0 | 0, 2, 0 | 1, 0, 1 | 1, 2, 1 | 2, 0, 2 | 2, 1, 2 => absurd rfl hmq
  | 0, 1, 1 | 0, 2, 2 | 1, 0, 0 | 1, 2, 2 | 2, 0, 0 | 2, 1, 1 => absurd rfl hlq
  | 0, 1, 2 => h.2.2.2.1
  | 0, 2, 1 => h.2.2.2.1.symm
  | 1, 0, 2 => h.2.2.2.2.1
  | 1, 2, 0 => h.2.2.2.2.1.symm
  | 2, 0, 1 => h.2.2.2.2.2
  | 2, 1, 0 => h.2.2.2.2.2.symm

namespace IsLayered

variable {V : Set (EuclideanSpace ℝ (Fin 2))} {I : Fin 3 → Fin n} {A B : Fin 3 → ℝ}
  {P : Fin 3 → Fin 3 → ℝ} (h : IsLayered D V I A B P)
include h

/-- Two arcs cross at the given parameters. -/
theorem mem_arcMeet {m l : Fin 3} (hml : m ≠ l) :
    (P m l, P l m) ∈ D.arcMeet (I m) (A m) (B m) (I l) (A l) (B l) := by
  rw [h.meet hml]
  exact mem_singleton _

/-- The inner points of an arc are those over the region. -/
theorem mem_iff_mem_Ioo {m : Fin 3} {u : ℝ} (hu : u ∈ Icc (A m) (B m)) :
    D (I m) u ∈ V ↔ u ∈ Ioo (A m) (B m) := by
  refine (h.mem_iff _ _).trans ⟨fun ⟨l, hl⟩ => ?_, fun hu => ⟨m, inArc_of_mem hu⟩⟩
  obtain ⟨v, hv, hs⟩ := hl.exists_sameParam
  by_cases hml : m = l
  · subst hml
    rwa [eq_of_sameParam_of_mem_Icc (lt_add_two_pi_of_arcSelfMeet_eq_empty (h.self m)) hu
      (Ioo_subset_Icc_self hv) hs]
  · have h1 : (u, v) ∈ D.arcMeet (I m) (A m) (B m) (I l) (A l) (B l) :=
      ⟨hu, Ioo_subset_Icc_self hv, D.apply_eq_of_sameParam hs⟩
    rw [h.meet hml, mem_singleton_iff, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact absurd hs (h.not_sameParam hml)

/-- The crossings on an arc are inner points of it. -/
theorem mem_Ioo {m l : Fin 3} (hml : m ≠ l) : P m l ∈ Ioo (A m) (B m) :=
  (h.mem_iff_mem_Ioo (h.mem_arcMeet hml).1).1 (h.mem hml)

/-- The ends of an arc are not over the region. -/
theorem notMem (m : Fin 3) : D (I m) (A m) ∉ V ∧ D (I m) (B m) ∉ V := by
  obtain ⟨l, hl⟩ := exists_ne m
  have h1 := h.mem_Ioo hl.symm
  have h2 := (h1.1.trans h1.2).le
  exact ⟨fun h3 => ((h.mem_iff_mem_Ioo (left_mem_Icc.2 h2)).1 h3).1.false,
    fun h3 => ((h.mem_iff_mem_Ioo (right_mem_Icc.2 h2)).1 h3).2.false⟩

/-- The crossings on an arc are those with the two others. -/
theorem exists_eq_of_mem_crossings {m : Fin 3} {u : ℝ} (hu : u ∈ Ioo (A m) (B m))
    (hc : D (I m) u ∈ D.crossings) : ∃ l, m ≠ l ∧ u = P m l := by
  obtain ⟨j, v, hv, hne⟩ : ∃ j v, D j v = D (I m) u ∧ ¬ SameParam (I m) j u v := by
    obtain ⟨i, j, s, t, hs, ht, hne⟩ := hc
    by_cases h1 : SameParam (I m) i u s
    · exact ⟨j, t, ht, fun h2 => hne (h1.symm.trans h2)⟩
    · exact ⟨i, s, hs, h1⟩
  obtain ⟨l, hl⟩ := (h.mem_iff j v).1 (hv ▸ (h.mem_iff_mem_Ioo (Ioo_subset_Icc_self hu)).2 hu)
  by_cases hml : m = l
  · subst hml
    obtain ⟨q, hq, -⟩ :=
      D.exists_mem_arcSelfMeet_of_onArc (inArc_of_mem hu).onArc hl.onArc hne rfl hv
    rw [h.self m] at hq
    exact hq.elim
  · obtain ⟨w, hw, hs⟩ := hl.exists_sameParam
    have h1 : (u, w) ∈ D.arcMeet (I m) (A m) (B m) (I l) (A l) (B l) :=
      ⟨Ioo_subset_Icc_self hu, Ioo_subset_Icc_self hw, hv.symm.trans (D.apply_eq_of_sameParam hs)⟩
    rw [h.meet hml, mem_singleton_iff, Prod.mk.injEq] at h1
    exact ⟨l, hml, h1.1⟩

/-- The arcs of a diagram whose curves are numbered in another way. -/
theorem renumber {k : ℕ} {E : PlaneDiagram k} (e : Fin n ≃ Fin k) (he : ∀ i t, E (e i) t = D i t)
    (ho : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t → (E.IsOver (e i) s ↔ D.IsOver i s)) :
    IsLayered E V (e ∘ I) A B P := by
  have hs : ∀ {i j s t}, SameParam (e i) (e j) s t ↔ SameParam i j s t := by
    simp [SameParam, e.injective.eq_iff]
  have hm : ∀ i a b j a' b', E.arcMeet (e i) a b (e j) a' b' = D.arcMeet i a b j a' b' := by
    simp [arcMeet, he]
  refine ⟨fun j u => ?_, fun m => ?_, fun {m l} hml => (hm _ _ _ _ _ _).trans (h.meet hml),
    fun hml => (he _ _).symm ▸ h.mem hml, fun hml => mt hs.1 (h.not_sameParam hml),
    fun {m l} hml => (ho _ _ _ _ (h.mem_arcMeet hml.ne).2.2 (h.not_sameParam hml.ne)).2
      (h.isOver hml)⟩
  · obtain ⟨i, rfl⟩ := e.surjective j
    rw [he, h.mem_iff]
    simp [InArc, e.injective.eq_iff]
  · simpa [arcSelfMeet, he] using h.self m

end IsLayered

end FurtherTheorems.TangleCobordism

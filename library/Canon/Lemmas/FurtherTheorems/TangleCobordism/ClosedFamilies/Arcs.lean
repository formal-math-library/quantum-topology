/-
Arcs of tangles in discs, seen on links.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Places

/-!
# Arcs of tangles and of links

Where a tangle lies on a link, a disc of the plane contains the same arcs of both diagrams, with the
same double points.

## Main results

* `FurtherTheorems.TangleCobordism.LiesOn.meetsDisc`
* `FurtherTheorems.TangleCobordism.LiesOn.arcSelfMeet_eq`,
  `FurtherTheorems.TangleCobordism.LiesOn.arcMeet_eq`
-/

open Set Diagram
open scoped Manifold ContDiff

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace planeEquiv familyDomain)
open PlaneDiagram (OnArc InArc)
open FurtherTheorems.TangleMovie (disc openDisc SubArc doublePoints)

/-- The closed round disc, in the coordinates of the diagrams of links. -/
theorem planeEquiv_mem_closedBall_iff {p c : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    planeEquiv p ∈ Metric.closedBall (planeEquiv c) r ↔ p ∈ disc c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, ← pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, disc]

/-- The open round disc, in the coordinates of the diagrams of links. -/
theorem planeEquiv_mem_ball_iff {p c : ℝ × ℝ} {r : ℝ} (hr : 0 ≤ r) :
    planeEquiv p ∈ Metric.ball (planeEquiv c) r ↔ p ∈ openDisc c r := by
  rw [Metric.mem_ball, dist_eq_norm, ← pow_lt_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero,
    EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, openDisc]

theorem openDisc_subset_disc {c : ℝ × ℝ} {r : ℝ} : openDisc c r ⊆ disc c r := fun p h =>
  (show (p.1 - c.1) ^ 2 + (p.2 - c.2) ^ 2 < r ^ 2 from h).le

/-- The points of the arcs in a disc lie over the disc. -/
theorem proj_mem_disc {k l m : ℕ} {T : TangleB k l} {c : ℝ × ℝ} {r : ℝ} {A : Fin m → SubArc k l}
    (hA : TangleMovie.MeetsDisc T c r A) (i : Fin m) {s : ℝ} (hs : s ∈ Icc (A i).2.1 (A i).2.2) :
    proj (T.curve (A i).1 s) ∈ disc c r :=
  (hA _ _).1.2 ⟨i, rfl, s, hs, by
    rcases (A i).1 with i' | j'
    · exact rfl
    · exact ⟨0, by simp⟩⟩

namespace LiesOn

variable {k l n m : ℕ} {T : TangleB k l}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {κ : Fin k ⊕ Fin l → Fin n} {P : Fin k ⊕ Fin l → ℝ → ℝ} {U : Set (ℝ × ℝ)}
  (h : LiesOn T L κ P U) {D : PlaneDiagram n} (hD : D.IsProjectionOf L) {c : ℝ × ℝ} {r : ℝ}
  {A : Fin m → SubArc k l}

include h

/-- A closed arc of a component, on the link. -/
theorem onArc_iff (y : Fin k ⊕ Fin l) (α β : ℝ) (j : Fin n) (u : ℝ) :
    OnArc (κ y) (P y α) (P y β) j u ↔ ∃ s ∈ Icc α β, SameParam j (κ y) u (P y s) := by
  constructor
  · rintro ⟨rfl, z, hz⟩
    obtain ⟨s, hs⟩ := h.surjective y (u + z * (2 * Real.pi))
    rw [← hs] at hz
    refine ⟨s, ⟨(h.strictMono y).le_iff_le.1 hz.1, (h.strictMono y).le_iff_le.1 hz.2⟩, rfl, -z, ?_⟩
    rw [hs]
    push_cast
    ring
  · rintro ⟨s, hs, rfl, z, hz⟩
    refine ⟨rfl, -z, ?_⟩
    rw [show u + ((-z : ℤ) : ℝ) * (2 * Real.pi) = P y s by push_cast; linarith]
    exact ⟨(h.strictMono y).monotone hs.1, (h.strictMono y).monotone hs.2⟩

/-- An open arc of a component, on the link. -/
theorem inArc_iff (y : Fin k ⊕ Fin l) (α β : ℝ) (j : Fin n) (u : ℝ) :
    InArc (κ y) (P y α) (P y β) j u ↔ ∃ s ∈ Ioo α β, SameParam j (κ y) u (P y s) := by
  constructor
  · rintro ⟨rfl, z, hz⟩
    obtain ⟨s, hs⟩ := h.surjective y (u + z * (2 * Real.pi))
    rw [← hs] at hz
    refine ⟨s, ⟨(h.strictMono y).lt_iff_lt.1 hz.1, (h.strictMono y).lt_iff_lt.1 hz.2⟩, rfl, -z, ?_⟩
    rw [hs]
    push_cast
    ring
  · rintro ⟨s, hs, rfl, z, hz⟩
    refine ⟨rfl, -z, ?_⟩
    rw [show u + ((-z : ℤ) : ℝ) * (2 * Real.pi) = P y s by push_cast; linarith]
    exact ⟨h.strictMono y hs.1, h.strictMono y hs.2⟩

/-- Points with one place on the tangle are one point of the link. -/
theorem sameParam_iff {y : Fin k ⊕ Fin l} {s : ℝ} (hs : s ∈ familyDomain y) {j : Fin n} {u : ℝ} :
    SameParam j (κ y) u (P y s) ↔ L j u = toDiagramSpace (T.curve y s) := by
  rw [← h.apply_eq y s hs]
  exact ⟨PlaneDiagram.link_apply_eq_of_sameParam L, fun h1 => L.injective h1⟩

/-- Over the region the points of the link are those of the tangle. -/
theorem exists_sameParam {j : Fin n} {u : ℝ} {p : ℝ × ℝ × ℝ} (hp : L j u = toDiagramSpace p)
    (hU : proj p ∈ U) : ∃ y, ∃ s ∈ familyDomain y, T.curve y s = p := by
  exact TangleB.exists_curve_eq_of_mem_carrier T (h.mem_carrier p
    (hp ▸ Knot.Link.mem_carrier.2 ⟨j, u, rfl⟩) hU)

include hD

/-- The diagram at a point of the tangle. -/
theorem diagram_eq {y : Fin k ⊕ Fin l} {s : ℝ} (hs : s ∈ familyDomain y) :
    D (κ y) (P y s) = planeEquiv (proj (T.curve y s)) := by
  rw [hD.1, h.apply_eq y s hs, TangleB.vertProj_toDiagramSpace]

/-- **The disc contains the same arcs of the link.** -/
theorem meetsDisc (hr : 0 ≤ r) (hU : disc c r ⊆ U) (hA : TangleMovie.MeetsDisc T c r A) :
    D.MeetsDisc (planeEquiv c) r
      (fun j u => ∃ i, OnArc (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2) j u)
      fun j u => ∃ i, InArc (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2) j u := by
  have key : ∀ (V : Set (ℝ × ℝ)) (W : Set (EuclideanSpace ℝ (Fin 2))) (I : ℝ → ℝ → Set ℝ), V ⊆ U →
      (∀ p, planeEquiv p ∈ W ↔ p ∈ V) → (∀ y s, proj (T.curve y s) ∈ V ↔
        ∃ i, y = (A i).1 ∧ ∃ w ∈ I (A i).2.1 (A i).2.2, TangleB.SameParam y s w) →
      ∀ j u, D j u ∈ W ↔ ∃ i, ∃ s ∈ I (A i).2.1 (A i).2.2,
        SameParam j (κ (A i).1) u (P (A i).1 s) := by
    intro V W I hV hW hI j u
    constructor
    · intro h1
      obtain ⟨p, hp⟩ := exists_toDiagramSpace_eq (L j u)
      rw [hD.1, ← hp, TangleB.vertProj_toDiagramSpace, hW] at h1
      obtain ⟨y, s, hs, rfl⟩ := h.exists_sameParam hp.symm (hV h1)
      obtain ⟨i, rfl, w, hw, hsw⟩ := (hI y s).1 h1
      have hw' : w ∈ familyDomain (A i).1 := by
        refine h.mem_domain _ _ (hV ?_)
        rwa [← T.curve_eq_of_sameParam hsw]
      exact ⟨i, w, hw, (h.sameParam_iff hw').2 (by rw [← hp, T.curve_eq_of_sameParam hsw])⟩
    · rintro ⟨i, w, hw, h1⟩
      have h2 : proj (T.curve (A i).1 w) ∈ V := (hI _ _).2 ⟨i, rfl, w, hw, by
        rcases (A i).1 with i' | j'
        · exact rfl
        · exact ⟨0, by simp⟩⟩
      rw [D.apply_eq_of_sameParam h1, h.diagram_eq hD (h.mem_domain _ _ (hV h2)), hW]
      exact h2
  refine ⟨fun j u => ?_, fun j u => ?_⟩
  · simp only [h.onArc_iff]
    exact key (disc c r) _ Icc hU (fun p => planeEquiv_mem_closedBall_iff hr)
      (fun y s => (hA y s).1) j u
  · simp only [h.inArc_iff]
    exact key (openDisc c r) _ Ioo (openDisc_subset_disc.trans hU)
      (fun p => planeEquiv_mem_ball_iff hr) (fun y s => (hA y s).2) j u

/-- The double points of an arc in the disc. -/
theorem arcSelfMeet_eq (hU : disc c r ⊆ U) (hA : TangleMovie.MeetsDisc T c r A) (i : Fin m) :
    D.arcSelfMeet (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2) =
      Prod.map (P (A i).1) (P (A i).1) '' doublePoints T A i i := by
  have hm := h.strictMono (A i).1
  have hd : ∀ s ∈ Icc (A i).2.1 (A i).2.2, s ∈ familyDomain (A i).1 := fun s hs =>
    h.mem_domain _ _ (hU (proj_mem_disc hA i hs))
  ext ⟨u, v⟩
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨s, rfl⟩ := h.surjective (A i).1 u
    obtain ⟨t, rfl⟩ := h.surjective (A i).1 v
    have hs : s ∈ Icc (A i).2.1 (A i).2.2 := ⟨hm.le_iff_le.1 h1.1, hm.le_iff_le.1 h1.2⟩
    have ht : t ∈ Icc (A i).2.1 (A i).2.2 := ⟨hm.le_iff_le.1 h2.1, hm.le_iff_le.1 h2.2⟩
    refine ⟨(s, t), ⟨hs, ht, fun _ => hm.lt_iff_lt.1 h3, planeEquiv.injective ?_⟩, rfl⟩
    exact (h.diagram_eq hD (hd s hs)).symm.trans (h4.trans (h.diagram_eq hD (hd t ht)))
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, h3, h4⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    refine ⟨⟨hm.monotone h1.1, hm.monotone h1.2⟩, ⟨hm.monotone h2.1, hm.monotone h2.2⟩, hm (h3 rfl),
      (h.diagram_eq hD (hd s h1)).trans ((congrArg _ h4).trans (h.diagram_eq hD (hd t h2)).symm)⟩

/-- The common points of two arcs in the disc. -/
theorem arcMeet_eq (hU : disc c r ⊆ U) (hA : TangleMovie.MeetsDisc T c r A) {i j : Fin m}
    (hij : i ≠ j) : D.arcMeet (κ (A i).1) (P (A i).1 (A i).2.1) (P (A i).1 (A i).2.2)
      (κ (A j).1) (P (A j).1 (A j).2.1) (P (A j).1 (A j).2.2) =
        Prod.map (P (A i).1) (P (A j).1) '' doublePoints T A i j := by
  have hm := fun i => h.strictMono (A i).1
  have hd : ∀ i, ∀ s ∈ Icc (A i).2.1 (A i).2.2, s ∈ familyDomain (A i).1 := fun i s hs =>
    h.mem_domain _ _ (hU (proj_mem_disc hA i hs))
  ext ⟨u, v⟩
  constructor
  · rintro ⟨h1, h2, h4⟩
    obtain ⟨s, rfl⟩ := h.surjective (A i).1 u
    obtain ⟨t, rfl⟩ := h.surjective (A j).1 v
    have hs : s ∈ Icc (A i).2.1 (A i).2.2 := ⟨(hm i).le_iff_le.1 h1.1, (hm i).le_iff_le.1 h1.2⟩
    have ht : t ∈ Icc (A j).2.1 (A j).2.2 := ⟨(hm j).le_iff_le.1 h2.1, (hm j).le_iff_le.1 h2.2⟩
    refine ⟨(s, t), ⟨hs, ht, fun e => absurd e hij, planeEquiv.injective ?_⟩, rfl⟩
    exact (h.diagram_eq hD (hd i s hs)).symm.trans (h4.trans (h.diagram_eq hD (hd j t ht)))
  · rintro ⟨⟨s, t⟩, ⟨h1, h2, -, h4⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨⟨(hm i).monotone h1.1, (hm i).monotone h1.2⟩, ⟨(hm j).monotone h2.1,
      (hm j).monotone h2.2⟩, (h.diagram_eq hD (hd i s h1)).trans ((congrArg _ h4).trans
        (h.diagram_eq hD (hd j t h2)).symm)⟩

/-- The arc in front is in front on the link. -/
theorem isOver (hU : disc c r ⊆ U) (hA : TangleMovie.MeetsDisc T c r A) {i j : Fin m} {p : ℝ × ℝ}
    (hp : p ∈ doublePoints T A i j) (ho : TangleMovie.IsOver T A i j p) :
    D.IsOver (κ (A i).1) (P (A i).1 p.1) := by
  have h1 := h.apply_eq _ _ (h.mem_domain _ _ (hU (proj_mem_disc hA i hp.1)))
  have h2 := h.apply_eq _ _ (h.mem_domain _ _ (hU (proj_mem_disc hA j hp.2.1)))
  have h3 : L (κ (A j).1) (P (A j).1 p.2) 2 < L (κ (A i).1) (P (A i).1 p.1) 2 := by
    rw [h1, h2]
    exact neg_lt_neg ho.2
  refine (hD.2 _ (κ (A j).1) _ (P (A j).1 p.2) ?_ fun h4 => ?_).2 h3
  · rw [hD.1, hD.1, h1, h2, TangleB.vertProj_toDiagramSpace, TangleB.vertProj_toDiagramSpace,
      hp.2.2.2]
  · rw [PlaneDiagram.link_apply_eq_of_sameParam L h4] at h3
    exact lt_irrefl _ h3

end LiesOn

end FurtherTheorems.TangleCobordism

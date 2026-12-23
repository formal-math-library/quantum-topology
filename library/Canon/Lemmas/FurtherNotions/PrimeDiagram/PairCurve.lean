/-
Two arcs between the same two regions: a closed curve that crosses these two arcs only.
-/
import Canon.Lemmas.Diagram.ArcPairCut
import Canon.Lemmas.FurtherNotions.PrimeDiagram.CutCurve
import Canon.Lemmas.FurtherNotions.PrimeDiagram.Halves

/-!
# A closed curve through two regions

Two arcs of a connected diagram that have the same region on the right and the same region on the
left cut the set of crossings in two.  A smooth simple closed curve crosses the diagram close to the
midpoints of the two arcs and has crossings on both sides.
-/

open Diagram Set Filter
open scoped Topology

noncomputable section

namespace FurtherNotions.PrimeDiagram

variable {n : ℕ} {P : PD} {D : PlaneDiagram n}

/-- Two arcs between the same two regions are the only arcs that leave some set of crossings. -/
theorem exists_cut_of_isArcPair {x y : P.Dart} (h : P.IsArcPair x y)
    (hP : ∀ c, Relation.ReflTransGen P.Adj x.1 c) :
    ∃ σ : P.Crossing → Prop, (σ x.1 ∧ ¬ σ (P.edge x).1) ∧ (σ (P.edge y).1 ∧ ¬ σ y.1) ∧
      ∀ e : P.Dart, σ e.1 → ¬ σ (P.edge e).1 → e = x ∨ e = P.edge y := by
  have step : ∀ e : P.Dart, Relation.ReflTransGen h.cutRaw.Adj x.1 e.1 →
      Relation.ReflTransGen h.cutRaw.Adj x.1 (P.pairCutPerm x y e).1 := fun e he =>
    he.tail ⟨e.2, rfl⟩
  have hy := (h.cutRaw_isPlanar hP).2
  refine ⟨fun c => Relation.ReflTransGen h.cutRaw.Adj x.1 c, ⟨.refl, fun hx => hy ?_⟩,
    ⟨?_, hy⟩, fun e he he' => ?_⟩
  · have := step _ hx
    rwa [h.pairCutPerm_edge_fst] at this
  · have := step x .refl
    rwa [h.pairCutPerm_fst] at this
  · by_contra! hno
    refine he' ?_
    have := step e he
    rwa [PD.pairCutPerm_of_ne hno.1 ?_ ?_ hno.2] at this
    · rintro rfl
      exact hy he
    · rintro rfl
      exact he' (by rw [P.edge_edge]; exact .refl)

/-- **A closed curve through two regions** that have two arcs in common. -/
theorem exists_curve_of_isArcPair (A : Arcs P D) {x y : P.Dart} (h : P.IsArcPair x y)
    (hP : ∀ c, Relation.ReflTransGen P.Adj x.1 c) :
    ∃ C : PlaneDiagram 1, C.crossings = ∅ ∧ ((⋃ i, range (D i)) ∩ range (C 0)).ncard = 2 ∧
      (∀ i s t, D i s = C 0 t → D i s ∉ D.crossings ∧
        LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) ∧
      ∀ x ∉ range (C 0), ¬ Disjoint (connectedComponentIn (range (C 0))ᶜ x) D.crossings := by
  obtain ⟨σ, hx, hy, hσ⟩ := exists_cut_of_isArcPair h hP
  let d : Fin 2 → P.Dart := ![x, P.edge y]
  have hd : ∀ j, σ (d j).1 ∧ ¬ σ (P.edge (d j)).1 := Fin.forall_fin_two.2
    ⟨hx, hy.1, by simpa [d, P.edge_edge] using hy.2⟩
  have hne : d 0 ≠ d 1 ∧ d 0 ≠ P.edge (d 1) := ⟨h.ne_edge, by simpa [d, P.edge_edge] using h.ne⟩
  -- the midpoints of the two arcs
  have hmid : ∀ j, A.len (d j) / 2 ∈ Ioo 0 (A.len (d j)) := fun j =>
    ⟨half_pos (A.len_pos _), half_lt_self (A.len_pos _)⟩
  have hinj : ∀ j k, ∀ t ∈ Icc 0 (A.len (d j)), A.point (d j) t = A.point (d k) (A.len (d k) / 2) →
      j = k ∧ t = A.len (d j) / 2 := by
    intro j k t ht h
    rcases Arcs.eq_or_eq_edge_of_point (hmid k) ht h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · have : j = k := by
        fin_cases j <;> fin_cases k
        exacts [rfl, absurd h1 hne.1, absurd h1.symm hne.1, rfl]
      exact ⟨this, this ▸ h2⟩
    · exact absurd (hd j).1 (h1 ▸ (hd k).2)
  have hFG : A.part σ ∩ (A.part (fun c => ¬ σ c) ∪ crossingless D) ⊆
      range fun j => A.point (d j) (A.len (d j) / 2) := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨e, he, he', rfl⟩ := A.exists_midpoint hz hz'
    rcases hσ e he he' with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  have hl := A.len_pos (d 0)
  refine exists_curve_of_cut A (A.isCompact_part σ)
    ((A.isCompact_part _).union (isCompact_crossingless D)) isClosed_empty A.part_union_eq.ge
    (by rw [union_empty]; exact A.part_union_eq.le) hmid hFG (fun _ => id) (fun j => ?_)
    (fun j => ?_) (t₁ := 3 / 4 * A.len (d 0)) ⟨by linarith, by linarith⟩
    (fun t ht h => absurd (hinj 0 1 t ⟨ht.1, by linarith [ht.2]⟩ h).1 (by decide))
    (B := A.point (d 0) '' Icc (3 / 4 * A.len (d 0)) (A.len (d 0)))
    (isCompact_Icc.image (A.continuous_point _)).isClosed
    (isPreconnected_Icc.image _ (A.continuous_point _).continuousOn) ?_ ?_
    (mem_image_of_mem _ (left_mem_Icc.2 (by linarith)))
    (mem_image_of_mem _ (right_mem_Icc.2 (by linarith))) (A.point_len _ ▸ A.point_zero_mem _)
  · filter_upwards [Ioo_mem_nhdsLT (hmid j).1] with t ht hG
    have ht' : t ∈ Icc 0 (A.len (d j)) := ⟨ht.1.le, by linarith [ht.2, (hmid j).2]⟩
    obtain ⟨k, hk⟩ := hFG ⟨A.point_mem_part (hd j).1 ht' fun _ => ht.2.le, hG⟩
    exact ht.2.ne (hinj j k t ht' hk.symm).2
  · filter_upwards [Ioo_mem_nhdsGT (hmid j).2] with t ht hF
    have ht' : t ∈ Icc 0 (A.len (d j)) := ⟨by linarith [ht.1, (hmid j).1], ht.2.le⟩
    obtain ⟨k, hk⟩ := hFG ⟨hF, .inl (by
      rw [← A.point_edge]
      exact A.point_mem_part (σ := fun c => ¬ σ c) (hd j).2
        (by rw [A.len_edge]; exact ⟨by linarith [ht'.2], by linarith [ht'.1]⟩)
        fun _ => by rw [A.len_edge]; linarith [ht.1])⟩
    exact ht.1.ne' (hinj j k t ht' hk.symm).2
  · rintro _ ⟨t, -, rfl⟩
    exact A.part_union_eq.ge (mem_iUnion.2 ⟨_, _, rfl⟩)
  · rintro j ⟨t, ht, h⟩
    linarith [ht.1, (hinj 0 j t ⟨by linarith [ht.1], ht.2⟩ h).2]

end FurtherNotions.PrimeDiagram

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.MoveFaces
import Canon.Lemmas.FurtherTheorems.TangleCobordism.MadeBy.Strands

/-!
# The strands of Reidemeister moves

In the disc of a Reidemeister move a link runs in one, two or three strands.  They do not cross, or
they have two crossings each, and the parts between these bound a face.

## Main results

* `FurtherTheorems.TangleCobordism.hasStrands_of_addsKink`,
  `FurtherTheorems.TangleCobordism.hasFace_of_addsKink`,
  `FurtherTheorems.TangleCobordism.hasStrands_of_addsBigon`,
  `FurtherTheorems.TangleCobordism.hasFace_of_addsBigon`,
  `FurtherTheorems.TangleCobordism.hasFace_of_slidesTriangle`.
-/

open Set Diagram Diagram.PlaneDiagram

namespace FurtherTheorems.TangleCobordism

variable {X : Σ P : PD, P.Orientation} {F : Knot.Frame X} {κ : Type*}
  {V : Set (EuclideanSpace ℝ (Fin 2))} {i : κ → Fin F.n} {a b s t : κ → ℝ}

/-- Disjoint arcs of the diagram that are all that is over a region are strands. -/
theorem hasStrands_of_inArc (hV : ∀ j u, F.diagram j u ∈ V ↔ ∃ m, InArc (i m) (a m) (b m) j u)
    (hlt : ∀ m, a m < b m) (hlen : ∀ m, b m < a m + 2 * Real.pi)
    (hdisj : ∀ m m', m ≠ m' → ∀ s ∈ Icc (a m) (b m), ∀ t ∈ Icc (a m') (b m'),
      ¬ SameParam (i m) (i m') s t) : HasStrands F V i a b where
  lt := hlt
  mem_iff {x} := by
    obtain ⟨j, u, rfl⟩ := exists_circlePoint_eq x
    rw [planePoint_circlePoint, hV]
    refine exists_congr fun m => ⟨fun h => ?_, fun ⟨t, ht, e⟩ => ?_⟩
    · obtain ⟨t, ht, e⟩ := h.exists_sameParam
      exact ⟨t, ht, (circlePoint_eq_iff.2 e).symm⟩
    · obtain ⟨hj, k, hk⟩ := circlePoint_eq_iff.1 e
      exact ⟨hj.symm, k, by rwa [← hk, add_sub_cancel]⟩
  eq_of_eq {m m' s t} hs ht e := by
    by_cases hm : m = m'
    · subst hm
      exact ⟨rfl, eq_of_sameParam_of_mem_Icc (hlen m) hs ht (circlePoint_eq_iff.1 e)⟩
    · exact absurd (circlePoint_eq_iff.1 e) (hdisj m m' hm s hs t ht)

/-- A dart along the part of a strand between its two crossings is on a side. -/
theorem isSide_of_isSideDart {d : X.1.Dart} {m : κ} (hst : s m ≠ t m)
    (h : PD.IsSideDart X.2 F.comp F.par (i m) (s m) (t m) d) :
    IsSide F i (fun m => min (s m) (t m)) (fun m => max (s m) (t m)) d := by
  refine ⟨m, ?_⟩
  rcases h with ⟨h, ho⟩ | ⟨h, ho⟩ <;> have h := circlePoint_eq_iff.2 h <;>
    rcases lt_or_gt_of_ne hst with hlt | hlt <;>
    simp only [min_eq_left hlt.le, max_eq_right hlt.le, min_eq_right hlt.le, max_eq_left hlt.le]
  · exact Or.inl ⟨h, ho.trans (decide_eq_true hlt)⟩
  · exact Or.inr ⟨h, ho.trans (decide_eq_false hlt.not_gt)⟩
  · exact Or.inr ⟨h, ho.trans (decide_eq_false hlt.not_gt)⟩
  · exact Or.inl ⟨h, ho.trans (decide_eq_true hlt)⟩

/-- Strands with two crossings each, whose parts between these bound a face. -/
theorem HasStrands.hasFace (h : HasStrands F V i a b) (hs : ∀ m, s m ∈ Ioo (a m) (b m))
    (ht : ∀ m, t m ∈ Ioo (a m) (b m)) (hst : ∀ m, s m ≠ t m)
    (hc : ∀ m, F.diagram (i m) (s m) ∈ F.diagram.crossings ∧
      F.diagram (i m) (t m) ∈ F.diagram.crossings)
    (hc' : ∀ m, ∀ u ∈ Icc (a m) (b m), u ≠ s m → u ≠ t m →
      F.diagram (i m) u ∉ F.diagram.crossings)
    (hf : ∃ d : X.1.Dart, (fun x => X.1.rot (X.1.edge x))^[Nat.card κ] d = d ∧
      (∀ j < Nat.card κ, ∃ m, PD.IsSideDart X.2 F.comp F.par (i m) (s m) (t m)
        ((fun x => X.1.rot (X.1.edge x))^[j] d)) ∧
      InjOn (fun j => ((fun x => X.1.rot (X.1.edge x))^[j] d).1) (Iio (Nat.card κ))) :
    HasFace F V i a b (fun m => min (s m) (t m)) fun m => max (s m) (t m) where
  toHasStrands := h
  left_mem m := by rcases min_choice (s m) (t m) with e | e <;> rw [e]; exacts [hs m, ht m]
  right_mem m := by rcases max_choice (s m) (t m) with e | e <;> rw [e]; exacts [hs m, ht m]
  left_lt_right m := min_lt_max.2 (hst m)
  mem_crossings_iff {m u} hu := by
    have key : u = min (s m) (t m) ∨ u = max (s m) (t m) ↔ u = s m ∨ u = t m := by
      rcases le_total (s m) (t m) with e | e
      · rw [min_eq_left e, max_eq_right e]
      · rw [min_eq_right e, max_eq_left e, or_comm]
    rw [key]
    refine ⟨fun h => ?_, ?_⟩
    · by_contra hne
      rw [not_or] at hne
      exact hc' m u (Ioo_subset_Icc_self hu) hne.1 hne.2 h
    · rintro (rfl | rfl)
      exacts [(hc m).1, (hc m).2]
  exists_face := by
    obtain ⟨d, hd, hs, hi⟩ := hf
    exact ⟨d, hd, fun j hj => (hs j hj).elim fun m hm => isSide_of_isSideDart (hst m) hm, hi⟩

variable {D D' : PlaneDiagram F.n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

section Kink

variable {i : Fin F.n} {a b s t : ℝ}

/-- In the disc of a first move a link runs in one strand. -/
theorem hasStrands_of_addsKink (h : AddsKink D D' c r i a b s t)
    (hF : F.diagram.MeetsDisc c r (OnArc i a b) (InArc i a b)) :
    HasStrands F (Metric.ball c r) (fun _ : Fin 1 => i) (fun _ => a) fun _ => b :=
  hasStrands_of_inArc (fun j u => (hF.2 j u).trans (exists_const _).symm) (fun _ => h.left_lt_right)
    (fun _ => h.lt_add_two_pi) fun _ _ hne => absurd (Subsingleton.elim _ _) hne

/-- In the disc of a first move the strand with the kink bounds a face with one side. -/
theorem hasFace_of_addsKink (h : AddsKink D F.diagram c r i a b s t) :
    HasFace F (Metric.ball c r) (fun _ : Fin 1 => i) (fun _ => a) (fun _ => b) (fun _ => min s t)
      fun _ => max s t := by
  refine (hasStrands_of_addsKink h h.1.2.2).hasFace (fun _ => h.mem_Ioo.1) (fun _ => h.mem_Ioo.2)
    (fun _ => h.lt.ne) (fun _ => ⟨h.apply_mem_crossings, h.apply_eq ▸ h.apply_mem_crossings⟩)
    (fun _ u hu hs ht hc => (h.eq_or_eq_of_mem_crossings hu hc).elim hs ht) ?_
  obtain ⟨d, hd, hs⟩ := h.exists_face F.isMarking
  rw [Nat.card_unique]
  exact ⟨d, hd, fun j hj => ⟨0, by rw [Nat.lt_one_iff.1 hj]; exact hs⟩,
    fun j hj k hk _ => (Nat.lt_one_iff.1 hj).trans (Nat.lt_one_iff.1 hk).symm⟩

end Kink

section Bigon

variable {i j : Fin F.n} {a b a' b' : ℝ} {p q : ℝ × ℝ}

/-- In the disc of a second move a link runs in two strands. -/
theorem hasStrands_of_addsBigon (h : AddsBigon D D' c r i j a b a' b' p q)
    (hF : F.diagram.MeetsDisc c r (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      fun k u => InArc i a b k u ∨ InArc j a' b' k u) :
    HasStrands F (Metric.ball c r) ![i, j] ![a, a'] ![b, b'] := by
  have hp := h.mem_Ioo h.fst_mem_arcMeet
  refine hasStrands_of_inArc (fun k u => (hF.2 k u).trans (by simp [Fin.exists_fin_two]))
    (fun m => ?_) (fun m => ?_) fun m m' hne s hs t ht he => ?_
  · fin_cases m
    exacts [hp.1.1.trans hp.1.2, hp.2.1.trans hp.2.2]
  · fin_cases m
    exacts [h.lt_add_two_pi, h.lt_add_two_pi']
  · fin_cases m <;> fin_cases m' <;> try exact hne rfl
    exacts [h.not_sameParam hs ht he, h.not_sameParam ht hs he.symm]

/-- In the disc of a second move the strands with the new crossings bound a face with two sides. -/
theorem hasFace_of_addsBigon (h : AddsBigon D F.diagram c r i j a b a' b' p q) :
    HasFace F (Metric.ball c r) ![i, j] ![a, a'] ![b, b']
      (fun m => min (![p.1, p.2] m) (![q.1, q.2] m))
      fun m => max (![p.1, p.2] m) (![q.1, q.2] m) := by
  have hp := h.fst_mem_arcMeet
  have hq := h.snd_mem_arcMeet
  refine (hasStrands_of_addsBigon h h.1.2.2).hasFace (s := ![p.1, p.2]) (t := ![q.1, q.2])
    (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun m u hu hs ht => ?_) ?_
  · fin_cases m
    exacts [(h.mem_Ioo hp).1, (h.mem_Ioo hp).2]
  · fin_cases m
    exacts [(h.mem_Ioo hq).1, (h.mem_Ioo hq).2]
  · fin_cases m
    exacts [h.fst_lt.ne, h.snd_ne]
  · have h1 := h.apply_mem_crossings hp
    have h2 := h.apply_mem_crossings hq
    fin_cases m
    exacts [⟨h1, h2⟩, ⟨hp.2.2 ▸ h1, hq.2.2 ▸ h2⟩]
  · fin_cases m
    exacts [h.notMem_crossings_fst hu hs ht, h.notMem_crossings_snd hu hs ht]
  · obtain ⟨d, e, h1, h2, hne, hd, he⟩ := h.exists_face F.isMarking
    rw [Nat.card_fin]
    refine ⟨d, ?_, fun j hj => ?_, ?_⟩
    · show X.1.rot (X.1.edge (X.1.rot (X.1.edge d))) = d
      rw [h1, h2]
    · interval_cases j
      · exact ⟨0, hd⟩
      · exact ⟨1, (congrArg (PD.IsSideDart _ _ _ _ _ _) h1).mpr he⟩
    · intro j hj k hk hjk
      have hj : j < 2 := hj
      have hk : k < 2 := hk
      interval_cases j <;> interval_cases k
      · rfl
      · exact absurd (hjk.trans (congrArg Prod.fst h1)) hne
      · exact absurd (hjk.symm.trans (congrArg Prod.fst h1)) hne
      · rfl

end Bigon

section Triangle

variable {i j k : Fin F.n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}

/-- In the disc of a third move the three strands bound a face with three sides. -/
theorem hasFace_of_slidesTriangle
    (h : SlidesTriangle F.diagram D c r i j k a b a' b' a'' b'' x y z x' y' z') :
    HasFace F (Metric.ball c r) ![i, j, k] ![a, a', a''] ![b, b', b'']
      (fun m => min (![x.1, x.2, y.2] m) (![y.1, z.1, z.2] m))
      fun m => max (![x.1, x.2, y.2] m) (![y.1, z.1, z.2] m) := by
  have ht := h.2.1
  have hx := ht.mem_top_middle.2.2
  have hy := ht.mem_top_bottom.2.2
  have hz := ht.mem_middle_bottom.2.2
  obtain ⟨⟨hx1, hy1⟩, ⟨hx2, hz1⟩, hy2, hz2⟩ := h.mem_Ioo
  have hS : HasStrands F (Metric.ball c r) ![i, j, k] ![a, a', a''] ![b, b', b''] := by
    refine hasStrands_of_inArc (fun l u => (ht.1.2 l u).trans (by simp [Fin.exists_fin_succ]))
      (fun m => ?_) (fun m => ?_) fun m m' hne s hs t ht he => ?_
    · fin_cases m
      exacts [hx1.1.trans hx1.2, hx2.1.trans hx2.2, hy2.1.trans hy2.2]
    · fin_cases m
      exacts [h.top_lt_add_two_pi, h.middle_lt_add_two_pi, h.bottom_lt_add_two_pi]
    · fin_cases m <;> fin_cases m' <;> try exact hne rfl
      exacts [h.not_sameParam_of_mem_top_middle hs ht he,
        h.not_sameParam_of_mem_top_bottom hs ht he,
        h.not_sameParam_of_mem_top_middle ht hs he.symm,
        h.not_sameParam_of_mem_middle_bottom hs ht he,
        h.not_sameParam_of_mem_top_bottom ht hs he.symm,
        h.not_sameParam_of_mem_middle_bottom ht hs he.symm]
  refine hS.hasFace (s := ![x.1, x.2, y.2]) (t := ![y.1, z.1, z.2]) (fun m => ?_) (fun m => ?_)
    (fun m => ?_) (fun m => ?_) (fun m u hu hs ht => ?_) ?_
  · fin_cases m
    exacts [hx1, hx2, hy2]
  · fin_cases m
    exacts [hy1, hz1, hz2]
  · fin_cases m
    exacts [h.top_ne, h.middle_ne, h.bottom_ne]
  · have cx := F.diagram.mem_crossings hx h.not_sameParam_top_middle
    have cy := F.diagram.mem_crossings hy h.not_sameParam_top_bottom
    have cz := F.diagram.mem_crossings hz h.not_sameParam_middle_bottom
    fin_cases m
    exacts [⟨cx, cy⟩, ⟨hx ▸ cx, cz⟩, ⟨hy ▸ cy, hz ▸ cz⟩]
  · fin_cases m
    exacts [h.notMem_crossings_top hu hs ht, h.notMem_crossings_middle hu hs ht,
      h.notMem_crossings_bottom hu hs ht]
  · obtain ⟨d, e, f, h1, h2, h3, ⟨n1, n2, n3⟩, hs⟩ := h.exists_face F.isMarking
    have hs : ∀ g ∈ ({d, e, f} : Set X.1.Dart), ∃ m, PD.IsSideDart X.2 F.comp F.par
        (![i, j, k] m) (![x.1, x.2, y.2] m) (![y.1, z.1, z.2] m) g := fun g hg =>
      (hs g hg).elim (fun h => ⟨0, h⟩) fun h => h.elim (fun h => ⟨1, h⟩) fun h => ⟨2, h⟩
    have e2 : X.1.rot (X.1.edge (X.1.rot (X.1.edge d))) = f := by rw [h1, h2]
    rw [Nat.card_fin]
    refine ⟨d, ?_, fun j hj => ?_, ?_⟩
    · exact (congrArg _ (congrArg _ e2)).trans h3
    · interval_cases j
      exacts [hs _ (.inl rfl), hs _ (.inr (.inl h1)), hs _ (.inr (.inr e2))]
    · intro j hj l hl hjl
      have hj : j < 3 := hj
      have hl : l < 3 := hl
      have h1 : (X.1.rot (X.1.edge d)).1 = e.1 := congrArg Prod.fst h1
      have e2 : (X.1.rot (X.1.edge (X.1.rot (X.1.edge d)))).1 = f.1 := congrArg Prod.fst e2
      interval_cases j <;> interval_cases l <;> first | rfl | exfalso
      exacts [n1 (hjl.trans h1), n3 (hjl.trans e2).symm, n1 (hjl.symm.trans h1),
        n2 (h1.symm.trans (hjl.trans e2)), n3 (hjl.symm.trans e2).symm,
        n2 (h1.symm.trans (hjl.symm.trans e2))]

end Triangle

end FurtherTheorems.TangleCobordism

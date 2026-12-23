import Canon.Published3.Diagram.Ascending
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Traversal

/-!
# Ascending diagrams

`Canon.SkeinState` speaks of lists of visits `(x, b)`, where `b` marks one of the two strands
through the crossing `x`, and of patterns that tell which of the two is the upper strand.  The walk
through a link diagram from ordered base points is such a list.  Along it the pattern of the diagram
is ascending exactly if the diagram is, and the ascending pattern is that of the ascending state.
The strands may be marked in any way.

## Main results

* `isAscending_iff`: ascending diagrams.
* `upperMark_ascendingState`: the ascending state.
-/

namespace Published3.Links.Ascending

open Diagram Equiv

variable {D : PD} {o : D.Orientation} {l : List D.Dart}

/-! ### The walk from the base points -/

/-- Erasing the repetitions of a list leaves none. -/
theorem nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    rcases l with _ | ⟨x, l⟩
    · simp
    · rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp, ih _ ?_ _ rfl⟩
      rw [← h, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- The directions of the strands do not change along the walk. -/
theorem out_iterate (a : D.Dart) (m : ℕ) :
    o.out ((fun a => D.edge (D.opp a))^[m] a) = o.out a := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', o.out_edge, o.out_opp, Bool.not_not, ih]

/-- The walk from a base point meets every passage of its component through a crossing before it has
made as many steps as there are darts. -/
theorem exists_iterate {d a : D.Dart} (hd : o.out d = true) (ha : o.out a = false)
    (h : D.componentOf d = D.componentOf a) :
    ∃ m < Fintype.card D.Dart, (fun a => D.edge (D.opp a))^[m] (D.edge d) = a := by
  set s : Perm D.Dart := D.edgePerm * D.oppPerm with hs
  have hit : ∀ m x, (s ^ m) x = (fun a => D.edge (D.opp a))^[m] x := fun m x => by
    rw [← Perm.iterate_eq_pow]; rfl
  have hda : InvolutionPair.CircleRel D.oppPerm D.edgePerm (D.edge d) a := by
    refine (InvolutionPair.circleRel_iff_eqvGen D.opp_opp D.edge_edge _ _).2 ?_
    refine .trans _ d _ (.rel _ _ (Or.inr (D.edge_edge d).symm)) ?_
    exact (Quotient.exact (Sum.inl_injective h) : Relation.EqvGen _ d a).mono fun x y => Or.symm
  have hout : ∀ {x y}, s.SameCycle x y → o.out x = o.out y := fun {x y} h => by
    obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
    rw [hit, out_iterate]
  have hcyc : s.SameCycle (D.edge d) a := by
    refine hda.resolve_right fun h' => ?_
    have := hout h'
    rw [o.out_edge, hd] at this
    exact absurd (this.symm.trans rfl) (by simp [PD.oppPerm, o.out_opp, ha])
  by_cases hx : D.edge d ∈ s.support
  · obtain ⟨m, hm, hma⟩ := hcyc.exists_pow_eq_of_mem_support hx
    exact ⟨m, hm.trans_le (Finset.card_le_univ _), (hit m _).symm.trans hma⟩
  · exact ⟨0, Fintype.card_pos_iff.2 ⟨a⟩, hcyc.eq_of_left (Perm.notMem_support.1 hx)⟩

/-- The walk meets exactly the darts at which a strand arrives at a crossing. -/
theorem mem_passages (h : IsBasePoints D o l) (a : D.Dart) :
    a ∈ passages D l ↔ o.out a = false := by
  obtain ⟨hout, -, hm⟩ := h
  rw [passages, List.mem_eraseDups, List.mem_flatMap]
  constructor
  · rintro ⟨d, hd, ha⟩
    obtain ⟨m, -, rfl⟩ := List.mem_iterate.1 ha
    rw [out_iterate, o.out_edge, hout d hd]
    rfl
  · intro ha
    obtain ⟨d, hd, hda⟩ := List.mem_map.1 (hm a)
    obtain ⟨m, hm, rfl⟩ := exists_iterate (hout d hd) ha hda
    exact ⟨d, hd, List.mem_iterate.2 ⟨m, hm, rfl⟩⟩

/-- At each crossing one strand arrives above and one below. -/
theorem existsUnique_arrival (o : D.Orientation) (c : D.Crossing) (b : Bool) :
    ∃! a : D.Dart, a.1 = c ∧ o.out a = false ∧ D.isOver a = b := by
  have h1 : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ∀ b, ∃ i, g i = false ∧ f i = b := by decide
  have h2 : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 2) = !g j) →
      ∀ i j, g i = g j → f i = f j → i = j := by decide
  obtain ⟨i, hi, hb⟩ := h1 (fun i => D.isOver (c, i)) (fun i => o.out (c, i)) (D.isOver_rot c)
    (fun i => o.out_opp (c, i)) b
  refine ⟨(c, i), ⟨rfl, hi, hb⟩, ?_⟩
  rintro ⟨c, j⟩ ⟨rfl, hj, hb'⟩
  exact congrArg (Prod.mk c) (h2 (fun i => D.isOver (c, i)) (fun i => o.out (c, i))
    (D.isOver_rot c) (fun i => o.out_opp (c, i)) j i (hj.trans hi.symm) (hb'.trans hb.symm))

/-! ### Marked strands -/

variable {m : D.Dart → Bool}

/-- The mark of the upper strand at each crossing, if `m` marks the two strands through each
crossing differently. -/
def upperMark (D : PD) (m : D.Dart → Bool) (c : D.Crossing) : Bool := m (c, 0) == D.isOver (c, 0)

/-- A strand has the mark of the upper strand exactly if it is above. -/
theorem upperMark_eq_iff (hm : ∀ c i, m (c, i + 1) = !m (c, i)) (a : D.Dart) :
    upperMark D m a.1 = m a ↔ D.isOver a = true := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ∀ i, (f 0 == g 0) = f i ↔ g i = true := by decide
  exact key (fun i => m (a.1, i)) (fun i => D.isOver (a.1, i)) (hm a.1) (D.isOver_rot a.1) a.2

/-- The visits of the crossings along the walk from the base points, by crossing and mark of the
strand. -/
def visits (m : D.Dart → Bool) (l : List D.Dart) : List (D.Crossing × Bool) :=
  (passages D l).map fun a => (a.1, m a)

/-- **Ascending diagrams.**  A diagram is ascending for given base points exactly if its pattern of
upper strands is ascending along the visits of the crossings. -/
theorem isAscending_iff (hl : IsBasePoints D o l) (hm : ∀ c i, m (c, i + 1) = !m (c, i)) :
    IsAscending D o l ↔
      Canon.SkeinState.IsAscending Finset.univ (upperMark D m) (visits m l) := by
  have hP : (passages D l).Nodup := nodup_eraseDups _
  rw [Canon.SkeinState.IsAscending, visits, List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · rintro ⟨-, h⟩ i j hi hj hij hc -
    rw [show ((passages D l)[i]).1 = ((passages D l)[j]).1 from hc, upperMark_eq_iff hm]
    by_contra hu
    obtain ⟨x, hx⟩ : ∃ x, firstPassage D l ((passages D l)[j]).1 = some x := by
      rw [← Option.isSome_iff_exists, firstPassage, List.find?_isSome]
      exact ⟨_, List.getElem_mem hj, by simp⟩
    have hxu := h _ x hx
    obtain ⟨hxc, k, hk, rfl, hkn⟩ := List.find?_eq_some_iff_getElem.1 hx
    have hkj : (passages D l)[k] = (passages D l)[j] := (existsUnique_arrival o _ false).unique
      ⟨by simpa using hxc, (mem_passages hl _).1 (List.getElem_mem hk), hxu⟩
      ⟨rfl, (mem_passages hl _).1 (List.getElem_mem hj), by simpa using hu⟩
    obtain rfl := hP.getElem_inj_iff.1 hkj
    exact absurd (show ((passages D l)[i]).1 = _ from hc) (by simpa using hkn i hij)
  · refine fun h => ⟨hl, fun c x hx => ?_⟩
    obtain ⟨hxc, k, hk, rfl, hkn⟩ := List.find?_eq_some_iff_getElem.1 hx
    by_contra hu
    obtain ⟨y, ⟨hyc, hyo, hyu⟩, -⟩ := existsUnique_arrival o c false
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((mem_passages hl y).2 hyo)
    have hkj : k < j := by
      rcases lt_trichotomy k j with h' | rfl | h'
      · exact h'
      · exact absurd hyu hu
      · simpa [hyc] using hkn j h'
    have := h k j hk hj hkj (by simpa [hyc] using hxc) (Finset.mem_univ _)
    rw [show ((passages D l)[k]).1 = ((passages D l)[j]).1 by simpa [hyc] using hxc,
      upperMark_eq_iff hm, hyu] at this
    cases this

/-- The walk makes both visits of every crossing, each once. -/
theorem nodup_visits (hl : IsBasePoints D o l) (hm : ∀ c i, m (c, i + 1) = !m (c, i)) :
    (visits m l).Nodup ∧ ∀ v, v ∈ visits m l := by
  have hinj : ∀ a b : D.Dart, o.out a = false → o.out b = false → a.1 = b.1 → m a = m b →
      a = b := fun a b ha hb hc h => (existsUnique_arrival o b.1 (D.isOver b)).unique
    ⟨hc, ha, Bool.eq_iff_iff.2 (by rw [← upperMark_eq_iff hm, ← upperMark_eq_iff hm, hc, h])⟩
    ⟨rfl, hb, rfl⟩
  refine ⟨(nodup_eraseDups _).map_on fun a ha b hb h => hinj a b ((mem_passages hl a).1 ha)
    ((mem_passages hl b).1 hb) (Prod.ext_iff.1 h).1 (Prod.ext_iff.1 h).2, fun ⟨c, b⟩ => ?_⟩
  obtain ⟨a, ⟨rfl, ha, hab⟩, -⟩ := existsUnique_arrival o c (upperMark D m c == b)
  have key : ∀ x y z : Bool, (x = y ↔ x = z) → y = z := by decide
  have := upperMark_eq_iff hm a
  rw [hab, beq_iff_eq] at this
  exact List.mem_map.2 ⟨a, (mem_passages hl a).2 ha, Prod.ext rfl (key _ _ _ this)⟩

/-- **The ascending state.**  The pattern of upper strands of the ascending state of a diagram is
the ascending pattern along the visits of the crossings. -/
theorem upperMark_ascendingState (hl : IsBasePoints D o l)
    (hm : ∀ c i, m (c, i + 1) = !m (c, i)) :
    upperMark (ascendingState D l) m = Canon.SkeinState.ascendingPattern (visits m l) := by
  have hfirst : ∀ (c : D.Crossing) (a : D.Dart), firstPassage D l c = some a →
      (D.isOver a ^^ (firstPassage D l a.1).any D.isOver) = false := fun c a ha => by
    have hc : a.1 = c := by simpa using List.find?_some ha
    rw [hc, ha, Option.any_some, Bool.xor_self]
  have h : IsAscending (ascendingState D l) ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ l :=
    ⟨hl, hfirst⟩
  obtain ⟨hnd, hmem⟩ := nodup_visits hl hm
  funext c
  exact ((isAscending_iff (D := ascendingState D l) h.1 hm).1 h).eq_of_mem
    (Canon.SkeinState.isAscending_ascendingPattern _ hnd) (Finset.mem_univ c) (hmem _) (hmem _)

end Published3.Links.Ascending

/-
The maxima of a diagram and the pairs of its plat.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramPlat

/-!
# The maxima of a diagram in its plat

The maxima of a decomposed parenthesised diagram are the caps of its plat, numbered from the top.
So every component has as many maxima as its closed curve has pairs, and the diagram has base
pairs for which its integral without framing is the value of the plat.

* `Kontsevich.ParenthesizedDiagram.maxima_eq_numCaps`, `slot_edge_cap`, `numMaxima_eq_period`.
* `Kontsevich.ParenthesizedDiagram.exists_plat`: the diagram as a plat.
-/

open StrandChord StrandChord.SlicedPlat
open Autonomous.WordCat (Slab Gen)

namespace Kontsevich

namespace ParenthesizedDiagram

variable {k : ℕ} (D : ParenthesizedDiagram k) {R : Type*} [CommRing R]

/-- The maxima above a cut have given birth to all edges that are not unborn there. -/
theorem two_mul_capsAbove {j : ℕ} (hj : j ≤ D.levels.length) :
    2 * D.capsAbove j = 2 * D.dead j + Level.Shape.cutWidth D.levels j := by
  induction j with
  | zero =>
    rw [D.chained.cutWidth_zero, NonAssocWord.length_one, dead, Level.Shape.deadAt_zero]
    rfl
  | succ j ih =>
    have hj' : j < D.levels.length := hj
    have hb := D.chained.below_eq hj'
    have hw := Level.Shape.cutWidth_eq hj'
    have hd : D.dead (j + 1) = D.levels[j].deadBelow (D.dead j) :=
      Level.Shape.deadAt_succ D.levels 0 j hj'
    have hc : D.capsAbove (j + 1) = D.capsAbove j + Plat.numCaps (D.window j) := by
      simp [capsAbove, List.range_succ]
    have := ih hj'.le
    rw [hc]
    simp only [window, List.getElem?_eq_getElem hj', Option.bind_some]
    generalize D.levels[j] = l at hb hw hd
    cases l with
    | @crossing pos t i hp =>
      obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hp
      simp only [Level.Shape.deadBelow] at hd
      simp only [slab, Option.toList_some, Plat.numCaps]
      omega
    | @cap t i hp =>
      obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hp
      have hi : i < t.length := hp
      simp only [Level.Shape.deadBelow] at hd
      simp only [slab, Option.toList_some, Plat.numCaps]
      omega
    | @cup t i hp =>
      obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hp
      have hi : i < t.length := hp
      simp only [Level.Shape.deadBelow] at hd
      simp only [slab, Option.toList_some, Plat.numCaps]
      omega
    | @move rev t i A B C hp =>
      obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hp
      simp only [Level.Shape.deadBelow] at hd
      simp only [slab, Option.toList_none, Plat.numCaps]
      omega

/-- The maxima of a diagram are those of its slabs. -/
theorem maxima_eq_numCaps : D.maxima = Plat.numCaps D.slabWord := by
  have h := D.two_mul_capsAbove le_rfl
  rw [D.dead_length, Level.Shape.cutWidth_of_le le_rfl] at h
  have hrev : ∀ L : List (List (Slab TangleB.RibbonCat.sig)),
      Plat.numCaps L.reverse.flatten = (L.map Plat.numCaps).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons a L ih =>
      rw [List.reverse_cons, List.flatten_append, Plat.numCaps_append, ih]
      simp [Nat.add_comm]
  rw [slabWord, hrev, List.map_map]
  change D.maxima = D.capsAbove D.levels.length
  omega

/-- The edge born at a maximum is in the pair with the number of the maximum from the top. -/
theorem slot_edge_cap {j : ℕ} (hj : j < D.levels.length) {t : FreeMagma Unit} {i : ℕ}
    {hi : i < t.length} (hl : D.levels[j] = .cap t i (hi := hi)) {s : D.Strand} (hs : s.1 = (j + 1,
        i)) :
    (D.edge s).val / 2 = D.capsAbove j := by
  have h := D.edge_capEnd (s := s) (j := j) (by rw [hs]) hj (by rw [hl, hs]; exact Or.inl rfl)
  have h2 := D.two_mul_capsAbove hj.le
  split_ifs at h <;> omega

/-- The two edges born at a maximum lie on one closed curve. -/
theorem comp_eq_comp_even_slot {n : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}
    (hf : StrandChord.Plat.IsBase τ f) (e : Fin (2 * n)) :
    hf.comp e = hf.comp (StrandChord.Plat.even (StrandChord.Plat.slot e)) := by
  rcases Nat.mod_two_eq_zero_or_one e.val with h | h
  · rw [StrandChord.Plat.even_slot h]
  · obtain ⟨c, q, hq, h0, h1⟩ := hf.exists_cap (StrandChord.Plat.slot e)
    rw [StrandChord.Plat.odd_slot h] at h1
    have m0 := (hf.mem_order_iff _ c).1 (List.getElem_mem (Nat.lt_of_succ_lt hq))
    have m1 := (hf.mem_order_iff _ c).1 (List.getElem_mem hq)
    rw [h0] at m0
    rw [h1] at m1
    rw [m0, m1]

/-- A closed curve has as many caps as bottom pairs. -/
theorem card_comp_even_eq_period {n : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}
    (hf : StrandChord.Plat.IsBase τ f) (c : Fin k) :
    (Finset.univ.filter fun b => hf.comp (StrandChord.Plat.even b) = c).card =
      StrandChord.Plat.period τ f c := by
  rw [← Finset.card_range (StrandChord.Plat.period τ f c)]
  refine (Finset.card_bij (fun m _ => StrandChord.Plat.slot
    (τ (StrandChord.Plat.even ((StrandChord.Plat.rho τ)^[m] (f c))))) ?_ ?_ ?_).symm
  · intro m _
    rw [Finset.mem_filter, StrandChord.Plat.even_slot_apply_even hf.parity, hf.comp_apply]
    exact ⟨Finset.mem_univ _, hf.edgeComp_eq ⟨m, (StrandChord.Plat.slot_even _).symm⟩⟩
  · intro a ha b hb h
    have h' := congrArg StrandChord.Plat.even h
    rw [StrandChord.Plat.even_slot_apply_even hf.parity,
      StrandChord.Plat.even_slot_apply_even hf.parity] at h'
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.1 ha)
      (Finset.mem_range.1 hb)).1 (StrandChord.Plat.even_injective (τ.injective h'))
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨m, hm⟩ := hf.edgeComp_spec (τ.symm (StrandChord.Plat.even b))
    change hf.edgeComp _ = c at hb
    rw [hb] at hm
    obtain ⟨m', hlt, hm'⟩ := hf.exists_lt_period ⟨m, hm⟩
    refine ⟨m', Finset.mem_range.2 hlt, ?_⟩
    rw [hm', StrandChord.Plat.even_slot, Equiv.apply_symm_apply, StrandChord.Plat.slot_even]
    rw [StrandChord.Plat.val_symm_mod_two hf.parity, StrandChord.Plat.val_even]
    omega

/-- **The maxima of a component are the pairs of its closed curve.** -/
theorem numMaxima_eq_period (p : Fin k → D.Strand) (hp : ∀ c, D.componentOf (p c) = c)
    (c : Fin k) :
    D.numMaxima c = StrandChord.Plat.period D.platPerm (fun c => D.pairBelow (p c)) c := by
  set hf := D.isBase_pairBelow p hp with hhf
  rw [← card_comp_even_eq_period hf c]
  let P : ℕ → Bool := fun j => match D.levels[j]? with
    | some (.cap _ i) => decide ((j + 1, i) ∈ D.walk c)
    | _ => false
  have hfin : D.numMaxima c = (List.range D.levels.length).countP P := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map, numMaxima]
    refine List.countP_congr fun j _ => ?_
    simp only [Function.comp_apply, P, List.getElem?_eq_getElem j.isLt, Fin.getElem_fin]
    cases D.levels[(j : ℕ)] <;> simp
  have key : ∀ J ≤ D.levels.length, (List.range J).countP P =
      (Finset.univ.filter fun b : Fin D.maxima =>
        hf.comp (StrandChord.Plat.even b) = c ∧ b.val < D.capsAbove J).card := by
    intro J
    induction J with
    | zero =>
      intro _
      rw [List.range_zero, List.countP_nil, eq_comm, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
      intro b _ hb
      exact Nat.not_lt_zero _ hb.2
    | succ J ih =>
      intro hJ
      have hJ' : J < D.levels.length := hJ
      have hborn := D.two_mul_capsAbove hJ'.le
      have hborn' := D.two_mul_capsAbove hJ
      have hb := D.chained.below_eq hJ'
      have hw := Level.Shape.cutWidth_eq hJ'
      have hd : D.dead (J + 1) = D.levels[J].deadBelow (D.dead J) :=
        Level.Shape.deadAt_succ D.levels 0 J hJ'
      have hfit := D.chained.fits hJ
      change 2 * D.dead (J + 1) + _ ≤ 2 * D.maxima at hfit
      rw [List.range_succ, List.countP_append, ih hJ'.le]
      have hPJ : P J = match D.levels[J] with
          | .cap _ i => decide ((J + 1, i) ∈ D.walk c)
          | _ => false := by
        simp only [P, List.getElem?_eq_getElem hJ']
        cases D.levels[J] <;> rfl
      cases hl : D.levels[J] with
      | @cap t i hq =>
        rw [hl] at hb hw hd
        obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hq
        have hi : i < t.length := hq
        simp only [Level.Shape.deadBelow] at hd
        obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (J + 1, i) := by
          refine ⟨⟨_, D.mem_cutPoints_iff.2 ⟨?_, ?_⟩⟩, rfl⟩
          · show J + 1 < D.levels.length
            by_contra hge
            rw [Level.Shape.cutWidth_of_le (by omega : D.levels.length ≤ J + 1)] at hb
            omega
          · show i < Level.Shape.cutWidth D.levels (J + 1)
            omega
        have hes := D.slot_edge_cap hJ' hl hs
        have hcomp : hf.comp (StrandChord.Plat.even (StrandChord.Plat.slot (D.edge s))) =
            D.componentOf s := by
          rw [← comp_eq_comp_even_slot hf, D.comp_edge p hp]
        have hset : (Finset.univ.filter fun b : Fin D.maxima =>
            hf.comp (StrandChord.Plat.even b) = c ∧ b.val < D.capsAbove (J + 1)) =
            (Finset.univ.filter fun b : Fin D.maxima =>
              hf.comp (StrandChord.Plat.even b) = c ∧ b.val < D.capsAbove J) ∪
            if D.componentOf s = c then {StrandChord.Plat.slot (D.edge s)} else ∅ := by
          ext b
          by_cases hb' : b = StrandChord.Plat.slot (D.edge s)
          · subst hb'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcomp,
              StrandChord.Plat.val_slot, hes]
            split_ifs with h <;> simp [h] <;> omega
          · have : b.val ≠ D.capsAbove J := fun h => hb' (Fin.ext (by simp [hes, h]))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            split_ifs <;> simp [hb'] <;> omega
        rw [hset, List.countP_singleton, hPJ, hl]
        have hw : decide ((J + 1, i) ∈ D.walk c) = decide (D.componentOf s = c) := by
          rw [← hs]
          exact decide_eq_decide.2 (D.componentOf_eq_iff _ _).symm
        simp only [hw, decide_eq_true_eq]
        split_ifs with h
        · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
          rw [Finset.disjoint_singleton_right]
          simp [hes]
        · simp
      | @crossing pos t i hq =>
        rw [hl] at hb hw hd
        obtain ⟨e1, e2⟩ := Level.Shape.width_crossing pos t i hq
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, show D.capsAbove (J + 1) = D.capsAbove J by omega]
      | @cup t i hq =>
        rw [hl] at hb hw hd
        obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hq
        have hi : i < t.length := hq
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, show D.capsAbove (J + 1) = D.capsAbove J by omega]
      | @move rev t i A B C hq =>
        rw [hl] at hb hw hd
        obtain ⟨e1, e2⟩ := Level.Shape.width_move rev t i A B C hq
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, show D.capsAbove (J + 1) = D.capsAbove J by omega]
  rw [hfin, key _ le_rfl]
  congr 1
  ext b
  have h := D.two_mul_capsAbove le_rfl
  rw [D.dead_length, Level.Shape.cutWidth_of_le le_rfl] at h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  omega

variable [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- The permutation of the plat word of a diagram carries the bottom places of the edges to
their top places. -/
theorem toPerm_eventsWord (h : IsAssociator R Φ) :
    Braid.BraidGroup.toPerm (2 * D.maxima) (Braid.BraidGroup.mk (2 * D.maxima)
        (FreeGroup.mk (eventsWord (2 * D.maxima) (Plat.slabEvents D.slabWord) 0 0))) =
      D.platPerm := by
  have hr := Level.Shape.right_steps h (n := D.maxima) D.levels D.dirs 0 1 D.chained
  rw [NonAssocWord.length_one, Level.Shape.right_steps_eq, right_eventsValue,
    D.events_eq_slabEvents] at hr
  rw [mk_eventsWord]
  exact (right_braidRepOfPair h.isBraidingPair _ _).symm.trans hr.symm

/-- **A diagram as a plat.**  When every component has a point there are base pairs of the plat
word of the slabs of the diagram, one on each component, the cap number `j` from the top on the
component of the maximum `j`, such that every closed curve has as many pairs as its component
maxima and the integral of the diagram without framing is the value of the plat. -/
theorem exists_plat (h : IsAssociator R Φ) (hne : ∀ c, D.walk c ≠ []) {n : ℕ}
    (hn : Plat.numCaps D.slabWord = n) {τ : Equiv.Perm (Fin (2 * n))}
    (hτ : Braid.BraidGroup.toPerm (2 * n) (Braid.BraidGroup.mk _ (FreeGroup.mk
      (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0))) = τ) :
    ∃ (f : Fin k → Fin n) (g : Fin n → Fin k),
      StrandChord.Plat.IsBase τ f ∧
      (∀ c, g (f c) = c) ∧
      (∀ b, g (StrandChord.Plat.rho τ b) = g b) ∧
      (∀ (j : ℕ) (hj : j < D.levels.length) (t : FreeMagma Unit) (i : ℕ)
        {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → ∀ b : Fin n, b.val =
            D.capsAbove j →
          (j + 1, i) ∈
            D.walk (g (StrandChord.Plat.slot (τ.symm (StrandChord.Plat.even b))))) ∧
      (∀ c, D.numMaxima c = StrandChord.Plat.period τ f c) ∧
      ChordDiagram.Space.Completed.toReduced R k (D.combinatorialIntegral Φ) =
        StrandChord.Plat.comb h (eventsWord (2 * n) (Plat.slabEvents D.slabWord) 0 0) f := by
  obtain rfl : D.maxima = n := D.maxima_eq_numCaps.trans hn
  obtain rfl : D.platPerm = τ := (D.toPerm_eventsWord h).symm.trans hτ
  obtain ⟨p, hp⟩ : ∃ p : Fin k → D.Strand, ∀ c, D.componentOf (p c) = c := by
    refine ⟨fun c => (D.strandsAlong c).head (by simp [strandsAlong, hne c]), fun c => ?_⟩
    exact (D.mem_strandsAlong_iff _ c).1 (List.head_mem _)
  have hf := D.isBase_pairBelow p hp
  refine ⟨fun c => D.pairBelow (p c), fun b => hf.edgeComp (StrandChord.Plat.even b), hf,
    fun c => hf.edgeComp_eq ⟨0, (StrandChord.Plat.slot_even _).symm⟩, fun b => ?_,
    fun j hj t i hi hl b hb => ?_, D.numMaxima_eq_period p hp,
    D.events_eq_slabEvents ▸ D.toReduced_combinatorialIntegral R h p hp⟩
  · obtain ⟨m, hm⟩ := hf.edgeComp_spec (StrandChord.Plat.even b)
    rw [StrandChord.Plat.slot_even] at hm
    refine hf.edgeComp_eq ⟨m + 1, ?_⟩
    rw [Function.iterate_succ_apply', hm, StrandChord.Plat.slot_even]
  · obtain ⟨e1, e2⟩ := Level.Shape.width_cap t i hi
    have hbw := D.chained.below_eq hj
    rw [hl] at hbw
    obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (j + 1, i) := by
      refine ⟨⟨_, D.mem_cutPoints_iff.2 ⟨?_, ?_⟩⟩, rfl⟩
      · show j + 1 < D.levels.length
        by_contra hge
        rw [Level.Shape.cutWidth_of_le (by omega : D.levels.length ≤ j + 1)] at hbw
        omega
      · show i < Level.Shape.cutWidth D.levels (j + 1)
        omega
    rw [← hs, ← D.componentOf_eq_iff]
    show _ = hf.edgeComp _
    rw [StrandChord.Plat.even_slot (by
      rw [StrandChord.Plat.val_symm_mod_two hf.parity, StrandChord.Plat.val_even]; omega),
      ← hf.comp_apply, Equiv.apply_symm_apply,
      show b = StrandChord.Plat.slot (D.edge s) from Fin.ext (by
        rw [StrandChord.Plat.val_slot, D.slot_edge_cap hj hl hs, hb]),
      ← comp_eq_comp_even_slot hf]
    exact (D.comp_edge p hp s).symm

end ParenthesizedDiagram

end Kontsevich

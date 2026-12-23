/-
Minima of link diagrams, and the order of the levels in the combinatorial Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramCaps
import Canon.Lemmas.StrandChord.GlueSupport

/-!
# Levels of a decomposed link diagram

The levels of a diagram have their chords on different strands, so their elements commute. A
component of a link passes as many minima as maxima.

## Main results

* `FurtherNotions.commute_levelValue`: the elements of the levels commute.
* `FurtherNotions.countP_minima_eq_numMaxima`: every component has as many minima as maxima.
-/

open Kontsevich StrandChord

namespace FurtherNotions

variable {k : ℕ} (D : ParenthesizedDiagram k)

/-- **The elements of the levels commute**, as their chords lie on different strands. -/
theorem commute_levelValue {R : Type*} [CommRing R] [Algebra ℚ R]
    (Φ : CompletedChordAlgebra R (Fin 3)) (i j : Fin D.levels.length) :
    Commute (D.levelValue Φ i) (D.levelValue Φ j) := by
  rcases eq_or_ne i j with rfl | hij
  · exact Commute.refl _
  refine CompletedChordAlgebra.commute_of_supportedOn_of_disjoint ?_
    (CompletedChordAlgebra.supportedOn_pull _ _) (CompletedChordAlgebra.supportedOn_pull _ _)
  refine Set.disjoint_left.2 fun s hi hj => hij (Fin.ext ?_)
  have h : ∀ l : Fin D.levels.length, (if h : s.1.1 = (l : ℕ) ∧ s.1.2 < D.levels[l].width then
      some (⟨s.1.2, h.2⟩ : Fin D.levels[l].width) else none) ≠ none → s.1.1 = (l : ℕ) := by
    intro l hl
    by_contra hne
    exact hl (dif_neg fun h => hne h.1)
  exact (h i hi).symm.trans (h j hj)

/-- A closed curve of a plat has as many bottom pairs as its period. -/
theorem card_edgeComp_even_eq_period {n : ℕ} {τ : Equiv.Perm (Fin (2 * n))} {f : Fin k → Fin n}
    (hf : Plat.IsBase τ f) (c : Fin k) :
    (Finset.univ.filter fun b => hf.edgeComp (Plat.even b) = c).card = Plat.period τ f c := by
  rw [← Finset.card_range (Plat.period τ f c)]
  refine (Finset.card_bij (fun m _ => (Plat.rho τ)^[m] (f c)) ?_ ?_ ?_).symm
  · intro m _
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hf.edgeComp_eq ⟨m, (Plat.slot_even _).symm⟩⟩
  · intro a ha b hb h
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod (Finset.mem_range.1 ha)
      (Finset.mem_range.1 hb)).1 h
  · intro b hb
    obtain ⟨m, hm⟩ := hf.exists_lt_period (hf.edgeComp_spec (Plat.even b))
    rw [(Finset.mem_filter.1 hb).2, Plat.slot_even] at hm
    exact ⟨m, Finset.mem_range.2 hm.1, hm.2⟩

/-- **Every component has as many minima as maxima.** -/
theorem countP_minima_eq_numMaxima (c : Fin k) :
    ((List.finRange D.levels.length).countP fun j => match D.levels[j] with
      | .cup _ i => decide (((j : ℕ), i) ∈ D.walk c)
      | _ => false) = D.numMaxima c := by
  obtain ⟨p, hp⟩ : ∃ p : Fin k → D.Strand, ∀ c, D.componentOf (p c) = c := by
    refine ⟨fun c => (D.strandsAlong c).head ?_, fun c => ?_⟩
    · simp [ParenthesizedDiagram.strandsAlong, D.walk_ne_nil c]
    · exact (D.mem_strandsAlong_iff _ c).1 (List.head_mem _)
  rw [D.numMaxima_eq_period p hp]
  set hf := D.isBase_pairBelow p hp with hhf
  rw [← card_edgeComp_even_eq_period hf c]
  let P : ℕ → Bool := fun j => match D.levels[j]? with
    | some (.cup _ i) => decide ((j, i) ∈ D.walk c)
    | _ => false
  have hfin : ((List.finRange D.levels.length).countP fun j => match D.levels[j] with
      | .cup _ i => decide (((j : ℕ), i) ∈ D.walk c)
      | _ => false) = (List.range D.levels.length).countP P := by
    rw [← List.map_coe_finRange_eq_range, List.countP_map]
    refine List.countP_congr fun j _ => ?_
    simp only [Function.comp_apply, P, List.getElem?_eq_getElem j.isLt, Fin.getElem_fin]
    cases D.levels[(j : ℕ)] <;> simp
  have key : ∀ J ≤ D.levels.length, (List.range J).countP P =
      (Finset.univ.filter fun b : Fin D.maxima =>
        hf.edgeComp (Plat.even b) = c ∧ b.val < D.dead J).card := by
    intro J
    induction J with
    | zero =>
      intro _
      rw [List.range_zero, List.countP_nil, eq_comm, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro b _ hb
      rw [ParenthesizedDiagram.dead, Level.Shape.deadAt_zero] at hb
      exact Nat.not_lt_zero _ hb.2
    | succ J ih =>
      intro hJ
      have hJ' : J < D.levels.length := hJ
      have hw := Level.Shape.cutWidth_eq hJ'
      have hd : D.dead (J + 1) = D.levels[J].deadBelow (D.dead J) :=
        Level.Shape.deadAt_succ D.levels 0 J hJ'
      rw [List.range_succ, List.countP_append, ih hJ'.le]
      have hPJ : P J = match D.levels[J] with
          | .cup _ i => decide ((J, i) ∈ D.walk c)
          | _ => false := by
        simp only [P, List.getElem?_eq_getElem hJ']
        cases D.levels[J] <;> rfl
      cases hl : D.levels[J] with
      | @cup t i hq =>
        rw [hl] at hw hd
        obtain ⟨e1, e2⟩ := Level.Shape.width_cup t i hq
        have hi : i < t.length := hq
        simp only [Level.Shape.deadBelow] at hd
        obtain ⟨s, hs⟩ : ∃ s : D.Strand, s.1 = (J, i) :=
          ⟨⟨_, D.mem_cutPoints_iff.2 ⟨hJ', by
            show i < Level.Shape.cutWidth D.levels J
            omega⟩⟩, rfl⟩
        obtain ⟨⟨x, hx, hex⟩, -⟩ := D.edge_cupEnd (s := s) (by rw [hs]; exact hJ')
          (by simp only [hs, hl]; exact Or.inl rfl)
        have hslot : (Plat.slot x).val = D.dead J := by
          rw [Plat.val_slot, hx, hs]
          split_ifs <;> dsimp only <;> omega
        have hcomp : hf.edgeComp (Plat.even (Plat.slot x)) = D.componentOf s := by
          rw [← D.comp_edge p hp s, hex, ← hhf, hf.comp_apply]
          obtain ⟨m, hm⟩ := hf.edgeComp_spec x
          exact hf.edgeComp_eq ⟨m, by rw [hm, Plat.slot_even]⟩
        have hset : (Finset.univ.filter fun b : Fin D.maxima =>
            hf.edgeComp (Plat.even b) = c ∧ b.val < D.dead (J + 1)) =
            (Finset.univ.filter fun b : Fin D.maxima =>
              hf.edgeComp (Plat.even b) = c ∧ b.val < D.dead J) ∪
            if D.componentOf s = c then {Plat.slot x} else ∅ := by
          ext b
          by_cases hb' : b = Plat.slot x
          · subst hb'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcomp,
              hslot]
            split_ifs with h <;> simp [h]; omega
          · have : b.val ≠ D.dead J := fun h => hb' (Fin.ext (by rw [hslot, h]))
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            split_ifs <;> simp [hb'] <;> omega
        rw [hset, List.countP_singleton, hPJ, hl]
        have hw : decide ((J, i) ∈ D.walk c) = decide (D.componentOf s = c) := by
          rw [← hs]
          exact decide_eq_decide.2 (D.componentOf_eq_iff _ _).symm
        simp only [hw, decide_eq_true_eq]
        split_ifs with h
        · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
          rw [Finset.disjoint_singleton_right, Finset.mem_filter, hslot]
          exact fun h => lt_irrefl _ h.2.2
        · simp
      | crossing =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
      | cap =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
      | move =>
        rw [hl] at hd
        simp only [Level.Shape.deadBelow] at hd
        simp [hPJ, hl, hd]
  rw [hfin, key _ le_rfl, D.dead_length]
  congr 1
  ext b
  simp

end FurtherNotions

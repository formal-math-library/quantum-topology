/-
The code of a necklace of bigons.
-/
import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Knot.Menasco.DehnPeripheral
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# A necklace of bigons is the closure of a two-strand braid

If the regions of one colour of a connected reduced prime alternating code are all bigons, each
crossing is joined to a next one by two arcs and to a previous one by the two others. The
crossings then form one cycle, and the code is a relabelling of that of the closed braid on two
strands with as many letters as crossings, all equal.

## Main results

* `Knot.Menasco.iso_closureDiagram_of_bigon`: the same with the bigons given at the ends of one
  kind;
* `Knot.Menasco.exists_iso_closureDiagram_of_isNecklace`: a necklace is a closed two-strand braid.
-/

namespace Knot.Menasco

open Diagram Function

variable {D : PD} {o : Bool}

/-- Two ends of one kind at a crossing are equal or opposite. -/
theorem eq_or_eq_opp {c : D.Crossing} {i j : ZMod 4}
    (h : D.isOver (c, i) = D.isOver (c, j)) : i = j ∨ i = j + 2 := by
  rw [PD.isOver_eq, PD.isOver_eq] at h
  revert h
  generalize D.oddOver c = b
  revert b i j
  decide

/-- If at every end of the kind `o` the arc and that of the next end counterclockwise bound a
bigon, and no arc is a kink, the code is that of a closed two-strand braid with equal letters. -/
theorem iso_closureDiagram_of_bigon (hc : D.IsConnected) (ha : D.IsAlternating)
    (hk : ∀ d, D.edge d ≠ D.rot d)
    (hB : ∀ d, D.isOver d = o → D.edge (D.rot d) = ((D.edge d).1, (D.edge d).2 - 1))
    (c₀ : D.Crossing) :
    (Braid.closureDiagram (n := 2) (List.replicate D.numCrossings ((0 : Fin (2 - 1)), o))).Iso D := by
  have hl : D.loops = 0 := by
    rcases hc with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact absurd c₀.isLt (by omega)
    · exact h0
  have hpre := (hc.resolve_left fun h => absurd c₀.isLt (by omega)).2.preconnected
  -- an end of the kind `o` to start from
  obtain ⟨s, hs⟩ : ∃ s, D.isOver s = o := by
    by_cases h : D.isOver (c₀, 0) = o
    · exact ⟨_, h⟩
    · refine ⟨D.rot (c₀, 0), ?_⟩
      rw [PD.isOver_rot_eq_not]
      revert h
      cases D.isOver (c₀, 0) <;> cases o <;> simp
  -- the step along the necklace
  let τ : D.Dart → D.Dart := fun d => D.rot (D.edge d)
  have hτo : ∀ d, D.isOver d = o → D.isOver (τ d) = o := fun d hd => by
    show D.isOver (D.rot (D.edge d)) = o
    rw [PD.isOver_rot_eq_not, ha d, Bool.not_not, hd]
  have hτinj : Injective τ := fun x y h => by
    have h' : D.edge x = D.edge y := by
      simpa [τ, PD.rot, Prod.ext_iff] using h
    simpa [D.edge_edge] using congrArg D.edge h'
  let orb : ℕ → D.Dart := fun j => τ^[j] s
  have horb : ∀ j, D.isOver (orb j) = o := fun j => by
    induction j with
    | zero => exact hs
    | succ j ih =>
      simp only [orb, iterate_succ_apply']
      exact hτo _ ih
  have hsucc : ∀ j, D.edge (orb j) = ((orb (j + 1)).1, (orb (j + 1)).2 - 1) := fun j => by
    simp [orb, iterate_succ_apply', τ, PD.rot]
  have hsucc' : ∀ j, D.edge (D.rot (orb j)) = ((orb (j + 1)).1, (orb (j + 1)).2 - 2) := fun j => by
    rw [hB _ (horb j), hsucc]
    exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i - 1 - 1 = i - 2) _)
  -- two ends of the walk are never opposite
  have hopp : ∀ m i, orb (i + m) ≠ ((orb i).1, (orb i).2 + 2) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
      intro i e
      exact (by decide : ∀ x : ZMod 4, x ≠ x + 2) _ (congrArg Prod.snd e)
    | one =>
      intro i e
      refine hk (orb i) ?_
      rw [hsucc, e]
      exact Prod.ext rfl ((by decide : ∀ x : ZMod 4, x + 2 - 1 = x + 1) _)
    | more m ih _ =>
      intro i e
      refine ih (i + 1) ?_
      have h : D.edge (orb (i + m + 1)) = D.rot (orb i) := by
        rw [hsucc, show i + m + 1 + 1 = i + (m + 2) by omega, e]
        exact Prod.ext rfl ((by decide : ∀ x : ZMod 4, x + 2 - 1 = x + 1) _)
      have h' := congrArg D.edge h
      rw [D.edge_edge, hsucc'] at h'
      rw [show i + 1 + m = i + m + 1 by omega, h']
      exact Prod.ext rfl ((by decide : ∀ x : ZMod 4, x - 2 = x + 2) _)
  have hinj : ∀ i j, (orb i).1 = (orb j).1 → orb i = orb j := by
    intro i j e
    rcases eq_or_eq_opp (c := (orb i).1) (i := (orb i).2) (j := (orb j).2)
        (by rw [horb i]; rw [e]; exact (horb j).symm) with h | h
    · exact Prod.ext e h
    · rcases le_total j i with hle | hle
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hopp m j (Prod.ext e h) |>.elim
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
        exact hopp m i (Prod.ext e.symm
          ((by decide : ∀ x y : ZMod 4, x = y + 2 → y = x + 2) _ _ h)) |>.elim
  -- the period
  have hper : s ∈ periodicPts τ := hτinj.mem_periodicPts s
  set p := minimalPeriod τ s
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts hper
  have horbp : ∀ j, orb (j % p) = orb j := fun j => iterate_mod_minimalPeriod_eq
  have hprev : ∀ j, orb (j + p) = orb j := fun j => by
    rw [← horbp (j + p), Nat.add_mod_right, horbp]
  -- the crossings on the walk are all of them
  have hall : ∀ c, ∃ j, (orb j).1 = c := by
    have hclosed : ∀ j (i : ZMod 4), ∃ j', (orb j').1 = (D.edge ((orb j).1, i)).1 := by
      intro j i
      obtain rfl | rfl | rfl | rfl := (by decide : ∀ x y : ZMod 4,
        y = x ∨ y = x + 1 ∨ y = x - 2 ∨ y = x - 1) (orb j).2 i
      · exact ⟨j + 1, (congrArg Prod.fst (hsucc j)).symm⟩
      · exact ⟨j + 1, (congrArg Prod.fst (hsucc' j)).symm⟩
      all_goals
        refine ⟨j + (p - 1), ?_⟩
        have e : orb (j + (p - 1) + 1) = orb j := by
          rw [show j + (p - 1) + 1 = j + p by omega, hprev]
      · have h := congrArg D.edge (hsucc' (j + (p - 1)))
        rw [e, D.edge_edge] at h
        rw [← h]
        rfl
      · have h := congrArg D.edge (hsucc (j + (p - 1)))
        rw [e, D.edge_edge] at h
        rw [← h]
    intro c
    obtain ⟨w⟩ := hpre (orb 0).1 c
    suffices H : ∀ {u v : D.Crossing} (_ : SimpleGraph.Walk
        (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c') u v),
        (∃ j, (orb j).1 = u) → ∃ j, (orb j).1 = v from H w ⟨0, rfl⟩
    intro u v w
    induction w with
    | nil => exact id
    | @cons a b _ hab _ ih =>
      rintro ⟨j, rfl⟩
      refine ih ?_
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · obtain ⟨j', hj'⟩ := hclosed j i
        exact ⟨j', hj'.trans hi⟩
      · have hb : D.edge (b, i) = ((orb j).1, (D.edge (b, i)).2) := Prod.ext hi rfl
        obtain ⟨j', hj'⟩ := hclosed j (D.edge (b, i)).2
        rw [← hb, D.edge_edge] at hj'
        exact ⟨j', hj'⟩
  have hbij : Bijective fun j : Fin p => (orb j).1 := by
    refine ⟨fun i j e => ?_, fun c => ?_⟩
    · exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).1 (hinj i j e))
    · obtain ⟨j, hj⟩ := hall c
      exact ⟨⟨j % p, Nat.mod_lt _ hp0⟩, by simp only [horbp]; exact hj⟩
  have hpn : p = D.numCrossings := by
    simpa using Fintype.card_of_bijective hbij
  -- the word and its strands
  set w : List (Fin (2 - 1) × Bool) :=
    List.replicate D.numCrossings ((0 : Fin (2 - 1)), o) with hw
  have hget : ∀ j : Fin w.length, w.get j = ((0 : Fin (2 - 1)), o) := fun j =>
    List.eq_of_mem_replicate (n := D.numCrossings) (hw ▸ List.get_mem w j)
  have hlen : w.length = p := by simp [hw, hpn]
  have hnext : ∀ q, (q = 0 ∨ q = 1) → ∀ j : Fin w.length,
      (Braid.nextLetterAt w q j).val = (j.val + 1) % w.length := by
    intro q hq j
    have hat : Braid.lettersAt w q = List.finRange w.length :=
      List.filter_eq_self.2 fun i _ => decide_eq_true (by
        rw [hget]
        rcases hq with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl)
    have hj : j = (List.finRange w.length)[j.val]'(by simp) := by simp
    have := List.formPerm_apply_getElem _ (List.nodup_finRange w.length) j.val (by simp)
    rw [← hj] at this
    simp only [Braid.nextLetterAt, hat, this]
    simp
  let e : Fin w.length ≃ D.Crossing := (finCongr hlen).trans (Equiv.ofBijective _ hbij)
  let r : Fin w.length → ZMod 4 := fun j => (orb j).2 - 3
  refine ⟨?_, e, r, ?_, ?_⟩
  · show (Finset.univ.filter fun q : Fin 2 =>
      ∀ a ∈ w, q.val ≠ a.1.val ∧ q.val ≠ a.1.val + 1).card = D.loops
    rw [hl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _ h
    obtain ⟨h0, h1⟩ := h ((0 : Fin (2 - 1)), o) (List.mem_replicate.2 ⟨by omega, rfl⟩)
    fin_cases q
    · exact h0 rfl
    · exact h1 rfl
  · -- the arcs below a crossing go to the next one
    let μ : Fin w.length × ZMod 4 → D.Dart := fun d => (e d.1, d.2 + r d.1)
    suffices H : ∀ (d : Fin w.length × ZMod 4), d.2 = 0 ∨ d.2 = 3 →
        D.edge (μ d) = μ (Braid.closureEdge w d) by
      intro c i
      show D.edge (μ (c, i)) = μ (Braid.closureEdge w (c, i))
      by_cases hd : i = 0 ∨ i = 3
      · exact H _ hd
      · have h := H _ ((Braid.closureEdge_below_iff w (c, i)).2 hd)
        rw [Braid.closureEdge_closureEdge] at h
        rw [← h, D.edge_edge]
    rintro ⟨j, i⟩ hd
    rcases hd with rfl | rfl
    all_goals
      have hj' : ∀ q, (q = 0 ∨ q = 1) →
          orb (Braid.nextLetterAt w q j).val = orb (j.val + 1) := fun q hq => by
        simp only [hnext q hq, hlen, horbp]
    · rw [show Braid.closureEdge w (j, 0) = (Braid.nextLetterAt w 1 j, 1) by
        simp [Braid.closureEdge, Braid.dartPosition, Braid.dartAt]]
      show D.edge ((orb j).1, 0 + ((orb j).2 - 3)) =
        ((orb (Braid.nextLetterAt w 1 j).val).1, 1 + ((orb (Braid.nextLetterAt w 1 j).val).2 - 3))
      rw [hj' 1 (.inr rfl), (by decide : ∀ x : ZMod 4, 0 + (x - 3) = x + 1) (orb j).2,
        (by decide : ∀ x : ZMod 4, 1 + (x - 3) = x - 2) (orb (j.val + 1)).2]
      exact hsucc' j
    · rw [show Braid.closureEdge w (j, 3) = (Braid.nextLetterAt w 0 j, 2) by
        simp +decide [Braid.closureEdge, Braid.dartPosition, Braid.dartAt]]
      show D.edge ((orb j).1, 3 + ((orb j).2 - 3)) =
        ((orb (Braid.nextLetterAt w 0 j).val).1, 2 + ((orb (Braid.nextLetterAt w 0 j).val).2 - 3))
      rw [hj' 0 (.inl rfl), add_sub_cancel,
        (by decide : ∀ x : ZMod 4, 2 + (x - 3) = x - 1) (orb (j.val + 1)).2]
      exact hsucc j
  · intro (c : Fin w.length) i
    show D.isOver ((orb c).1, i + ((orb c).2 - 3)) = (decide (i = 1 ∨ i = 3) == (w.get c).2)
    have h : D.isOver ((orb c).1, (orb c).2) = o := horb c
    rw [PD.isOver_eq] at h
    rw [hget, PD.isOver_eq]
    exact (by decide : ∀ (b o : Bool) (x i : ZMod 4), (decide (x = 1 ∨ x = 3) == b) = o →
      (decide (i + (x - 3) = 1 ∨ i + (x - 3) = 3) == b) = (decide (i = 1 ∨ i = 3) == o))
      _ _ _ i h

/-- **A necklace of bigons is a closed two-strand braid.**  If the regions of one colour of a
connected reduced prime alternating code are all bigons, the code is a relabelling of that of the
closure of the braid on two strands with as many letters as crossings, all equal. -/
theorem exists_iso_closureDiagram_of_isNecklace (hc : D.IsConnected) (hr : D.IsReduced)
    (ha : D.IsAlternating) (hp : D.IsPrime) {d₀ : D.Dart}
    (hN : (arcData D hc hr ha hp d₀).IsNecklace) :
    ∃ b : Bool,
      (Braid.closureDiagram (n := 2) (List.replicate D.numCrossings ((0 : Fin (2 - 1)), b))).Iso D := by
  have hk : ∀ d, D.edge d ≠ D.rot d := fun d e => by
    have h := (region_edge D d).2
    rw [e] at h
    exact region_ne D hr ((by decide : ∀ x : ZMod 4, x + 1 + 1 ≠ x) d.2) h
  rcases hN with hN | hN
  · refine ⟨true, iso_closureDiagram_of_bigon hc ha hk (fun d hd => ?_) d₀.1⟩
    have h := hN d
    simpa [arcData, squareData, hd, ha d] using h
  · refine ⟨false, iso_closureDiagram_of_bigon hc ha hk (fun d hd => ?_) d₀.1⟩
    have h := hN d
    simpa [arcData, squareData, ArcData.transpose, hd, ha d] using h

end Knot.Menasco

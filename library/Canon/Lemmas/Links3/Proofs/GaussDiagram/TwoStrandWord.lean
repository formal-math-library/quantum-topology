import Canon.Braid.ClosureDiagram
import Canon.Lemmas.Links3.Proofs.GaussDiagram.SignedWordTriangle
import Canon.Published3.Virtual.GaussMoves
import Canon.Published3.Virtual.GaussOfDiagram
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.Exclusions
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.FromCode

/-!
# The signed Gauss words of the closed braids on two strands

The tabulation of the small knots writes the closure of a braid on two strands with `k` equal
letters, for odd `k`, as the signed Gauss word `SignedWord.twoStrandWord`. This is the Gauss diagram
of the official diagram of the closed braid.

## Main results

* `Published3.Links.SignedWord.isIso_twoStrandWord`
-/

open VolumeConjecture.Expansion VolumeConjecture.Expansion.SignedWord

namespace Published3.Links.SignedWord

/-- The passage after the one that leaves its crossing at the dart `d`. -/
theorem next_gaussDiagramOf_of_out {P : Diagram.PD} {o : P.Orientation} {d : P.Dart}
    (h : o.out d = true) : (gaussDiagramOf P o).next (d.1, !P.isOver d) =
      ((P.edge d).1, !P.isOver (P.edge d)) := by
  have key : ∀ i : ZMod 4, i + 2 = i + 1 + 1 := by decide
  have hopp (d : P.Dart) : P.isOver (P.opp d) = P.isOver d := by
    have h : P.isOver (d.1, d.2 + 1 + 1) = P.isOver d :=
      (P.isOver_rot d.1 (d.2 + 1)).trans (by rw [P.isOver_rot, Bool.not_not])
    rwa [← key] at h
  have h1 : (passageEquiv P o).symm (d.1, !P.isOver d) = ⟨d, h⟩ :=
    (passageEquiv P o).symm_apply_apply ⟨d, h⟩
  rw [← hopp (P.edge d)]
  exact congrArg (fun x : {d : P.Dart // o.out d = true} =>
    ((P.edge x.1).1, !P.isOver (P.opp (P.edge x.1)))) h1

/-- In the closure of a braid word on two strands with equal letters the upper and the lower
passages alternate, in the order of the letters. -/
theorem next_gaussDiagramOf_closureDiagram {w : List (Fin (2 - 1) × Bool)} {s : Bool}
    (hw : ∀ i, (w.get i).2 = s) (j : Fin w.length) (c : Bool) :
    (gaussDiagramOf (Braid.closureDiagram w) (Braid.closureOrientation w)).next (j, c) =
      ((List.finRange w.length).formPerm j, !c) := by
  have h1 : ∀ i : Fin w.length, (w.get i).1.val = 0 := fun i => by omega
  have h2 : ∀ p < 2, Braid.nextLetterAt w p = (List.finRange w.length).formPerm := fun p hp => by
    refine congrArg List.formPerm (List.filter_eq_self.2 fun i _ => decide_eq_true ?_)
    rw [h1]
    omega
  have h3 : ∀ e i : ZMod 4, (Braid.closureOrientation w).out (j, e) = true →
      (decide (e = 1 ∨ e = 3) == s) = !c → (decide (i = 1 ∨ i = 3) == s) = c →
      Braid.closureEdge w (j, e) = ((List.finRange _).formPerm j, i) →
      (gaussDiagramOf (Braid.closureDiagram w) (Braid.closureOrientation w)).next (j, c) =
        ((List.finRange _).formPerm j, !c) := fun e i ho h0 h1 he => by
    have h := next_gaussDiagramOf_of_out ho
    have h4 : (Braid.closureDiagram w).isOver (j, e) = !c :=
      (congrArg (_ == ·) (hw j)).trans h0
    have h5 : (Braid.closureDiagram w).isOver ((Braid.closureDiagram w).edge (j, e)) = c :=
      (congrArg (Braid.closureDiagram w).isOver he).trans ((congrArg (_ == ·) (hw _)).trans h1)
    rw [h4, h5, Bool.not_not] at h
    exact h.trans (congrArg (·, !c) (congrArg Prod.fst he))
  have h6 : (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 := by decide
  rcases Bool.eq_or_eq_not c s with rfl | rfl
  · refine h3 0 1 rfl (by cases c <;> decide) (by cases c <;> decide) ?_
    simp [Braid.closureEdge, Braid.dartPosition, Braid.dartAt, h2]
  · refine h3 3 2 rfl (by cases s <;> decide) (by cases s <;> decide) ?_
    simp [Braid.closureEdge, Braid.dartPosition, Braid.dartAt, h2, h6]

/-- The visits of the word of a closed braid on two strands. -/
theorem next_gauss_twoStrandWord {k : ℕ} (hk : Odd k) (b s : Bool)
    (j : Fin (twoStrandWord k b s).size) (c : Bool) :
    (twoStrandWord k b s).gauss.next (j, c) = ((List.finRange _).formPerm j, !c) := by
  have hn : (twoStrandWord k b s).size = k := List.length_replicate
  let f : ℕ → Fin (twoStrandWord k b s).size × Bool := fun i =>
    (⟨i % k, (Nat.mod_lt i hk.pos).trans_eq hn.symm⟩, (i + bif b then 1 else 0) % 2 == 1)
  have hv : (twoStrandWord k b s).visits = (List.range (2 * k)).map f := visits_eq <| by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    have h := Nat.mod_two_eq_zero_or_one (i + bif b then 1 else 0)
    rcases h with h | h <;> simp [f, visitCode, h]
  have hpar (x : ℕ) : ((x + 1) % 2 == 1) = !(x % 2 == 1) := by
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.add_mod, h]
  obtain ⟨m, hm⟩ := hk
  have hmod (i : ℕ) (hi : i < 2 * k) : i % k = i ∧ i < k ∨ i % k + k = i ∧ k ≤ i := by
    rcases Nat.lt_or_ge i k with h | h
    · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
    · refine Or.inr ⟨?_, h⟩
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
  have hf (i i' : ℕ) (hi : i < 2 * k) (hi' : i' < 2 * k) (h : f i = f i') : i = i' := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    have h1' : i % k = i' % k := congrArg Fin.val h1
    have h2' : (i + bif b then 1 else 0) % 2 = 1 ↔ (i' + bif b then 1 else 0) % 2 = 1 := by
      simpa [f] using h2
    have := hmod i hi
    have := hmod i' hi'
    omega
  have hnd : ((List.range (2 * k)).map f).Nodup := List.Nodup.map_on
    (fun i hi i' hi' h => hf i i' (List.mem_range.1 hi) (List.mem_range.1 hi') h) List.nodup_range
  obtain ⟨i, hi, hij⟩ : ∃ i < 2 * k, f i = (j, c) := by
    have hj : j.1 < k := j.2.trans_eq hn
    by_cases h : ((j.1 + bif b then 1 else 0) % 2 == 1) = c
    · exact ⟨j, by omega, Prod.ext (Fin.ext (Nat.mod_eq_of_lt hj)) h⟩
    · refine ⟨j + k, by omega, Prod.ext (Fin.ext ?_) ?_⟩
      · exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt hj)
      · have e : (j.1 + k + bif b then 1 else 0) % 2 = (j.1 + (bif b then 1 else 0) + 1) % 2 := by
          omega
        change ((j.1 + k + bif b then 1 else 0) % 2 == 1) = c
        rw [e, hpar]
        exact Bool.not_eq_eq_eq_not.2 (Bool.eq_not_of_ne h)
  have h1 := List.formPerm_apply_getElem _ hnd i (by simpa using hi)
  have h2 := List.formPerm_apply_getElem _ (List.nodup_finRange (twoStrandWord k b s).size) j
    (by simp)
  simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range, hij,
    List.getElem_finRange, List.length_finRange] at h1 h2
  change (twoStrandWord k b s).visits.formPerm (j, c) = _
  rw [hv, h1]
  refine Prod.ext (Fin.ext ?_) ?_
  · have h3 : ((List.finRange _).formPerm j).1 = (j.1 + 1) % (twoStrandWord k b s).size :=
      congrArg Fin.val h2
    have h4 : i % k = j.1 := congrArg (·.1.1) hij
    refine Eq.trans ?_ (h3.trans (congrArg _ hn)).symm
    rw [← h4, Nat.mod_add_mod]
    exact Nat.mod_mul_left_mod _ _ _
  · have h3 : ((i + bif b then 1 else 0) % 2 == 1) = c := congrArg Prod.snd hij
    change (((i + 1) % (2 * k) + bif b then 1 else 0) % 2 == 1) = !c
    rw [← h3, ← hpar, add_right_comm, ← Nat.mod_add_mod, Nat.mod_mul_right_mod, Nat.mod_add_mod]

/-- **The closed braids on two strands.** For odd `k` the word `twoStrandWord k b s` is the Gauss
diagram of the closed braid on two strands with `k` letters that are generators for `s = true` and
inverses of generators for `s = false`. -/
theorem isIso_twoStrandWord {k : ℕ} (hk : Odd k) (b s : Bool) :
    GaussDiagram.IsIso (linkGauss (twoStrandWord k b s))
      (gaussDiagramOf (Braid.closureDiagram (List.replicate k ((0 : Fin (2 - 1)), s)))
        (Braid.closureOrientation _)) := by
  have hs : (twoStrandWord k b s).size = k := List.length_replicate
  have hl : (List.replicate k ((0 : Fin (2 - 1)), s)).length = k := List.length_replicate
  have hc {n m : ℕ} (h : n = m) (x : Fin n) :
      (List.finRange m).formPerm (finCongr h x) = finCongr h ((List.finRange n).formPerm x) := by
    subst h
    rfl
  refine ⟨finCongr (hs.trans hl.symm), fun a => ?_, fun p => ?_, ?_⟩
  · have h1 : (twoStrandWord k b s).signs[a] = s := List.getElem_replicate _
    have h2 (c : Fin (List.replicate k ((0 : Fin (2 - 1)), s)).length) :
        ((List.replicate k ((0 : Fin (2 - 1)), s)).get c).2 = s := by simp
    simp only [gaussDiagramOf, Diagram.PD.sign, Diagram.PD.oddOver, Braid.closureDiagram,
      Braid.closureOrientation, h1, h2]
    cases s <;> rfl
  · have h := next_gauss_twoStrandWord hk b s p.1 (!p.2)
    refine (next_gaussDiagramOf_closureDiagram (s := s) (fun i => by simp) _ _).trans ?_
    refine Prod.ext ((hc _ _).trans (congrArg _ (congrArg Prod.fst h).symm)) ?_
    exact (congrArg (!·.2) h).trans (Bool.not_not _) |>.symm
  · have h : (Finset.univ.filter fun x : Fin 2 => ¬x = 0 ∧ ¬x.1 = 1).card = 0 := by decide
    simp [gaussDiagramOf, Braid.closureDiagram, hs, hk.pos.ne', h]

end Published3.Links.SignedWord

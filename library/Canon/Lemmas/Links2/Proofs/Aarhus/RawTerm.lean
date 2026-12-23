import Canon.Aarhus.Proofs.FramingLiftRepresentatives

/-!
# The Kontsevich integral of a tangle before deframing

The terms of the official integral of a tangle, `Kontsevich.stringLinkIntegral.unframedTerm`, are
sums of chord diagrams on the strands to which the deframing has been applied.  The proofs on the
Århus integral also have the sums of the diagrams themselves, `Aarhus.rawTerm`.  The two agree up to
multiples of isolated chords, and the official term is the deframing of the other one.

## Main results

* `Published2.Links.RawTerm.ker_deframe`: the deframing kills the multiples of isolated chords and
  nothing else.
* `Published2.Links.RawTerm.rawTerm_sub_unframedTerm_mem`: the terms agree up to isolated chords.
-/

noncomputable section

namespace Published2.Links.RawTerm

open Jacobi TangleDiagram TangleSpace SmallDiagram

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] [Fintype S]

/-- The combinations of diagrams on strands that have an isolated chord on a strand of `A`. -/
def isolatedChords (A : Set S) : Submodule k (TangleSpace k fun _ : S => SiteKind.interval) :=
  Submodule.span k {x | ∃ s ∈ A, ∃ y, x = of k _ (strandChord s s) * y}

/-- The deframing changes a diagram by multiples of isolated chords. -/
theorem sub_deframe_mem (A : Set S) (x : TangleSpace k fun _ : S => SiteKind.interval) :
    x - deframe k A x ∈ isolatedChords k A := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    have hconst : D.IsNodeColoring (fun _ : D.V ⊕ D.L => (1 : Fin 2)) := fun _ => rfl
    refine (Submodule.Quotient.eq _).1 (Eq.symm ?_)
    change (isolatedChords k A).mkQ (deframe k A (of k _ D)) = (isolatedChords k A).mkQ (of k _ D)
    rw [deframe_of, map_sum]
    refine (Finset.sum_congr rfl fun c _ => (apply_dite _ _ _ _).trans
      (by simp only [map_zero])).trans ((sum_splittings_eq D (fun c h => (isolatedChords k A).mkQ
        (selfChordCharacter k A (of k _ (D.part c h 0)) * of k _ (D.part c h 1))) ?_).trans ?_)
    · rintro c h ⟨a, ha⟩
      by_cases hP : (D.part c h 0).IsSelfChords A
      · obtain ⟨s, l, hl⟩ := exists_mem_legs_part_of_isSelfChords D h ha hP
        have hs : s ∈ A := (hP.2 s l hl).1
        have hpos : 0 < (D.part c h 0).numLegs s / 2 := by
          obtain ⟨b, hb⟩ := hP.even_numLegs s
          have : 0 < (D.part c h 0).numLegs s := List.length_pos_of_mem hl
          omega
        have e : (fun t => (D.part c h 0).numLegs t / 2) = fun t =>
            (fun t => (D.part c h 0).numLegs t / 2 - if t = s then 1 else 0) t +
              if t = s then 1 else 0 := by
          funext t
          by_cases hts : t = s
          · subst hts
            simp only [if_pos]
            omega
          · simp [hts]
        rw [selfChordCharacter_of_of_isSelfChords k hP, e, chordPower_add_single, neg_mul,
          mul_assoc, map_neg, neg_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨s, hs, _, rfl⟩)
      · rw [selfChordCharacter_of_of_not k hP, zero_mul, map_zero]
    · rw [of_part_of_forall_ne D _ hconst 0 (fun _ => by decide),
        of_part_of_forall_eq D _ hconst 1 (fun _ => rfl)]
      change (isolatedChords k A).mkQ (selfChordCharacter k A 1 * _) = _
      rw [selfChordCharacter_one, one_mul]
  | hadd x y hx hy => rw [map_add, add_sub_add_comm]; exact add_mem hx hy
  | hsmul r x hx => rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ r hx

/-- **The kernel of the deframing.**  The deframing kills the combinations of diagrams with an
isolated chord, and nothing else. -/
theorem ker_deframe (A : Set S) : LinearMap.ker (deframe k A) = isolatedChords k A := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · simpa [LinearMap.mem_ker.1 hx] using sub_deframe_mem k A x
  · rintro _ ⟨s, hs, y, rfl⟩
    exact deframe_strandChord_mul k hs y

/-- **The integral before deframing.**  The terms `Aarhus.rawTerm` are the official ones up to
multiples of isolated chords. -/
theorem rawTerm_sub_unframedTerm_mem {m : ℕ} (T : TangleB m 0) (d : ℕ) :
    Aarhus.rawTerm T d - Kontsevich.stringLinkIntegral.unframedTerm T d ∈
      isolatedChords ℂ (Set.univ : Set (Fin m)) := by
  rw [← Aarhus.deframe_rawTerm]
  exact sub_deframe_mem ℂ _ _

end Published2.Links.RawTerm

end

import Canon.Lemmas.ChordDiagram.ConnectedSumGroupLike
import Canon.Lemmas.SkeinStructure.LoopExpansion.Normalisation

/-!
# The chords that a change of framings adds in degree one

When a series `exp (a i Θ)` of chord diagrams is joined to every circle `i`, the coefficient of the
chord that joins the circle `c` to itself grows by `a c`.

## Main definitions

* `Published2.KontsevichIntegral.thetaExp a`: the series `exp (a Θ)` of chord diagrams on a circle.

## Main results

* `Published2.KontsevichIntegral.onlyOn_foldr_thetaExp_one`: the coefficients in degree one.
-/

namespace Published2.KontsevichIntegral

open ChordDiagram (Space expTheta onlyOn)

variable {R : Type*} [CommRing R] [Algebra ℚ R] {k : ℕ}

/-- The series `exp (a Θ)` of chord diagrams on a circle. -/
noncomputable abbrev thetaExp (a : R) : Space.Completed R 1 :=
  Space.Completed.equivGradedCompletion.symm (expTheta R a)

/-- The terms of `exp (a Θ)`. -/
theorem thetaExp_apply (a : R) (d : ℕ) : (thetaExp a d : Space R 1) =
    algebraMap ℚ R ((d.factorial : ℚ)⁻¹) • (a • Space.of R ChordDiagram.theta) ^ d :=
  SkeinStructure.LoopExpansion.framingSeries_apply a d

/-- The series `exp (a Θ)` begins with the diagram without chords. -/
theorem thetaExp_apply_zero (a : R) : (thetaExp a 0 : Space R 1) = 1 :=
  SkeinStructure.LoopExpansion.framingSeries_apply_zero a

/-- The coefficient of the chord in `exp (a Θ)` is `a`. -/
theorem onlyOn_thetaExp_one (a : R) :
    onlyOn R 0 (fun _ => (1 : R)) (thetaExp a 1 : Space R 1) = a := by
  have hθ : ChordDiagram.IsCode (![[0, 0]] : Fin 1 → List ℕ) := by decide
  rw [thetaExp_apply, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul, pow_one,
    map_smul]
  refine (congrArg (a • ·) ((congrArg _ (Space.ofWords_of_isCode R hθ).symm).trans
    (ChordDiagram.onlyOn_ofWords R 0 (fun _ => (1 : R)) hθ))).trans ?_
  rw [ChordDiagram.onlyWords, if_pos fun d hd => absurd (Subsingleton.elim d 0) hd, smul_eq_mul,
    mul_one]

/-- **The chords of degree one**: joining `exp (a i Θ)` to every circle `i` of a series that begins
with the diagram without chords adds `a c` to the coefficient of the chord that joins the circle `c`
to itself. -/
theorem onlyOn_foldr_thetaExp_one (a : Fin k → R) {x : Space.Completed R k}
    (hx : (x 0 : Space R k) = Space.ofWords R fun _ => []) (c : Fin k) :
    onlyOn R c (fun _ => (1 : R)) ((List.finRange k).foldr
      (fun i => Space.Completed.connectedSum i (thetaExp (a i))) x 1 : Space R k) =
      a c + onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k) := by
  have key (l : List (Fin k)) (hl : l.Nodup) :
      ((l.foldr (fun i => Space.Completed.connectedSum i (thetaExp (a i))) x 0 : Space R k) =
          Space.ofWords R fun _ => []) ∧
      onlyOn R c (fun _ => (1 : R)) (l.foldr (fun i => Space.Completed.connectedSum i
        (thetaExp (a i))) x 1 : Space R k) =
          (if c ∈ l then a c else 0) + onlyOn R c (fun _ => (1 : R)) (x 1 : Space R k) := by
    induction l with
    | nil => exact ⟨hx, by simp⟩
    | cons i l ih =>
      rw [List.nodup_cons] at hl
      obtain ⟨h1, h2⟩ := ih hl.2
      refine ⟨Space.Completed.connectedSum_apply_zero_of_one (thetaExp_apply_zero _) h1 i, ?_⟩
      rw [List.foldr_cons, Space.Completed.onlyOn_connectedSum_one (thetaExp_apply_zero _) h1,
        h2, onlyOn_thetaExp_one]
      by_cases hi : i = c
      · subst hi
        simp [hl.1]
      · simp [hi, Ne.symm hi]
  exact (key _ (List.nodup_finRange k)).2.trans (by rw [if_pos (List.mem_finRange c)])

end Published2.KontsevichIntegral

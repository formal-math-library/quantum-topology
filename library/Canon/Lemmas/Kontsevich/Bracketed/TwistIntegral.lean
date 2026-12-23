import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Relations.Values
import Canon.Lemmas.Kontsevich.Bracketed.StrandIntegral
import Canon.Lemmas.Kontsevich.Combinatorial.OfShapes
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll

/-!
# The integral of a full twist

A full twist of two strands has as its integral the exponential of the chord between them, with the
sign of its crossings.

## Main definitions

* `FurtherNotions.BracketedIntegral.fullTwist`: two falling strands with two crossings of one type.
* `FurtherNotions.BracketedIntegral.chordSeries`: the chord between two strands.

## Main results

* `FurtherNotions.BracketedIntegral.diagramIntegral_fullTwist`.
-/

open FiniteTypeFoundations Kontsevich StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue rMatrix halfChord)
open FiniteTypeFoundations.Relations (thread)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- The full twist of two falling strands: two crossings of one type. -/
def fullTwist (p : Bool) : QTangleDecomposition (Fin 2) where
  levels := List.replicate 2 ⟨.crossing p (.of ()) 0 (hi := by decide), .of false * .of false,
    .of false * .of false, rfl, rfl, by cases p <;> decide⟩
  top := .of false * .of false
  bottom := .of false * .of false
  joins := rfl
  closed := fun _ => false
  walk := ![[(0, 0), (1, 1), (2, 0)], [(0, 1), (1, 0), (2, 1)]]
  walk_nodup := by cases p <;> decide
  covers := by cases p <;> (unfold ExistsUnique; decide)
  walk_ne_nil := by decide
  walk_arc := by cases p <;> decide
  walk_circle := fun _ h => absurd h (by decide)
  walk_start := fun _ h => absurd h (by decide)

/-- The value of a full twist: the chord between the strands is put in twice. -/
theorem compositeValue_fullTwist (Φ : CompletedChordAlgebra K (Fin 3)) (p : Bool) :
    (fullTwist p).compositeValue Φ =
      ((if p then rMatrix K (0 : Fin 2) 1 else (rMatrix K (0 : Fin 2) 1)⁻¹) ^ 2).val := by
  obtain ⟨D, hD⟩ : ∃ D, D = fullTwist p := ⟨_, rfl⟩
  rw [← hD]
  have ht : D.IsThreading (thread [[(0 : Fin 2), 1], [1, 0], [0, 1]]) (fun i => (i, 0))
      fun _ => true := by
    subst hD
    cases p <;> exact ⟨by decide, by decide, by decide, by decide⟩
  rw [ht.compositeValue_eq (fun i j h => (Prod.mk.inj h).1) Φ]
  set U := if p then rMatrix K (0 : Fin 2) 1 else (rMatrix K (0 : Fin 2) 1)⁻¹ with hU
  have e : (List.ofFn fun j => pull K (D.threadPlace (thread [[(0 : Fin 2), 1], [1, 0], [0, 1]]) j)
      (D.levels[j].shape.value Φ)).prod = (U ^ 2).val := by
    subst hD
    refine (show _ = pull K _ _ * (pull K _ _ * 1) from rfl).trans ?_
    rw [mul_one]
    refine (congrArg₂ (· * ·) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 2 by decide) _
      (a := 0) (b := 1) ?_ ?_) (pull_value_crossing Φ (pos := p) (show 0 + 1 < 2 by decide) _
      (a := 1) (b := 0) ?_ ?_)).trans ?_
    rotate_right
    · rw [rMatrix_comm K (i := (1 : Fin 2)) (j := 0) (by decide), ← Units.val_mul, sq]
    all_goals cases p <;> decide
  have h1 := CompletedChordAlgebra.glue_turnAll_rMatrix (R := K) (i := (0 : Fin 2)) (j := 1)
    (by decide)
  have h2 : glue K (fun a => (a, 0)) (fun _ => true) U.val = U.val := by
    cases p
    · have h := CompletedChordAlgebra.glue_turnAll_inverse (rMatrix K (0 : Fin 2) 1).isUnit
      rwa [h1, Ring.inverse_unit] at h
    · exact h1
  rw [e, Units.val_pow_eq_pow_val, CompletedChordAlgebra.glue_turnAll_pow, h2]

/-- The chord between the two strands. -/
def chordSeries (K : Type*) [CommRing K] : GradedCompletion
    (TangleSpace.degreePart K (fun _ : Fin 2 => SiteKind.interval)) :=
  GradedCompletion.ofHomogeneous _ 1 ⟨TangleSpace.of K _ (SmallDiagram.strandChord 0 1),
    Submodule.subset_span ⟨_, rfl, rfl⟩⟩

/-- **The integral of a full twist** is the exponential of the chord between the strands, with the
sign of the crossings. -/
theorem diagramIntegral_fullTwist (Φ : CompletedChordAlgebra K (Fin 3))
    (p : Bool) :
    diagramIntegral Φ (fullTwist p) =
      GradedCompletion.exp ((if p then 1 else -1 : ℤ) • chordSeries K) := by
  obtain ⟨c, hc, hpow, h⟩ :=
    exists_component_diagramIntegral Φ (fullTwist p) (by cases p <;> decide)
  let ε : ℤ := if p then 1 else -1
  let a : ChordAlgebra.degreePart K (Fin 2) 1 := ε • ⟨.of K _ (StrandChord.Diagram.chord 0 1),
    Submodule.subset_span ⟨_, StrandChord.Diagram.degree_chord _ _, rfl⟩⟩
  have hval : (fullTwist p).compositeValue Φ =
      GradedCompletion.exp (GradedCompletion.ofHomogeneous _ 1 a) := by
    have h0 := CompletedChordAlgebra.component_zero_halfChord K (0 : Fin 2) 1
    have h1 : (if p then rMatrix K (0 : Fin 2) 1 else (rMatrix K (0 : Fin 2) 1)⁻¹).val =
        GradedCompletion.exp (ε • halfChord K (0 : Fin 2) 1) := by
      cases p
      · exact congrArg GradedCompletion.exp (neg_one_zsmul _).symm
      · exact congrArg GradedCompletion.exp (one_zsmul _).symm
    rw [compositeValue_fullTwist, Units.val_pow_eq_pow_val, h1,
      ← GradedCompletion.exp_nsmul (by rw [map_zsmul, h0, smul_zero])]
    refine congrArg GradedCompletion.exp (GradedCompletion.ext fun d => ?_)
    rw [map_nsmul, map_zsmul, CompletedChordAlgebra.component_halfChord,
      GradedCompletion.component_ofHomogeneous]
    split_ifs
    · rw [smul_comm, ← Nat.cast_smul_eq_nsmul K, smul_smul, ← map_natCast (algebraMap ℚ K),
        ← map_mul, show ((2 : ℕ) : ℚ) * 2⁻¹ = 1 by norm_num, map_one, one_smul]
      rfl
    · rw [smul_zero, smul_zero]
  refine GradedCompletion.ext fun d => ?_
  rw [h, hval, GradedCompletion.component_exp_ofHomogeneous_one, map_smul, hpow, chordSeries,
    ← map_zsmul, GradedCompletion.component_exp_ofHomogeneous_one]
  refine congrArg (fun x : TangleSpace K (fun _ : Fin 2 => SiteKind.interval) =>
    algebraMap ℚ K (d.factorial : ℚ)⁻¹ • x ^ d) ?_
  exact (map_zsmul c ε _).trans
    (congrArg (ε • ·) ((hc _).trans (of_chordTangle_chord (by decide) _)))

/-- A full twist has another integral than vertical strands. -/
theorem diagramIntegral_fullTwist_ne_one [Nontrivial K]
    (Φ : CompletedChordAlgebra K (Fin 3)) (p : Bool) :
    diagramIntegral Φ (fullTwist p) ≠ 1 := by
  intro h
  have h1 := congrArg (GradedCompletion.component _ 1) h
  rw [diagramIntegral_fullTwist, GradedCompletion.component_one_exp, map_zsmul, chordSeries,
    GradedCompletion.component_ofHomogeneous_self, GradedCompletion.component_one,
    if_neg one_ne_zero] at h1
  refine TangleSpace.of_ne_zero_of_card_eq_zero K (fun _ : Fin 2 => SiteKind.interval)
    (SmallDiagram.strandChord (0 : Fin 2) 1) rfl ?_
  cases p
  · simpa using h1
  · simpa using h1

end FurtherNotions.BracketedIntegral

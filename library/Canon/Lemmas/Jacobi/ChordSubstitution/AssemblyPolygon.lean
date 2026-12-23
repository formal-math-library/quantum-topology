/-
The comparison from the limit in thin rings at the polygons of words.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.AssemblyAssociator
import Canon.Lemmas.Jacobi.Strands.BraidWord.LastPair
import Canon.Lemmas.Jacobi.Strands.BraidWord.Word
import Canon.Lemmas.Jacobi.Strands.Collision.Hexagon
import Canon.Lemmas.Jacobi.Strands.Collision.Pentagon

/-!
# The comparison from the limit at the polygons of words

The holonomy does not change across triangles of distinct feet, so the associator satisfies the
pentagon and the hexagon, and the half turns of words are conjugates of the generators of its pair.
So the comparison follows from the limit in thin rings at the polygons of words.

## Main results

* `Jacobi.exists_comparison_of_polygon_limit`
-/

open scoped Manifold Topology
open Filter

noncomputable section

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion Braid BraidGroup Strands

variable {u : CompletedChordAlgebra ℂ (Fin 1)}

/-- **The comparison from the limit at the polygons of words.** -/
theorem exists_comparison_of_polygon_limit
    {m : ℤ} (hu : component (ChordAlgebra.degreePart ℂ (Fin 1)) 0 u = 1)
    (hu1 : component (ChordAlgebra.degreePart ℂ (Fin 1)) 1 u =
      ((m : ℂ) / 2) • ChordAlgebra.of ℂ (Fin 1) (StrandChord.Diagram.chord 0 0))
    (hlimit : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      IsClosedBraidFrom w f C →
      ∃ (K : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (w' : List (Fin (n - 1) × Bool)),
        BraidGroup.mk n (FreeGroup.mk w') =
          BraidGroup.mk n (FreeGroup.mk w) * dualGarside n ^ ((n : ℤ) * -m) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), C.IsotopicB (K ε)) ∧
        ∀ (d : ℕ) (ℓ : Module.Dual ℂ (ClosedSpace ℂ)),
          Tendsto (fun ε => ℓ (component _ d (knotConfigurationSeries ℂ (K ε)))) (𝓝[>] (0 : ℝ))
            (𝓝 (ℓ (component _ d
              (braidClosure ℂ (toPerm n (BraidGroup.mk n (FreeGroup.mk w))) (f 0)
                (chordImage ℂ (Fin n) (halfTurnWord n w') *
                  pull ℂ (fun _ => some 0) u)))))) :
    ∃ β : GradedCompletion (degreePart ℂ fun _ : Unit => SiteKind.asterisk),
      IsTwoLegged ℂ β ∧ completedSymmetrization ℂ β = bottTaubesAnomaly ℂ ∧
      ∀ Φ, IsPerChordSubstitution ℂ β Φ →
        ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K.IsotopicB K' → K'.IsMorse → anomalyCorrectedSeries ℂ K =
            Φ (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K' 0)) :=
  exists_comparison_of_associator_and_word_limit
    pentagon_associatorSeries hexagon_associatorSeries
    val_associatorUnit right_turnLetter left_turnLetter
    (turnLetter_conj (fun _ a i hi => segment_gathered_mul_halfTurn a i hi)
      fun m b => segment_gathered_mul_halfTurn_last m b)
    hu hu1 hlimit

end Jacobi

end

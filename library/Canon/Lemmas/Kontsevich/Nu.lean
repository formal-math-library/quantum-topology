/-
The map induced on the completions by the map from chord diagrams on a circle to closed Jacobi
diagrams is a homomorphism of rings; the inverse of the framed Kontsevich integral of a knot as a
series of closed Jacobi diagrams, in degrees at most two.
-/
import Canon.Jacobi.ChordSpace
import Canon.Jacobi.Algebra
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.OfChordDiagram
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Kontsevich.FramedTerms

/-!
# Series of chord diagrams as series of closed Jacobi diagrams: products and inverses

The map `λ` from chord diagrams on a circle to closed Jacobi diagrams respects the connected sum,
so the map that it induces on the completions is a homomorphism of rings
(`Jacobi.ofCompletedChordSpace_one`, `Jacobi.ofCompletedChordSpace_mul`) and carries the inverse
of an invertible series to the inverse of its image (`Jacobi.ofCompletedChordSpace_ringInverse`).

The framed Kontsevich integral of a knot begins with the diagram without chords and is
invertible. Its inverse, read as a series of closed Jacobi diagrams, is computed here in degrees
zero and one for every knot, and in degree two for the hump with framing zero.
-/

open scoped Manifold

noncomputable section

namespace Jacobi

open ChordDiagram SmallDiagram

variable (k : Type*) [CommRing k]

/-- The map `λ` sends the chord diagram `Θ` with one chord to the circle with one chord. -/
theorem ofChordSpace_of_theta :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide)))
      = TangleSpace.of k _ strut := by
  rw [ofChordSpace_of_mk]
  exact of_chordTangle_theta k _

variable [Invertible (2 : k)]

/-- The map `λ` from chord diagrams on a circle to closed Jacobi diagrams sends the diagram
without chords to the empty diagram: the unit to the unit. -/
theorem ofChordSpace_one : ofChordSpace k (1 : ChordDiagram.Space k 1) = 1 := by
  rw [ChordDiagram.Space.one_eq_of, ofChordSpace_of_mk, ClosedSpace.one_def]
  exact of_chordTangle_nil k _

/-- The map induced by `λ` on the completions acts term by term. -/
theorem component_ofCompletedChordSpace (x : ChordDiagram.Space.Completed k 1) (d : ℕ) :
    GradedCompletion.component _ d (ofCompletedChordSpace k x)
      = ofChordSpace k (x d : ChordDiagram.Space k 1) :=
  PowerSeries.coeff_mk d fun d => ofChordSpace k (x d : ChordDiagram.Space k 1)

/-- The map induced by `λ` on the completions sends the unit to the unit. -/
theorem ofCompletedChordSpace_one : ofCompletedChordSpace k 1 = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, ChordDiagram.Space.Completed.one_apply,
    GradedCompletion.component_one]
  split_ifs
  · exact ofChordSpace_one k
  · exact map_zero _

/-- The map induced by `λ` on the completions is multiplicative. -/
theorem ofCompletedChordSpace_mul (x y : ChordDiagram.Space.Completed k 1) :
    ofCompletedChordSpace k (x * y) = ofCompletedChordSpace k x * ofCompletedChordSpace k y := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, ChordDiagram.Space.Completed.mul_apply, map_sum,
    GradedCompletion.component_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ofChordSpace_mul, component_ofCompletedChordSpace, component_ofCompletedChordSpace]

/-- The map induced by `λ` on the completions respects powers. -/
theorem ofCompletedChordSpace_pow (x : ChordDiagram.Space.Completed k 1) (n : ℕ) :
    ofCompletedChordSpace k (x ^ n) = ofCompletedChordSpace k x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ofCompletedChordSpace_one]
  | succ n ih => rw [pow_succ, pow_succ, ofCompletedChordSpace_mul, ih]

/-- The map induced by `λ` on the completions sends invertible series to invertible series. -/
theorem isUnit_ofCompletedChordSpace {x : ChordDiagram.Space.Completed k 1} (hx : IsUnit x) :
    IsUnit (ofCompletedChordSpace k x) := by
  refine IsUnit.of_mul_eq_one (ofCompletedChordSpace k (Ring.inverse x)) ?_
  rw [← ofCompletedChordSpace_mul, Ring.mul_inverse_cancel x hx, ofCompletedChordSpace_one]

/-- The map induced by `λ` on the completions carries the inverse of an invertible series of
chord diagrams to the inverse of its image. -/
theorem ofCompletedChordSpace_ringInverse {x : ChordDiagram.Space.Completed k 1}
    (hx : IsUnit x) :
    ofCompletedChordSpace k (Ring.inverse x) = Ring.inverse (ofCompletedChordSpace k x) := by
  have h : ofCompletedChordSpace k x * ofCompletedChordSpace k (Ring.inverse x) = 1 := by
    rw [← ofCompletedChordSpace_mul, Ring.mul_inverse_cancel x hx, ofCompletedChordSpace_one]
  have hu : IsUnit (ofCompletedChordSpace k x) := isUnit_ofCompletedChordSpace k hx
  calc ofCompletedChordSpace k (Ring.inverse x)
      = Ring.inverse (ofCompletedChordSpace k x)
          * (ofCompletedChordSpace k x * ofCompletedChordSpace k (Ring.inverse x)) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (ofCompletedChordSpace k x) := by rw [h, mul_one]

end Jacobi

namespace Kontsevich

open ChordDiagram Jacobi SmallDiagram

/-- The framed Kontsevich integral of a knot is invertible in the completed algebra of chord
diagrams on a circle. -/
theorem isUnit_framedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) : IsUnit (framedIntegral K w) :=
  Space.Completed.isUnit_of_apply_zero _ (framedIntegral_apply_zero K w)

/-- The inverse of the framed Kontsevich integral of a knot, read as a series of closed Jacobi
diagrams, begins with the empty diagram. -/
theorem component_zero_ringInverse_ofCompletedChordSpace_framedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    GradedCompletion.component _ 0
        (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w))) = 1 := by
  rw [← ofCompletedChordSpace_ringInverse ℂ (isUnit_framedIntegral K w),
    component_ofCompletedChordSpace,
    Space.Completed.ringInverse_apply_zero (framedIntegral_apply_zero K w), ofChordSpace_one]

/-- The term of degree one of the inverse of the framed Kontsevich integral of a knot with
framing number `w`, read as a series of closed Jacobi diagrams, is `-w / 2` times the circle with
one chord. -/
theorem component_one_ringInverse_ofCompletedChordSpace_framedIntegral
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : Fin 1 → ℤ) :
    GradedCompletion.component _ 1
        (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral K w)))
      = -(((w 0 : ℂ) / 2) • TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) strut) := by
  rw [← ofCompletedChordSpace_ringInverse ℂ (isUnit_framedIntegral K w),
    component_ofCompletedChordSpace,
    Space.Completed.ringInverse_apply_one (framedIntegral_apply_zero K w),
    framedIntegral_apply_one, map_neg, map_smul, ofChordSpace_of_theta]

/-- The term of degree two of the inverse of the framed Kontsevich integral of the hump with
framing zero, read as a series of closed Jacobi diagrams, is `1/24` times the difference of the
closed diagram with two chords side by side and the one with two crossing chords. -/
theorem component_two_ringInverse_ofCompletedChordSpace_framedIntegral_hump :
    GradedCompletion.component _ 2
        (Ring.inverse (ofCompletedChordSpace ℂ (framedIntegral hump 0)))
      = (1 / 24 : ℂ) •
        (TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.parallelChords
          - TangleSpace.of ℂ (fun _ : Unit => SiteKind.circle) SmallDiagram.crossedChords) := by
  have h1 : (framedIntegral hump 0 1 : Space ℂ 1) = 0 := by
    rw [framedIntegral_apply_one]
    simp
  rw [← ofCompletedChordSpace_ringInverse ℂ (isUnit_framedIntegral hump 0),
    component_ofCompletedChordSpace,
    Space.Completed.ringInverse_apply_two (framedIntegral_apply_zero hump 0) h1, map_neg,
    ofChordSpace_framedIntegral_hump_apply_two, ← smul_neg, neg_sub]

end Kontsevich

end

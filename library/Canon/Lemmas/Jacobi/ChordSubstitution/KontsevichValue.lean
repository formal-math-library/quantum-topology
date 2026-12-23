/-
The Kontsevich side of the comparison with the series of configuration space integrals.
-/
import Canon.Jacobi.ChordSpace
import Canon.Kontsevich.Combinatorial.Integral
import Canon.Lemmas.Kontsevich.ClosedBraid.AnyAssociator
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.RingTheory.GradedCompletionDeriv
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The Kontsevich integral of a Morse knot in the algebra `A(S¹)`

The final framed integral of framing zero of a Morse knot, for every associator with coproduct
equal to its square and without term of degree one: as the normalised value of a diagram of
bracketed levels, and as the closure of a braid corrected for the writhe, read in closed Jacobi
diagrams.

## Main results

* `Jacobi.ofCompletedChordSpace_expTheta`
* `Jacobi.exists_kontsevich_closedBraid`
-/

open scoped Manifold
open StrandChord ChordDiagram Braid
open GradedCompletion (component ofHomogeneous)

noncomputable section

namespace Jacobi

/-- The chord as an element of degree one of closed diagrams. -/
theorem ofChordSpace_theta_mem (k : Type*) [CommRing k] :
    ofChordSpace k (ChordDiagram.Space.of k (OnCircles.mk ![[0, 0]] (by decide))) ∈
      TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) 1 := by
  refine ofChordSpace_mem_degreePart k 1 _ ?_
  have := ChordDiagram.Space.theta_pow_mem_degree k 1
  rwa [pow_one] at this

/-- The exponential of a multiple of the diagram with one chord goes to the exponential of the
multiple of the closed diagram with one chord. -/
theorem ofCompletedChordSpace_expTheta (z : ℂ) :
    ofCompletedChordSpace ℂ (Kontsevich.framedIntegral.expTheta z) =
      GradedCompletion.exp (z • ofHomogeneous _ 1 ⟨_, ofChordSpace_theta_mem ℂ⟩) := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofCompletedChordSpace, GradedCompletion.component_exp_smul_ofHomogeneous_degree_one]
  show ofChordSpace ℂ ((z ^ d / (d.factorial : ℂ)) •
    ChordDiagram.Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) = _
  rw [map_smul, div_eq_inv_mul]
  congr 1
  induction d with
  | zero => rw [pow_zero, pow_zero, ofChordSpace_one]
  | succ d ih => rw [pow_succ, pow_succ, ofChordSpace_mul, ih]

/-- Every Morse knot is isotopic to a closed braid of a word with one cycle such that, for every
associator with coproduct equal to its square and without term of degree one, the integral of
framing zero times `exp (e Θ / 2)`, `e` the writhe, is in `A(S¹)` the image of the closure of the
word. -/
theorem exists_kontsevich_closedBraid
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (hK : K.IsMorse) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (f : Fin 1 → Fin n)
      (C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (e : ℤ),
      IsClosedBraidFrom w f C ∧ K.IsotopicB C ∧
      e = ReshetikhinTuraev.linkingMatrix w
        (ReshetikhinTuraev.Component.mk w (f 0)) (ReshetikhinTuraev.Component.mk w (f 0)) ∧
      ∀ (Φ : CompletedChordAlgebra ℂ (Fin 3)) (h : IsAssociator ℂ Φ),
        CompletedChordAlgebra.IsComulSquare ℂ Φ →
        component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 → ∀ (x₀ : Fin n) (d : ℕ),
          component (TangleSpace.degreePart ℂ fun _ : Unit => SiteKind.circle) d
              (ofCompletedChordSpace ℂ (Kontsevich.finalFramedIntegral K 0) *
                GradedCompletion.exp (((e : ℂ) / 2) •
                  ofHomogeneous _ 1 ⟨_, ofChordSpace_theta_mem ℂ⟩)) =
            ofChordSpace ℂ (ChordAlgebra.closurePerm ℂ
              (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) x₀
              (component (ChordAlgebra.degreePart ℂ (Fin n)) d
                ((braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
                  CompletedChordAlgebra.pull ℂ (fun _ => some 0)
                    (Ring.inverse (zigzag ℂ Φ))))) := by
  obtain ⟨n, w, f, C, hC, hKC⟩ := Kontsevich.exists_isotopicB_isClosedBraidFrom K
  refine ⟨n, w, f, C, _, hC, hKC, rfl, fun Φ h hc h1 x₀ d => ?_⟩
  rw [← ofCompletedChordSpace_expTheta, ← ofCompletedChordSpace_mul,
    component_ofCompletedChordSpace,
    Kontsevich.finalFramedIntegral_mul_expTheta_apply h hc h1 hC hK hKC x₀ d]

end Jacobi

end

/-
Rationality of the Kontsevich integral: the quotient by the powers of the hump.
-/
import Canon.Lemmas.Kontsevich.RationalReduction

/-!
# Rationality of the Kontsevich integral: the quotient by the powers of the hump

The quotient `Z(L) / ∏ Z(H) ^ (c_i / 2)` of the Kontsevich integral of a link `L` by the powers
of the integral of the hump `H` (`Kontsevich.finalIntegral.ofMorse`) is rational as soon as
`Z(H)` and `Z(L)` are (`Kontsevich.isRational_ofMorse`), and so is the quotient of every link
that has the same quotient as `L` (`Kontsevich.isRational_ofMorse_of_eq`). The Kontsevich
integral of the link without components is the diagram without chords
(`Kontsevich.isRational_integral_link_zero`).
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram

variable {k : ℕ}

/-- The Kontsevich integral of a link without regular levels is rational: its part of degree
zero is the diagram without chords, and in every positive degree the domain of integration is
empty. -/
theorem isRational_integral_of_forall_not_isRegularLevel
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (h : ∀ τ : ℝ, ¬ integral.IsRegularLevel L τ) : (integral L).IsRational := by
  rw [Completed.isRational_iff]
  intro d
  rcases d with _ | m
  · rw [integral_apply_zero]
    have h0 := ReducedSpace.of_mem_ratDegree (R := ℂ)
      (OnCircles.mk (fun _ : Fin k => ([] : List ℕ)) isCode_empty)
    rwa [OnCircles.order_mk_empty] at h0
  · have hempty : {τ : Fin (m + 1) → ℝ |
        StrictAnti τ ∧ ∀ j, integral.IsRegularLevel L (τ j)} = ∅ := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ hreg => h (τ 0) (hreg 0)
    have hcoef : ∀ D : OnCircles k, integral.coefficient L (m + 1) D = 0 := by
      intro D
      unfold integral.coefficient
      rw [hempty, MeasureTheory.Measure.restrict_empty, MeasureTheory.integral_zero_measure,
        mul_zero]
    have hterm : (integral L (m + 1) : ReducedSpace ℂ k) = 0 := by
      change integral.term L (m + 1) = 0
      unfold integral.term
      simp only [hcoef, zero_smul, finsum_zero]
    rw [hterm]
    exact zero_mem _

/-- The Kontsevich integral of the link without components is rational: it is the diagram
without chords. -/
theorem isRational_integral_link_zero
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0) :
    (integral L).IsRational :=
  isRational_integral_of_forall_not_isRegularLevel L fun _ h => h.1.choose.1.elim0

/-- If the integral of the hump is rational, the quotient of a link with rational Kontsevich
integral by the powers of the integral of the hump is rational. -/
theorem isRational_ofMorse (hH : (integral hump).IsRational)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hr : (integral L).IsRational) : (finalIntegral.ofMorse L).IsRational := by
  unfold finalIntegral.ofMorse
  exact Completed.IsRational.foldr_connectedSum
    (a := fun i => Ring.inverse (integral hump) ^ finalIntegral.numMaxima L i)
    (fun i => (hH.ringInverse (integral_knot_apply_zero hump)).pow _) hr _

/-- If the integral of the hump is rational and the quotient of a link `L` by the powers of the
integral of the hump is the quotient of a link `L'` with rational Kontsevich integral, the
quotient of `L` is rational. -/
theorem isRational_ofMorse_of_eq (hH : (integral hump).IsRational)
    {L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (he : finalIntegral.ofMorse L = finalIntegral.ofMorse L') (hr : (integral L').IsRational) :
    (finalIntegral.ofMorse L).IsRational := by
  rw [he]
  exact isRational_ofMorse hH hr

end Kontsevich

end

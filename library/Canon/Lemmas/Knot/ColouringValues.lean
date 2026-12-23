/-
The Jones polynomial at a sixth root of unity and the Kauffman polynomial at `a = 1`,
`z = 2 cos (2π / 5)` count Fox colourings, on every diagram of a knot of the 3-sphere.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.FoxColouring
import Canon.Lemmas.Burau.NumFixed
import Canon.Lemmas.Diagram.FoxColouringMoves
import Canon.Lemmas.Diagram.PresentsPlanar
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.LinkPoly.BracketTwelfthRoot
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanFifthRoot
import Canon.Lemmas.LinkPoly.NormalisedBracket
import Canon.Lemmas.Reidemeister.Assembly

/-!
# Two values of link polynomials count Fox colourings

Let `(P, o)` be a diagram of a knot `K` of the 3-sphere.  By Alexander's theorem `K` is a closure
of a braid, and the closure diagram of a word of the braid is a second diagram of `K`
(`Knot.exists_isDiagramOf_closureDiagram`).  The Jones polynomial, the Kauffman polynomial and
the number of Fox colourings take the same values on the two diagrams, and on closure diagrams
the values are known.  Hence:

* `Knot.three_mul_normSq_jonesAt`: at `t ^ (1 / 2) = e ^ (iπ / 6)` the Jones polynomial `V` of
  `(P, o)` satisfies `3 |V|² =` the number of Fox colourings of `P` modulo `3`.
* `Knot.five_mul_normSq_kauffmanF`: at `a = 1`, `z = 2 cos (2π / 5)` the Kauffman polynomial `F`
  of `(P, o)` satisfies `5 |F|² =` the number of Fox colourings of `P` modulo `5`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Diagram LinkPoly Metric Braid

/-- A diagram of a knot of the 3-sphere shares a link of `ℝ³` with the closure diagram of a braid
word on `n + 1` strands: Alexander's theorem, and the closure diagram of a word is a diagram of
its closed braid. -/
theorem exists_isDiagramOf_closureDiagram
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) :
    ∃ (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ)
      (w : List (Fin (n + 1 - 1) × Bool)),
      P.IsDiagramOf o L ∧ (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  obtain ⟨L, -, hPL⟩ := hP
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, hβ⟩ := IsBraided.exists_isClosure (K := L₁) hbr
  have hβL : IsClosure β L := hβ.of_isotopic h01.symm
  have hn : 0 < n := by
    obtain ⟨w₀, L₀, -, ⟨f, -⟩, -⟩ := hβL
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f 0).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨w, -, hQ⟩ := hβL.exists_isDiagramOf
  exact ⟨L, n, w, hPL, hQ⟩

/-- The Jones polynomial at `t = e ^ (iπ / 3)` (`t ^ (1 / 2) = e ^ (iπ / 6)`) of a diagram
of a knot of the 3-sphere: `3 |V|²` is the number of Fox colourings modulo `3`. -/
theorem three_mul_normSq_jonesAt {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) (x : ℂˣ)
    (hx : (x : ℂ) = Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) :
    3 * Complex.normSq (jonesAt x P o) = (P.numFoxColourings 3 : ℝ) := by
  obtain ⟨L, n, w, hPL, hQ⟩ := exists_isDiagramOf_closureDiagram hP
  set A : ℂˣ := Units.mk0 (Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I))
    (Complex.exp_ne_zero _) with hA
  have hAval : (A : ℂ) = Complex.exp (-(Real.pi / 12 : ℝ) * Complex.I) := rfl
  have hxA : x = A⁻¹ ^ 2 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hAval, hx, ← Complex.exp_neg,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hnA : Complex.normSq (A : ℂ) = 1 := by
    rw [hAval, Complex.normSq_eq_norm_sq, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
      one_pow]
  have hunit : ∀ k : ℤ, Complex.normSq (((-A ^ 3) ^ k : ℂˣ) : ℂ) = 1 := by
    intro k
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Units.val_neg, Units.val_pow_eq_pow_val,
      Complex.normSq_neg, map_pow, hnA, one_pow, one_zpow]
  rw [jonesAt_eq_of_isDiagramOf x hPL hQ, hxA, jonesAt_eq_zpow_mul_normBracket, map_mul, hunit,
    one_mul, three_mul_normSq_normBracket_closureDiagram A hAval w,
    ← numFoxColourings_closureDiagram, (hPL.reidemeisterEquivalent hQ).numFoxColourings_eq 3]

/-- The Kauffman polynomial at `a = 1`, `z = 2 cos (2π / 5)` of a diagram of a knot of the
3-sphere: `5 |F|²` is the number of Fox colourings modulo `5`. -/
theorem five_mul_normSq_kauffmanF {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K)
    {F : (Σ D : PD, D.Orientation) → ℂ}
    (hF : IsKauffmanF (1 : ℂˣ) ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) F) :
    5 * Complex.normSq (F ⟨P, o⟩) = (P.numFoxColourings 5 : ℝ) := by
  obtain ⟨L, n, w, hPL, hQ⟩ := exists_isDiagramOf_closureDiagram hP
  have h1 : F ⟨P, o⟩ = F ⟨closureDiagram w, closureOrientation w⟩ :=
    hF.eq_of_planarChain (hPL.planarChain hQ)
  obtain ⟨Λ, hΛ, hFΛ⟩ := isKauffmanF_iff.1 hF
  have h2 : F ⟨closureDiagram w, closureOrientation w⟩ = Λ (closureDiagram w) := by
    rw [hFΛ _ _, one_zpow, Units.val_one, one_mul]
  rw [h1, h2, five_mul_normSq_kauffmanLambda_closureDiagram hΛ w,
    ← numFoxColourings_closureDiagram, (hPL.reidemeisterEquivalent hQ).numFoxColourings_eq 5]

end Knot

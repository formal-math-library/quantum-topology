import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Homfly.Invariant
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Homfly.ClosureTrace
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.LinkPoly.HomflyExistence

/-!
# The HOMFLY-PT invariant on closures of braids

Over a field with `z ≠ 0` and `v ^ 2 ≠ 1` there is exactly one HOMFLY-PT invariant of oriented
links with parameters `v⁻¹` and `z`, and on a closure of a braid it is the normalised Ocneanu trace
of the braid.

## Main results

* `Homfly.exists_isHomflyPolynomial`: existence.
* `Homfly.IsHomflyPolynomial.apply_closure`: the value on a closure of a braid.
* `Braid.exists_link_succ_isClosure`: a braid on at least one strand closes to a link with at
  least one component.
-/

open scoped Manifold

attribute [local instance 100000] chartedSpaceSelf

namespace Braid

/-- A braid on at least one strand has a closure with at least one component. -/
theorem exists_link_succ_isClosure {n : ℕ} (hn : 1 ≤ n) (β : BraidGroup n) :
    ∃ (k : ℕ) (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ),
      IsClosure β L := by
  obtain ⟨m, L, h⟩ := ClosedBraid.exists_link_isClosure β
  obtain ⟨w, L', -, ⟨f, hf, -⟩, -⟩ := id h
  cases m with
  | zero => exact ((hf ⟨0, hn⟩).exists.choose).elim0
  | succ k => exact ⟨k, L, h⟩

end Braid

namespace Homfly

variable {K : Type*} [Field K] {v : Kˣ} {z : K}

/-- Over a field the HOMFLY-PT invariant exists for every `z ≠ 0`. -/
theorem exists_isHomflyPolynomial (hz : z ≠ 0) :
    ∃ P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K,
      IsHomflyPolynomial v⁻¹ z P := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT v⁻¹ z (((v : K)⁻¹ - (v : K)) / z) (by
    rw [mul_div_cancel₀ _ hz, inv_inv, Units.val_inv_eq_inv_val])
  obtain ⟨P, hP, -⟩ :=
    exists_isHomflyPolynomial_of_isHomflyPT (IsRegular.of_ne_zero hz).left hF
  exact ⟨P, hP⟩

/-- On a closure of a braid with `n` strands and exponent sum `e` the HOMFLY-PT invariant is
`((v⁻¹ - v) / z) ^ (n - 1) v ^ e` times the Ocneanu trace of the braid with parameter
`z / (1 - v ^ 2)`. -/
theorem IsHomflyPolynomial.apply_closure [Invertible (1 : K)] (hz : z ≠ 0) {τ : K}
    (hτ : τ * (1 - (v : K) ^ 2) = z)
    {P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → K}
    (hP : IsHomflyPolynomial v⁻¹ z P)
    {tr : ∀ n : ℕ, HeckeAlgebraB K z 1 n →ₗ[K] K} (htr : HeckeAlgebraB.IsOcneanuTrace z 1 τ tr)
    {n : ℕ} (hn : 1 ≤ n) {β : Braid.BraidGroup n} {k : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k.succ}
    (hL : Braid.IsClosure β L) :
    P k L.toSphere = (((v : K)⁻¹ - (v : K)) / z) ^ (n - 1) *
      (v : K) ^ Multiplicative.toAdd (Braid.BraidGroup.exponentSum n β) *
        tr n (HeckeAlgebraB.braidHom z 1 n β) := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT v⁻¹ z (((v : K)⁻¹ - (v : K)) / z) (by
    rw [mul_div_cancel₀ _ hz, inv_inv, Units.val_inv_eq_inv_val])
  obtain ⟨P₀, hP₀, hPF⟩ :=
    exists_isHomflyPolynomial_of_isHomflyPT (IsRegular.of_ne_zero hz).left hF
  obtain rfl : P = P₀ := IsHomflyPolynomial.ext hP hP₀
  obtain ⟨w, rfl, hw⟩ := hL.exists_isDiagramOfSphere
  rw [hPF k L.toSphere ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ hw]
  exact hF.apply_closureDiagram_pow hz hτ htr hn w

end Homfly

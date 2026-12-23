/-
The invariants of links with the skein relation of the genus, and the Alexander polynomial.
-/
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.SmoothingCount
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot

/-!
# Skein relations with a genus and the Alexander polynomial

An oriented link `L` of the 3-sphere with `n + 1` components and a surface `F` of genus `k + 1`
with `n + 1` boundary circles give a closed 3-manifold, the exterior of `L` with `F × S¹` attached
along its boundary.  Surgery along a circle round a crossing of two strands changes the crossing,
or smooths it and attaches a band to `F`: the band keeps the genus if the smoothing has one
component more, and raises it by one if the smoothing has one component less.

A function `E k n L` of such pairs with values in the Laurent polynomials in `t`, with
`E(L₊) - E(L₋) = E(L₀)` for these surgeries, is therefore determined by its values on the unknot.
If these are `-(t - 2 + t⁻¹) ^ k`, then `E k n L = - z ^ (2 k + n) ∇(L)(z)` for the Conway
polynomial `∇` at `z = t ^ (1 / 2) - t ^ (-1 / 2)`, and `E 0 0 K` is minus the Alexander polynomial
of the knot `K`.

## Main results

* `FurtherProofs.InstantonKnot.doubleExponents_of_skein`: the value on every link.
* `FurtherProofs.InstantonKnot.eq_neg_alexander_of_skein`: the value on a knot.
-/

open scoped Manifold LaurentPolynomial
open LaurentPolynomial

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A Laurent polynomial in `t` written in the variable `t ^ (1 / 2)`. -/
def doubleExponents : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

theorem doubleExponents_T (m : ℤ) : doubleExponents (T m) = T (2 * m) :=
  AddMonoidAlgebra.mapDomain_single

theorem doubleExponents_apply (p : ℤ[T;T⁻¹]) :
    doubleExponents p = AddMonoidAlgebra.mapDomain (fun j : ℤ => 2 * j) p := rfl

theorem doubleExponents_injective : Function.Injective doubleExponents :=
  AddMonoidAlgebra.mapDomain_injective fun _ _ h => mul_left_cancel₀ two_ne_zero h

theorem doubleExponents_sq : doubleExponents (T 1 - 2 + T (-1)) = (T 1 - T (-1)) ^ 2 := by
  have h1 : (T 1 : ℤ[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  have h2 : (T (2 * 1) : ℤ[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow]; rfl
  have h3 : (T (2 * -1) : ℤ[T;T⁻¹]) = T (-1) ^ 2 := by rw [T_pow]; rfl
  rw [map_add, map_sub, doubleExponents_T, doubleExponents_T, map_ofNat, h2, h3]
  linear_combination 2 * h1

variable
  {E : ℕ → (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) →
    ℤ[T;T⁻¹]}

/-- **The skein relation with a genus.**  If `E k n L` is an isotopy invariant of oriented links of
the 3-sphere with `n + 1` components with `E k n L₊ - E k n L₋ = E k (n + 1) L₀` for the skein
triples in which `L₀` has one component more, and with `E (k + 1) n L₀` on the right for those in
which it has one component less, and if its values on the unknot are `-(t - 2 + t⁻¹) ^ k`, then
it is `- z ^ (2 k + n)` times the Conway polynomial at `z = t ^ (1 / 2) - t ^ (-1 / 2)`. -/
theorem doubleExponents_of_skein (hE : ∀ k n L L', L.IsotopicB L' → E k n L = E k n L')
    (h1 : ∀ k, E k 0 Knot.unknot.toSphere = -(T 1 - 2 + T (-1)) ^ k)
    (hsplit : ∀ k n Kp Km K0, Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
      E k n Kp - E k n Km = E k (n + 1) K0)
    (hjoin : ∀ k n Kp Km K0, Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
      E k (n + 1) Kp - E k (n + 1) Km = E (k + 1) n K0)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      ℤ[T;T⁻¹]}
    (hP : Homfly.IsHomflyPolynomial 1 (T 1 - T (-1)) P) (k n : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    doubleExponents (E k n L) = -(T 1 - T (-1)) ^ (2 * k + n) * P n L := by
  have hskein : ∀ (n m : ℕ)
      (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        P n Kp - P n Km = (T 1 - T (-1)) * P m K0 := by
    intro n m Kp Km K0 h
    simpa using hP.2.2.1 n m Kp Km K0 h
  refine Knot.skein_induction_ball_toSphere
    (Q := fun n L => ∀ k, doubleExponents (E k n L) = -(T 1 - T (-1)) ^ (2 * k + n) * P n L)
    ?_ ?_ ?_ n L k
  · intro n K K' hK
    have e : P n K = P n K' := hP.1 n K K' hK.equivalent
    simp only [hE _ n K K' hK, e]
  · intro n k
    cases n with
    | zero =>
      rw [show Knot.unlink (0 + 1) = Knot.unknot from Knot.unlink_one_eq_unknot, h1, hP.2.1,
        map_neg, map_pow, doubleExponents_sq, ← pow_mul, add_zero, mul_one]
    | succ n =>
      obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := Knot.exists_isSkeinTriple_unlink_ball n
      have e := hsplit k n Kp.toSphere Km.toSphere K0.toSphere hT.toSphere
      rw [hE k n _ _ (Knot.Link.isotopic_toSphere_iff.2 hp),
        hE k n _ _ (Knot.Link.isotopic_toSphere_iff.2 hm),
        hE k (n + 1) _ _ (Knot.Link.isotopic_toSphere_iff.2 h0), sub_self] at e
      have e' := hP.unlink_succ n
      rw [inv_one, sub_self, zero_mul] at e'
      have e'' : P (n + 1) (Knot.unlink (n + 1 + 1)).toSphere = 0 :=
        hP.2.2.2 (e'.trans (mul_zero _).symm)
      show doubleExponents (E k (n + 1) (Knot.unlink (n + 1 + 1)).toSphere) = _
      rw [← e, e'', map_zero, mul_zero]
  · intro n m Kp Km K0 hT h0
    have e := hskein n m Kp Km K0 hT
    rcases hT.numComponents_smoothing with h | h
    · obtain rfl : m = n + 1 := by omega
      refine forall_congr' fun k => ?_
      have e' := congrArg doubleExponents (hsplit k n Kp Km K0 hT)
      rw [map_sub, h0 k] at e'
      constructor <;> intro h
      · linear_combination h - e' - (T 1 - T (-1)) ^ (2 * k + n) * e
      · linear_combination h + e' + (T 1 - T (-1)) ^ (2 * k + n) * e
    · obtain rfl : n = m + 1 := by omega
      refine forall_congr' fun k => ?_
      have e' := congrArg doubleExponents (hjoin k m Kp Km K0 hT)
      rw [map_sub, h0 (k + 1)] at e'
      constructor <;> intro h
      · linear_combination h - e' - (T 1 - T (-1)) ^ (2 * k + (m + 1)) * e
      · linear_combination h + e' + (T 1 - T (-1)) ^ (2 * k + (m + 1)) * e

/-- **The value on a knot.**  An invariant with the skein relation of the genus and the values
`-(t - 2 + t⁻¹) ^ k` on the unknot takes on a knot, with a surface of genus one, minus the
normalised Alexander polynomial. -/
theorem eq_neg_alexander_of_skein (hE : ∀ k n L L', L.IsotopicB L' → E k n L = E k n L')
    (h1 : ∀ k, E k 0 Knot.unknot.toSphere = -(T 1 - 2 + T (-1)) ^ k)
    (hsplit : ∀ k n Kp Km K0, Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
      E k n Kp - E k n Km = E k (n + 1) K0)
    (hjoin : ∀ k n Kp Km K0, Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
      E k (n + 1) Kp - E k (n + 1) Km = E (k + 1) n K0)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) : E 0 0 K = -Δ := by
  have hz : IsLeftRegular (T 1 - T (-1) : ℤ[T;T⁻¹]) := by
    refine (IsRegular.of_ne_zero fun h => ?_).left
    have h' := congrArg LaurentPolynomial.degree (sub_eq_zero.1 h)
    rw [degree_T, degree_T] at h'
    exact absurd (WithBot.coe_injective h') (by decide)
  obtain ⟨P, hP, hval⟩ :=
    Homfly.exists_isHomflyPolynomial_of_isHomflyPT hz LinkPoly.isHomflyPT_symmetrizedAlexander
  obtain ⟨L, hL⟩ := Knot.Link.exists_isotopic_toSphere K
  obtain ⟨D, o, hD'⟩ := Diagram.PD.exists_isDiagramOf_link L
  have hD : D.IsDiagramOfSphere o K := ⟨L, hL, hD'⟩
  refine doubleExponents_injective ?_
  rw [doubleExponents_of_skein hE h1 hsplit hjoin hP, hval 0 K ⟨D, o⟩ hD,
    LinkPoly.symmetrizedAlexander_eq_mapDomain_of_isDiagramOfSphere hD hΔ, map_neg,
    doubleExponents_apply]
  ring

end FurtherProofs.InstantonKnot

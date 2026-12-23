/-
The HOMFLY polynomial in indeterminates specialises to the one with any invertible parameters.
-/
import Canon.Lemmas.Homfly.PolynomialExists
import Canon.Lemmas.Homfly.QuantumSpecialization
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Specialisations of the HOMFLY polynomial in two indeterminates

The ring `ℤ[a, a⁻¹, z, z⁻¹]` is initial among the commutative rings with two marked units.  So the
HOMFLY polynomial with values in it determines the HOMFLY polynomials with values in every other
ring: for an invertible `z` they are its images, and for `z` that is merely not a zero divisor
they become its images once `z` is inverted.  For `z = 0` nothing is determined.

## Main results

* `Homfly.laurentHom`: the homomorphism `ℤ[a, a⁻¹, z, z⁻¹] →+* R` given by two units of `R`.
* `Homfly.IsHomflyPolynomial.iff_eq_laurentHom`: for an invertible `z` the HOMFLY polynomials
  are exactly the images of the polynomial in indeterminates.
* `Homfly.IsHomflyPolynomial.algebraMap_apply_eq`: for a regular `z`, the same in the
  localisation at `z`.
* `Homfly.exists_two_skein_solutions_zero`: for `a = 1` and `z = 0` over a nontrivial ring there
  are two different functions with the skein relation, none of them a HOMFLY polynomial.
-/

open scoped Manifold

namespace Homfly

open LaurentPolynomial

/-- The homomorphism from `ℤ[a, a⁻¹, z, z⁻¹]` to a commutative ring that sends the indeterminates
`a` (the inner variable) and `z` (the outer variable) to two given units. -/
noncomputable def laurentHom {R : Type*} [CommRing R] (a z : Rˣ) :
    LaurentPolynomial (LaurentPolynomial ℤ) →+* R :=
  eval₂ (eval₂ (Int.castRingHom R) a) z

variable {R : Type*} [CommRing R]

/-- `Homfly.laurentHom a z` sends a power of the indeterminate `z` to that power of the unit. -/
theorem laurentHom_T (a z : Rˣ) (n : ℤ) : laurentHom a z (T n) = ((z ^ n : Rˣ) : R) := by
  rw [laurentHom, eval₂_T]

/-- `Homfly.laurentHom a z` sends a power of the indeterminate `a` to that power of the unit. -/
theorem laurentHom_C_T (a z : Rˣ) (n : ℤ) :
    laurentHom a z (C (T n)) = ((a ^ n : Rˣ) : R) := by
  rw [laurentHom, eval₂_C, eval₂_T]

/-- The image of the HOMFLY polynomial in indeterminates under `Homfly.laurentHom a z` is a HOMFLY
polynomial with the parameters `a` and `z`. -/
theorem IsHomflyPolynomial.map_laurentHom {A : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (hA : (A : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial A (T 1) P) (a z : Rˣ) :
    IsHomflyPolynomial a (z : R) (fun n K => laurentHom a z (P n K)) := by
  have h := hP.map (laurentHom a z) ((isUnit_T 1).map (laurentHom a z)).isRegular.left
  have ea : Units.map (laurentHom a z : LaurentPolynomial (LaurentPolynomial ℤ) →* R) A = a :=
    Units.ext <| by
      show laurentHom a z (A : LaurentPolynomial (LaurentPolynomial ℤ)) = (a : R)
      rw [hA, laurentHom_C_T, zpow_one]
  rwa [ea, laurentHom_T, zpow_one] at h

/-- For units `a` and `z` of a commutative ring, a function is a HOMFLY polynomial with these
parameters exactly when it is the image of the HOMFLY polynomial with values in
`ℤ[a, a⁻¹, z, z⁻¹]` under the homomorphism that sends the indeterminates to them. -/
theorem IsHomflyPolynomial.iff_eq_laurentHom
    {A : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (hA : (A : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial A (T 1) P) (a z : Rˣ)
    (Q : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R) :
    IsHomflyPolynomial a (z : R) Q ↔ Q = fun n K => laurentHom a z (P n K) :=
  ⟨fun hQ => hQ.ext (hP.map_laurentHom hA a z),
    fun h => h.symm ▸ hP.map_laurentHom hA a z⟩

/-- For `z` not a zero divisor, the image of a HOMFLY polynomial in the localisation at `z` is
the image of the HOMFLY polynomial in indeterminates, and the ring embeds in that localisation. -/
theorem IsHomflyPolynomial.algebraMap_apply_eq
    {A : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ}
    (hA : (A : LaurentPolynomial (LaurentPolynomial ℤ)) = C (T 1))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (hP : IsHomflyPolynomial A (T 1) P) {a : Rˣ} {z : R}
    {Q : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hQ : IsHomflyPolynomial a z Q) :
    Function.Injective (algebraMap R (Localization.Away z)) ∧
      ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        algebraMap R (Localization.Away z) (Q n K) =
          laurentHom (Units.map (algebraMap R (Localization.Away z) : R →* Localization.Away z) a)
            (IsLocalization.Away.algebraMap_isUnit z).unit (P n K) := by
  refine ⟨IsLocalization.injective (Localization.Away z)
    (M := Submonoid.powers z) fun x hx => ?_, fun n K => ?_⟩
  · obtain ⟨k, rfl⟩ := hx
    exact mem_nonZeroDivisors_iff_left.2 fun y hy =>
      (hQ.2.2.2.pow k) (by simpa using hy)
  · have h := hQ.map (algebraMap R (Localization.Away z))
      (IsLocalization.Away.algebraMap_isUnit z).isRegular.left
    rw [← (IsLocalization.Away.algebraMap_isUnit z).unit_spec] at h
    exact congrFun (congrFun ((iff_eq_laurentHom hA hP _ _ _).1 h) n) K

/-- For `a = 1` and `z = 0` over a nontrivial ring two different functions on links are isotopy
invariants, are `1` on the unknot and satisfy the skein relation: the relation then only says
that a crossing change keeps the value.  So the clause on `z` in `Homfly.IsHomflyPolynomial`
cannot be left out. -/
theorem exists_two_skein_solutions_zero [Nontrivial R] :
    ∃ P Q : (n : ℕ) →
        Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R,
      P ≠ Q ∧ ∀ F ∈ ({P, Q} : Set _),
        (∀ (n : ℕ) (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          n.succ), K.Equivalent K' → F n K = F n K') ∧
        F 0 Knot.unknot.toSphere = 1 ∧
        (∀ (n m : ℕ)
          (Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
          (K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ),
          Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
            ((1 : Rˣ) : R) * F n Kp - (((1 : Rˣ)⁻¹ : Rˣ) : R) * F n Km = 0 * F m K0) ∧
        ¬ IsHomflyPolynomial (1 : Rˣ) 0 F := by
  refine ⟨fun n _ => if n = 0 then 1 else 0, fun _ _ => 1,
    fun h => zero_ne_one (congrFun (congrFun h 1) (Knot.unlink 2).toSphere), ?_⟩
  rintro F (rfl | rfl)
  · exact ⟨fun _ _ _ _ => rfl, by simp, fun _ _ _ _ _ _ => by simp,
      fun h => not_isLeftRegular_zero h.2.2.2⟩
  · exact ⟨fun _ _ _ _ => rfl, rfl, fun _ _ _ _ _ _ => by simp,
      fun h => not_isLeftRegular_zero h.2.2.2⟩

end Homfly

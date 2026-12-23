import Canon.Braid.Homogeneous
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.ColoredJones.KnotUniqueness
import Canon.Lemmas.ColoredJones.SphereKnot
import Canon.Lemmas.GukovManolescu.BraidKnot
import Canon.Lemmas.GukovManolescu.LaurentSeries
import Canon.Lemmas.GukovManolescu.TorusExpansion
import Canon.Lemmas.HomogeneousBraid.HalfVariable
import Canon.Lemmas.HomogeneousBraid.Jets
import Canon.Lemmas.HomogeneousBraid.Rozansky

/-!
# The two-variable series of homogeneous braid knots and of torus knots

The series of Park and the printed series of a torus knot are killed by the recurrence polynomials
and have the balanced expansion at `q = 1`.

## Main results

* `FurtherTheorems.KnotSurgeryConjecture.exists_series_of_isHomogeneous`
* `FurtherTheorems.KnotSurgeryConjecture.torusCoeff_series`
-/

open GukovManolescu LaurentPolynomial
open scoped LaurentPolynomial Manifold

namespace FurtherTheorems.KnotSurgeryConjecture

/-- A Laurent polynomial in `q^{1/2}` has finitely many terms. -/
theorem finite_support_halfPowerSeries (p : ℚ[T;T⁻¹]) : (halfPowerSeries p).support.Finite := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact (hp.union hq).subset (HahnSeries.support_add_subset _ _)
  | C_mul_T n r =>
    rw [halfPowerSeries_C_mul_T]
    exact (Set.finite_singleton _).subset HahnSeries.support_single_subset

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **Park's series.**  The knot of a homogeneous braid has an expansion of Melvin, Morton and
Rozansky and a series with integral Laurent polynomials as coefficients that the recurrence
polynomials kill and that has the balanced expansion. -/
theorem exists_series_of_isHomogeneous {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    {K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hw : Braid.IsHomogeneous w)
    (hK₀ : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) K₀)
    (hK : K₀.toSphere.IsotopicB K) :
    (∃ P, MelvinMorton.IsRozanskyExpansion K
      (Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) P) ∧
    ∃ f : ℤ → HahnSeries ℚ ℚ, (∀ j, IsTwoPowerIntegral 0 0 (f j) ∧ (f j).support.Finite) ∧
      (∀ (t : ℚ[T;T⁻¹]ˣ) (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
        (t : ℚ[T;T⁻¹]) = T 1 →
        ColoredJones.IsJonesFunction K (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
        QHolonomic.IsRecurrencePolynomial t J α →
          ∀ k, operatorAction α (antisymmetrization f) k = 0) ∧
      ∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]), MelvinMorton.IsRozanskyExpansion K Δ P →
        ∀ k, HasExpExpansion (antisymmetrization f k) fun j => boundaryCoeff Δ P j k := by
  obtain ⟨hm, hcyc⟩ := ColoredJones.isCycleOn_of_isClosure w K₀ hK₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hm
  set sgn : Fin m → Bool := fun i => (hw i).1.choose
  have huse : ∀ i : Fin m, ∃ b, (i, b) ∈ w := fun i => (hw i).1
  have hsgn : ∀ x ∈ w, x.2 = sgn x.1 := by
    rintro ⟨i, b⟩ hx
    have hc : (i, sgn i) ∈ w := (hw i).1.choose_spec
    by_contra hne
    cases b <;> cases hsi : sgn i <;> rw [hsi] at hc hne <;>
      first | exact hne rfl | exact (hw i).2 ⟨hx, hc⟩ | exact (hw i).2 ⟨hc, hx⟩
  obtain ⟨ε, hnum⟩ := HomogeneousBraid.exists_hasCommonNumerators w hcyc sgn hsgn huse
  obtain ⟨P, W, f, hP0, hPinv, hW, hWeven, hJW, hfneg, hfeven, hS, hrec⟩ :=
    HomogeneousBraid.exists_boundary_series w hcyc sgn hsgn huse ε hnum
  obtain ⟨-, hΔinv, hΔ0, hroz, huniq⟩ :=
    isRozanskyExpansion_of_isClosure hK₀ hK hP0 hW hWeven hJW
  refine ⟨⟨P, hroz⟩, fun k => halfPowerSeries (HomogeneousBraid.doubleExponents
      (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) (f k))),
    fun j => ⟨isTwoPowerIntegral_halfPowerSeries (f j), finite_support_halfPowerSeries _⟩,
    fun t J α ht hJ hα k => ?_, fun Δ P' hP' k => ?_⟩
  · obtain ⟨N₀, hN₀⟩ := HomogeneousBraid.exists_forall_sum_evalColour_eq_zero t ht w J
      (fun n => congrFun (hJ.eq_wordFunction hK.symm hK₀) n) hα
      (HomogeneousBraid.evalColour_mul_halfColour w hWeven hJW)
    exact operatorAction_antisymmetrization_eq_zero hfneg hfeven α
      (hrec (HomogeneousBraid.operatorSupport α) (HomogeneousBraid.operatorCoeff α) N₀ hN₀) k
  · obtain rfl := (Alexander.isNormalizedAlexanderPolynomial_iff_of_isClosure hK hK₀ Δ).1 hP'.1
    obtain rfl := huniq P' hP'
    exact hasExpExpansion_antisymmetrization hfneg hfeven hΔinv hΔ0 hPinv hS k

/-- The torus knot `T(a, b)` is the knot of a homogeneous braid. -/
theorem exists_isClosure_torusKnot {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    ∃ (w : List (Fin (b - 1) × Bool)) (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Braid.IsHomogeneous w ∧ Braid.BraidGroup.mk b (FreeGroup.mk w) = Braid.torusBraid b a ∧
        Braid.IsClosure (Braid.torusBraid b a) K₀ ∧
          K₀.toSphere.IsotopicB (Knot.torusKnot a b hab) := by
  obtain ⟨K₀, hK₀, hsph⟩ := Braid.exists_isClosure_torusBraid b a hb (by omega) hab
  refine ⟨((List.replicate a (List.finRange (b - 1))).flatten).map fun i => (i, true), K₀,
    fun i => ⟨⟨true, List.mem_map.2 ⟨i, List.mem_flatten.2 ⟨List.finRange (b - 1),
      List.mem_replicate.2 ⟨by omega, rfl⟩, List.mem_finRange _⟩, rfl⟩⟩, by simp⟩, ?_, hK₀,
    hsph ▸ Knot.Link.IsotopicB.refl _⟩
  rw [Braid.mk_map_true_eq_prod, Braid.torusBraid_natCast, List.map_flatten,
    List.map_replicate, List.prod_flatten, List.map_replicate, List.prod_replicate]

/-- **The printed series of a torus knot** is killed by the recurrence polynomials and has the
balanced expansion. -/
theorem torusCoeff_series {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : Int.gcd (a : ℤ) (b : ℤ) = 1) :
    (∀ m, Odd m → 0 < m → IsTwoPowerIntegral 0 0 (torusCoeff b a m)) ∧
      (∀ (t : ℚ[T;T⁻¹]ˣ) (J : ℤ → ℚ[T;T⁻¹]) (α : Polynomial (Polynomial ℚ[T;T⁻¹])),
        (t : ℚ[T;T⁻¹]) = T 1 →
        ColoredJones.IsJonesFunction (Knot.torusKnot a b hab)
          (fun n => eval₂ (C : ℚ →+* ℚ[T;T⁻¹]) (t ^ 2) (J n)) →
        QHolonomic.IsRecurrencePolynomial t J α →
          ∀ k, operatorAction α (antisymmetrization (torusCoeff b a)) k = 0) ∧
      ∀ (Δ : ℤ[T;T⁻¹]) (P : ℕ → ℚ[T;T⁻¹]),
        MelvinMorton.IsRozanskyExpansion (Knot.torusKnot a b hab) Δ P →
          ∀ k, HasExpExpansion (antisymmetrization (torusCoeff b a) k)
            fun j => boundaryCoeff Δ P j k := by
  obtain ⟨w, K₀, hw, hwb, hK₀, hiso⟩ := exists_isClosure_torusKnot ha hb hab
  have key := torusCoeff_isSeries hb ha (Nat.Coprime.symm (by
    simpa [Int.gcd_natCast_natCast] using hab)) (Knot.torusKnot a b hab) K₀ hK₀ hiso
  obtain ⟨⟨P, hP⟩, -⟩ := exists_series_of_isHomogeneous hw (hwb ▸ hK₀) hiso
  have h1 := IsUnit.unit_spec (isUnit_T (R := ℚ) 1)
  exact ⟨(key _ h1 _ hP.1 P hP).1, fun t J α ht hJ hα => (key t ht _ hP.1 P hP).2.2 J α hJ hα,
    fun Δ₁ P₁ h₁ => (key _ h1 Δ₁ h₁.1 P₁ h₁).2.1⟩

/-- The coefficient of the printed series of the trefoil at `x^{1/2}` is `-q / 2`. -/
theorem trefoil_coeff_one :
    antisymmetrization (torusCoeff 3 2) 1 = HahnSeries.single (1 : ℚ) (-1 / 2 : ℚ) := by
  rw [antisymmetrization_eq_ite, if_pos odd_one, if_pos one_pos, torusCoeff,
    show torusSign 3 2 1 = -1 by decide]
  ext e
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  norm_num

end FurtherTheorems.KnotSurgeryConjecture

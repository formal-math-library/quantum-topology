import Canon.Lemmas.Homfly.TuraevAssembly
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The generic parameters of Turaev's theorem

Let `R` be a localisation of `ℤ[x, v, s]` at a monoid of non-zero polynomials that contains `x`,
`v` and `s`.  In the fraction field of `R` the images of `x` and `s` lie in a subfield over which
`v` is transcendental, and `s` is transcendental over `ℤ`, so the polynomial map onto the closures
of braids is injective as soon as `R`-linear functionals give the values with parallel strands
around a closed braid (`Homfly.polynomialMap_injective_of_isLocalization`).
-/

namespace Homfly

open MvPolynomial

/-- The monoid at which the coefficients of Turaev's theorem are localised has no zero. -/
theorem turaevMonoid_le_nonZeroDivisors :
    Submonoid.closure
      (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℤ) ∪
        Set.range fun r : ℕ => (X 2 : MvPolynomial (Fin 3) ℤ) ^ (2 * (r + 1)) - 1) ≤
      nonZeroDivisors (MvPolynomial (Fin 3) ℤ) := by
  rw [Submonoid.closure_le]
  rintro P (⟨i, rfl⟩ | ⟨r, rfl⟩) <;> refine mem_nonZeroDivisors_of_ne_zero ?_
  · exact X_ne_zero i
  · intro h
    have h1 := congrArg (eval fun _ => (2 : ℤ)) h
    simp only [map_sub, map_pow, eval_X, map_one, map_zero] at h1
    have h2 : (1 : ℤ) < 2 ^ (2 * (r + 1)) := one_lt_pow₀ (by norm_num) (by omega)
    omega

section Localization

variable {R : Type*} [CommRing R] [Algebra (MvPolynomial (Fin 3) ℤ) R]
  {M : Submonoid (MvPolynomial (Fin 3) ℤ)} [IsLocalization M R]
  (hM : M ≤ nonZeroDivisors (MvPolynomial (Fin 3) ℤ))
  {C : Type*} [AddCommGroup C] [Module R C] {μ : C →ₗ[R] C →ₗ[R] C} {e : C} {a : ℕ → C}
  {f : MvPolynomial ℕ R →ₗ[R] C}
  {x v s : Rˣ} (hx : (x : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 0))
  (hv : (v : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 1))
  (hs : (s : R) = algebraMap (MvPolynomial (Fin 3) ℤ) R (X 2)) {z : R}
  (τ : ∀ n, SkeinAlgebra R ((x⁻¹ : Rˣ) : R) z n →ₗ[R] C)
  (hτ0 : τ 0 1 = e) (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) = μ (τ p (SkeinAlgebra.ofBraid _ _ β)) (a (m - p)))
  (hmul : ∀ p q, f (p * q) = μ (f p) (f q)) (hf1 : f 1 = e) (hX : ∀ j, f (X j) = a j)
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (g : ℕ → C →ₗ[R] K)
  (hg0 : ∀ j, g j e = circleValue (Units.map (algebraMap R K).toMonoidHom v)
    (Units.map (algebraMap R K).toMonoidHom s) ^ j)
  (hg : ∀ (m j : ℕ) (β : Braid.BraidGroup (m + 1)),
    g j (τ (m + 1) (SkeinAlgebra.ofBraid _ _ β)) =
      skeinTrace (Units.map (algebraMap R K).toMonoidHom x)
        (Units.map (algebraMap R K).toMonoidHom v) (Units.map (algebraMap R K).toMonoidHom s)
        (m + j + 1) (SkeinAlgebra.ofBraid _ _
          (SkeinAlgebra.castBraid (Nat.succ_le_succ (Nat.le_add_right m j)) β * linkingBraid m j)))

include hM hx hv hs hτ0 htr hblock hmul hf1 hX hg0 hg in
/-- **Injectivity over the coefficients of Turaev's theorem.** -/
theorem polynomialMap_injective_of_isLocalization : Function.Injective f := by
  have hinj : Function.Injective ((algebraMap R K).comp (algebraMap (MvPolynomial (Fin 3) ℤ) R)) :=
    (IsFractionRing.injective R K).comp (IsLocalization.injective R hM)
  have hp : AlgebraicIndependent ℤ fun i : Fin 3 =>
      algebraMap R K (algebraMap (MvPolynomial (Fin 3) ℤ) R (X i)) :=
    (algebraicIndependent_X (Fin 3) ℤ).map'
      (f := ((algebraMap R K).comp (algebraMap (MvPolynomial (Fin 3) ℤ) R)).toIntAlgHom) hinj
  obtain ⟨k, hxk, hsk, hvt, hst⟩ := exists_subfield_transcendental hp
  refine polynomialMap_injective (σ := algebraMap R K) (k := k) τ hτ0 htr hblock hmul hf1 hX
    (IsFractionRing.injective R K) ?_ ?_ ?_ ?_
    (fun j => { (g j).toAddMonoidHom with
      map_smul' := fun r c => ((g j).map_smul r c).trans (Algebra.smul_def r _) }) hg0 hg
  · simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hv] using hvt
  · simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hs] using hst
  · simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hx] using hxk
  · simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, hs] using hsk

end Localization

end Homfly

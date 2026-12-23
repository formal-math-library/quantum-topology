/-
The coefficient ring of the formula of Morton and Manchón.
-/
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The coefficients of the formula of Morton and Manchón

Let `R` be `ℤ[v^±1, w^±1]` with every `w ^ (2 m r) - 1`, `r ≥ 1`, made invertible, and `s = w ^ m`.
It embeds into the field of fractions of `ℤ[v, w]`, where `s` is transcendental and `v` is
transcendental over a subfield that contains `w`; in `R` the parameter `s ^ 2` is admissible, and
for every `N ≥ 1` there is a specialisation at `w = u ^ N`, `v = u ^ (-m N ^ 2)`.

## Main results

* `Homfly.TorusPlethysm.exists_embedding`: the embedding and the generic parameters.
* `Homfly.TorusPlethysm.isUnit_pow_sub_one`, `Homfly.TorusPlethysm.admissible_sq`,
  `Homfly.TorusPlethysm.isUnit_sub_inv`.
* `Homfly.TorusPlethysm.exists_specialisation`.
-/

noncomputable section

namespace Homfly.TorusPlethysm

open MvPolynomial HeckeAlgebraB.ContentRep

/-- The monoid of the denominators. -/
abbrev denominators (m : ℕ) : Submonoid (MvPolynomial (Fin 2) ℤ) :=
  Submonoid.closure (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℤ) ∪
    Set.range fun r : ℕ => (X 1 : MvPolynomial (Fin 2) ℤ) ^ (2 * m * (r + 1)) - 1)

variable {m : ℕ}

/-- The denominators are not zero. -/
theorem denominators_le_nonZeroDivisors (hm : 0 < m) :
    denominators m ≤ nonZeroDivisors (MvPolynomial (Fin 2) ℤ) := by
  refine Submonoid.closure_le.2 ?_
  rintro P (⟨i, rfl⟩ | ⟨r, rfl⟩) <;> refine mem_nonZeroDivisors_of_ne_zero ?_
  · exact X_ne_zero i
  · intro h
    have h1 := congrArg (eval fun _ => (2 : ℤ)) h
    simp only [map_sub, map_pow, eval_X, map_one, map_zero] at h1
    have h2 : (1 : ℤ) < 2 ^ (2 * m * (r + 1)) := one_lt_pow₀ (by norm_num) (by positivity)
    omega

variable {R : Type*} [CommRing R] [Algebra (MvPolynomial (Fin 2) ℤ) R]
  [IsLocalization (denominators m) R] {v w : Rˣ}
  (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 0))
  (hw : (w : R) = algebraMap (MvPolynomial (Fin 2) ℤ) R (X 1))

include hw in
/-- The powers `w ^ (2 m r) - 1` are units. -/
theorem isUnit_pow_sub_one (r : ℕ) : IsUnit ((w : R) ^ (2 * m * (r + 1)) - 1) := by
  have h := IsLocalization.map_units R
    (⟨_, Submonoid.subset_closure (Or.inr ⟨r, rfl⟩)⟩ : denominators m)
  simpa only [map_sub, map_pow, map_one, ← hw] using h

include hw in
/-- The square of `s = w ^ m` is admissible. -/
theorem admissible_sq : Admissible (w ^ m * w ^ m) := by
  intro k
  have h : (((w ^ m * w ^ m : Rˣ) : R) - 1) * qnum (w ^ m * w ^ m) (k + 1) =
      (w : R) ^ (2 * m * (k + 1)) - 1 := by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, qnum_natCast, mul_comm,
      geom_sum_mul, Units.val_mul, Units.val_pow_eq_pow_val, ← pow_add, ← pow_mul]
    congr 2
    ring
  exact isUnit_of_mul_isUnit_right (h ▸ isUnit_pow_sub_one hw k)

include hw in
/-- The difference `s - s⁻¹` is a unit. -/
theorem isUnit_sub_inv : IsUnit (((w ^ m : Rˣ) : R) - ((w ^ m)⁻¹ : Rˣ)) := by
  refine isUnit_of_mul_isUnit_left (y := ((w ^ m : Rˣ) : R)) ?_
  rw [sub_mul, Units.inv_mul, Units.val_pow_eq_pow_val, ← pow_add,
    show m + m = 2 * m * (0 + 1) by ring]
  exact isUnit_pow_sub_one hw 0

/-- In a field into which `ℤ[v, w]` embeds `w` is transcendental and `v` is transcendental over
the subfield that `w` generates. -/
theorem transcendental_of_injective {K : Type*} [Field K] (g : MvPolynomial (Fin 2) ℤ →+* K)
    (hg : Function.Injective g) :
    (∀ n, 0 < n → Transcendental ℤ (g (X 1) ^ n)) ∧ Transcendental (Subfield.closure {g (X 1)}) (g (X 0)) := by
  set p := fun i : Fin 2 => g (X i)
  have hp : AlgebraicIndependent ℤ p :=
    (algebraicIndependent_X (Fin 2) ℤ).map' (f := g.toIntAlgHom) hg
  refine ⟨fun n hn => (hp.transcendental 1).pow hn, fun halg => ?_⟩
  set A := Algebra.adjoin ℤ (p '' {1})
  set k := Subfield.closure ({g (X 1)} : Set K)
  have himg : p '' {1} = {g (X 1)} := Set.image_singleton
  have hle : A ≤ subalgebraOfSubring k.toSubring :=
    Algebra.adjoin_le fun y hy => by
      rw [himg] at hy
      exact Subfield.subset_closure hy
  let _ : Algebra A k :=
    (Subring.inclusion (S := A.toSubring) (T := k.toSubring) hle).toAlgebra
  have : IsScalarTower A k K := .of_algebraMap_eq fun y => rfl
  have : Algebra.IsAlgebraic A k := ⟨fun y => by
    have hy : ∀ z : K, ∀ hz : z ∈ Subring.closure (p '' {1}), IsAlgebraic A z := fun z hz =>
      isAlgebraic_algebraMap (⟨z, (Subring.closure_le (t := A.toSubring)).2
        (fun w hw => Algebra.subset_adjoin hw) hz⟩ : A)
    obtain ⟨b, hb, c, hc, hbc⟩ := Subfield.mem_closure_iff.1 y.2
    refine (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom A k K) Subtype.val_injective).1 ?_
    show IsAlgebraic A (y : K)
    rw [← hbc, div_eq_mul_inv]
    rw [← himg] at hb hc
    exact (hy b hb).mul (hy c hc).inv⟩
  exact hp.transcendental_adjoin (s := {1}) (i := 0) (by decide)
    (IsAlgebraic.restrictScalars A halg)

include hv hw in
/-- **The embedding into a field**: there `s` is transcendental and `v` is transcendental over a
subfield that contains `w`. -/
theorem exists_embedding (hm : 0 < m) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (σ : R →+* K), Function.Injective σ ∧
      Transcendental ℤ (σ w ^ m) ∧ ∃ k : Subfield K, σ w ∈ k ∧ Transcendental k (σ v) := by
  let P := MvPolynomial (Fin 2) ℤ
  have hinjP := IsFractionRing.injective P (FractionRing P)
  have hg : ∀ y : denominators m, IsUnit (algebraMap P (FractionRing P) y) := fun y =>
    IsLocalization.map_units (M := nonZeroDivisors P) (FractionRing P)
      ⟨y, denominators_le_nonZeroDivisors hm y.2⟩
  let σ : R →+* FractionRing P := IsLocalization.lift hg
  have hσ : ∀ p, σ (algebraMap P R p) = algebraMap P (FractionRing P) p := IsLocalization.lift_eq hg
  have hinj : Function.Injective σ := (IsLocalization.lift_injective_iff hg).2 fun x y =>
    ⟨fun h => by
      have h' := congrArg σ h
      rwa [hσ, hσ] at h', fun h => by rw [hinjP h]⟩
  have : CharZero P := charZero_of_injective_ringHom (f := (MvPolynomial.C : ℤ →+* P))
    (MvPolynomial.C_injective _ _)
  have : CharZero (FractionRing P) := charZero_of_injective_ringHom hinjP
  obtain ⟨h1, h2⟩ := transcendental_of_injective (algebraMap P (FractionRing P)) hinjP
  refine ⟨FractionRing P, inferInstance, this, σ, hinj, ?_,
    Subfield.closure {algebraMap P (FractionRing P) (MvPolynomial.X 1)}, ?_, ?_⟩
  · rw [hw, hσ]
    exact h1 m hm
  · rw [hw, hσ]
    exact Subfield.subset_closure rfl
  · rwa [hv, hσ]

include hv hw in
/-- **The specialisations** at `w = u ^ N`, `v = u ^ (-m N ^ 2)`. -/
theorem exists_specialisation (hm : 0 < m) {N : ℕ} (hN : 0 < N) (u : (RatFunc ℚ)ˣ)
    (hu : (u : RatFunc ℚ) = RatFunc.X) :
    ∃ φ : R →+* RatFunc ℚ, φ w = ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) ∧
      φ v = ((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
  let g : MvPolynomial (Fin 2) ℤ →+* RatFunc ℚ := eval₂Hom (Int.castRingHom (RatFunc ℚ))
    ![((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ), ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ)]
  have hg0 : g (X 0) = ((u ^ (-((m : ℤ) * N ^ 2)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by simp [g]
  have hg1 : g (X 1) = ((u ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by simp [g]
  have hle : denominators m ≤ (IsUnit.submonoid (RatFunc ℚ)).comap g.toMonoidHom := by
    refine Submonoid.closure_le.2 ?_
    rintro P (⟨i, rfl⟩ | ⟨r, rfl⟩) <;> show IsUnit (g _)
    · fin_cases i
      · exact hg0 ▸ Units.isUnit _
      · exact hg1 ▸ Units.isUnit _
    · rw [map_sub, map_pow, map_one, hg1, isUnit_iff_ne_zero, Units.val_pow_eq_pow_val, hu,
        ← pow_mul, ← RatFunc.algebraMap_X, ← map_pow,
        ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ)), ← map_sub, Ne,
        map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)]
      exact Polynomial.X_pow_sub_C_ne_zero (by positivity) 1
  have hu' : ∀ y : denominators m, IsUnit (g y) := fun y => hle y.2
  refine ⟨IsLocalization.lift hu', ?_, ?_⟩
  · rw [hw, IsLocalization.lift_eq, hg1]
  · rw [hv, IsLocalization.lift_eq, hg0]

end Homfly.TorusPlethysm

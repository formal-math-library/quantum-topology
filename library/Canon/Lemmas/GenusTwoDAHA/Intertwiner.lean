/-
Representations with a vector on which six operators take the values of the knot operators.
-/
import Canon.Lemmas.DAHA.GenusTwo.Model
import Canon.Lemmas.DAHA.GenusTwo.SpecializedValues
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# The universal property of the symmetric polynomials at equal parameters

Let six operators on a space satisfy the commutations and q-Serre relations of six curves of a
surface of genus two, and let them take on a vector `v`, on `v` moved by one `B` operator and on
`v` moved by two of them the values of minus the knot operators at `t = q`. Then the polynomials
in the `B` operators applied to `v` give a map of the symmetric polynomials that intertwines all
six with minus the knot operators.

* `GenusTwoDAHA.exists_intertwiner`
-/

noncomputable section

open MvPolynomial (aeval)
open scoped IsMulCommutative

namespace GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K]

/-- The symmetric polynomials are the polynomials in the three symmetric variables. -/
theorem symmetricPolynomials_eq_range_aeval :
    symmetricPolynomials K = LinearMap.range
      (aeval (R := K) fun k : Fin 3 => (symVar k : RatFun K)).toLinearMap := by
  have hadj : symAlgebra K =
      Algebra.adjoin K (Set.range fun k : Fin 3 => (symVar k : RatFun K)) := by
    unfold symAlgebra; congr 1; ext v; simp [Fin.exists_fin_succ, eq_comm]
  rw [le_antisymm symmetricPolynomials_le symAlgebra_le, hadj,
    Algebra.adjoin_range_eq_range_aeval]
  rfl

variable {V : Type*} [AddCommGroup V] [Module K V]

/-- **The intertwiner.** Operators with the relations of six curves and with the values of minus
the knot operators at a vector receive a map of the symmetric polynomials intertwining them with
minus the knot operators. -/
theorem exists_intertwiner {A : Kˣ} (h : IsGeneric ((A : K) ^ 2) ((A : K) ^ 2))
    (T : Loop → Module.End K V) (v : V) (hBB : ∀ i j, Commute (T (.B i)) (T (.B j)))
    (hAB : ∀ k, Commute (T (.A k)) (T (.B k)))
    (hserre : ∀ k i, i ≠ k → T (.B i) * T (.B i) * T (.A k) -
        ((A : K) ^ 2 + ((A : K) ^ 2)⁻¹) • (T (.B i) * T (.A k) * T (.B i)) +
        T (.A k) * (T (.B i) * T (.B i)) = -(((A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ 2 • T (.A k)))
    (h0 : ∀ k, T (.A k) v = -(((A : K) ^ 2 + ((A : K) ^ 2)⁻¹) • v))
    (h1 : ∀ k i, i ≠ k →
      T (.A k) (T (.B i) v) = -(((A : K) ^ 4 + ((A : K) ^ 4)⁻¹) • T (.B i) v))
    (h2 : ∀ k : Fin 3, T (.A k) (T (.B (k + 1)) (T (.B (k + 2)) v)) =
      -(((A : K) ^ 6 + ((A : K) ^ 6)⁻¹) • T (.B (k + 1)) (T (.B (k + 2)) v)) -
        ((A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ 2 • T (.B k) v) :
    ∃ ψ : symmetricPolynomials K →ₗ[K] V, ψ (eigenElement A A 0 0 0) = v ∧
      ∀ l p, ψ (restrictedOperator h l p) = -(T l (ψ p)) := by
  let gens : Set (Module.End K V) := Set.range fun k => T (.B k)
  have : IsMulCommutative (Algebra.adjoin K gens) := Algebra.isMulCommutative_adjoin K <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hBB i j
  let φ : MvPolynomial (Fin 3) K →ₐ[K] Algebra.adjoin K gens :=
    aeval fun k => -⟨T (.B k), Algebra.subset_adjoin ⟨k, rfl⟩⟩
  let ψ₀ : MvPolynomial (Fin 3) K →ₗ[K] V :=
    (LinearMap.applyₗ v).comp ((Algebra.adjoin K gens).val.comp φ).toLinearMap
  have hX : ∀ k p, ψ₀ (MvPolynomial.X k * p) = -(T (.B k) (ψ₀ p)) := fun k p => by simp [ψ₀, φ]
  have hC : ∀ r p, ψ₀ (MvPolynomial.C r * p) = r • ψ₀ p := fun r p => by
    rw [← MvPolynomial.smul_eq_C_mul, map_smul]
  have hv : ψ₀ 1 = v := by simp [ψ₀, φ]
  have hX1 : ∀ k, ψ₀ (MvPolynomial.X k) = -(T (.B k) v) := fun k => by
    have := hX k 1
    rwa [mul_one, hv] at this
  -- the polynomials in the symmetric variables
  let g := (aeval (R := K) fun k : Fin 3 => (symVar k : RatFun K)).toLinearMap
  let e : MvPolynomial (Fin 3) K ≃ₗ[K] symmetricPolynomials K :=
    (LinearEquiv.ofInjective g aeval_symVar_injective).trans
      (LinearEquiv.ofEq _ _ symmetricPolynomials_eq_range_aeval.symm)
  have he : ∀ p, (e p : RatFun K) = aeval (R := K) (fun k : Fin 3 => (symVar k : RatFun K)) p :=
    fun p => rfl
  have heB : ∀ k p, e (MvPolynomial.X k * p) = restrictedOperator h (.B k) (e p) := fun k p => by
    refine Subtype.ext ?_
    show (e (MvPolynomial.X k * p) : RatFun K) = symVar k * (e p : RatFun K)
    simp [he]
  set Ψ : symmetricPolynomials K →ₗ[K] V := ψ₀.comp e.symm.toLinearMap with hΨ
  have hΨe : ∀ p, Ψ (e p) = ψ₀ p := fun p => by simp [hΨ]
  have hB : ∀ k z, Ψ (restrictedOperator h (.B k) z) = -(T (.B k) (Ψ z)) := fun k z => by
    obtain ⟨p, rfl⟩ := e.surjective z
    rw [← heB, hΨe, hΨe, hX]
  have heone : e 1 = eigenElement A A 0 0 0 := Subtype.ext <| by
    simp [he, eigenElement]
  refine ⟨Ψ, by rw [← heone, hΨe, hv], fun l => ?_⟩
  cases l with
  | B k => exact hB k
  | A k =>
    set c : K := (A : K) ^ 2 + ((A : K) ^ 2)⁻¹
    set d : K := ((A : K) ^ 2 - ((A : K) ^ 2)⁻¹) ^ 2
    -- the relations of the restricted operator
    have hAk : ∀ z, restrictedOperator h (.A k) (restrictedOperator h (.B k) z) =
        restrictedOperator h (.B k) (restrictedOperator h (.A k) z) := fun z =>
      Subtype.ext (knotOperator_A_y_mul A A k (z : RatFun K))
    have hAs : ∀ i ≠ k, ∀ z, restrictedOperator h (.A k)
        (restrictedOperator h (.B i) (restrictedOperator h (.B i) z)) =
          c • restrictedOperator h (.B i) (restrictedOperator h (.A k)
            (restrictedOperator h (.B i) z)) -
          restrictedOperator h (.B i) (restrictedOperator h (.B i)
            (restrictedOperator h (.A k) z)) - d • restrictedOperator h (.A k) z := by
      intro i hi z
      refine Subtype.ext ((knotOperator_A_serre A A k i hi (z : RatFun K)).trans ?_)
      simp only [Submodule.coe_sub, Submodule.coe_smul, Algebra.smul_def, c, d,
        Units.val_pow_eq_pow_val]
      rw [sq (X i + (X i)⁻¹), mul_assoc, mul_assoc]
      rfl
    -- the two maps to compare
    let L : MvPolynomial (Fin 3) K →ₗ[K] V := (T (.A k)).comp ψ₀
    let L' : MvPolynomial (Fin 3) K →ₗ[K] V :=
      -(Ψ.comp ((restrictedOperator h (.A k)).comp e.toLinearMap))
    have hL : ∀ p, L p = T (.A k) (ψ₀ p) := fun p => rfl
    have hL' : ∀ p, L' p = -Ψ (restrictedOperator h (.A k) (e p)) := fun p => rfl
    have hval : ∀ p r : MvPolynomial (Fin 3) K,
        knotOperator A A (.A k) (e p : RatFun K) = (e r : RatFun K) → L' p = -ψ₀ r := by
      intro p r hp
      rw [hL', show restrictedOperator h (.A k) (e p) = e r from Subtype.ext hp, hΨe]
    have key : L = L' := by
      refine eq_of_serre (fun i => -T (.B i)) c d k L L' (fun p => ?_) (fun p => ?_)
        (fun i hi p => ?_) (fun i hi p => ?_) ?_ (fun i hi => ?_) ?_
      · rw [hL, hL, hX, map_neg, LinearMap.neg_apply]
        exact congrArg Neg.neg (DFunLike.congr_fun (hAB k) (ψ₀ p))
      · rw [hL', hL', heB, hAk, hB, LinearMap.neg_apply, map_neg]
      · have := DFunLike.congr_fun (hserre k i hi) (ψ₀ p)
        simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.neg_apply, Module.End.mul_apply] at this
        simp only [hL, hX, map_neg, LinearMap.neg_apply, neg_neg]
        linear_combination (norm := module) this
      · simp only [hL', heB, hAs i hi, map_sub, map_smul, hB, map_neg, LinearMap.neg_apply]
        module
      · rw [hval 1 (MvPolynomial.C c * 1) (by simp [he, knotOperator_A_one, c]), hC, hL, hv, h0]
      · rw [hval (MvPolynomial.X i) (MvPolynomial.C ((A : K) ^ 4 + ((A : K) ^ 4)⁻¹) *
            MvPolynomial.X i) (by simpa [he, symVar] using knotOperator_A_y A k i hi), hC, hL, hX1,
          map_neg, h1 k i hi, neg_neg, smul_neg, neg_neg]
      · rw [hval (MvPolynomial.X (k + 1) * MvPolynomial.X (k + 2))
            (MvPolynomial.C ((A : K) ^ 6 + ((A : K) ^ 6)⁻¹) *
                (MvPolynomial.X (k + 1) * MvPolynomial.X (k + 2)) -
              MvPolynomial.C d * MvPolynomial.X k)
            (by simpa [he, symVar, d] using knotOperator_A_y_y A k),
          map_sub, hC, hC, hL, hX, hX1, hX1, map_neg, map_neg, map_neg, neg_neg, h2 k]
        module
    intro z
    obtain ⟨p, rfl⟩ := e.surjective z
    have := DFunLike.congr_fun key p
    rw [hL, hL'] at this
    rw [hΨe, this, neg_neg]

end GenusTwoDAHA

/-
The vertex contribution of torus localisation as an integral over the space of stable curves.
-/
import Canon.AlgebraicGeometry.GromovWitten.Localization
import Canon.Lemmas.AlgebraicGeometry.Moduli.HodgeIntegral.LowGenus

/-!
# The vertex contribution is an integral over the space of stable curves

The vertex contribution of torus localisation is a sum of Hodge integrals, one for each choice of
exponents of the classes `ψ_j`.  Together they are the one integral over `M̄_{g,n}` of the source.

## Main definitions

* `FurtherNotions.VertexIntegral.integrand`: the class under the integral.

## Main results

* `FurtherNotions.VertexIntegral.vertexContribution_eq_integral_of_stable`: the integral.
-/

open Finset FurtherTheory FurtherTheory.DeligneMumford GromovWitten StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace FurtherNotions.VertexIntegral

open StableNodalCurve (Moduli IsHodgeClasses)

variable {g n : ℕ}

/-- **The class under the integral** of a vertex: `∏ᵢ Λ^∨(wᵢ) / ∏ⱼ (u_j (u_j - ν_j ψ_j))`, where
`Λ^∨(w) = ∑ₐ (-1)ᵃ cₐ w^(g-a)` for the classes `c` of the Hodge bundle, and each inverse is expanded
in powers of `ψ_j`, of which those above `3g + n` vanish. -/
def integrand (c : ℕ → ComplexCohomology (Moduli g n)) (w : Fin 3 → ℂ) (flag : Fin n → ℂ × ℕ) :
    ComplexCohomology (Moduli g n) :=
  (List.ofFn fun j => ∑ k ∈ range (3 * g + n + 1),
      (((flag j).2 : ℂ) ^ k / (flag j).1 ^ (k + 2)) • DeligneMumford.psi j ^ k).prod *
    (List.ofFn fun i => ∑ a ∈ range (g + 1), ((-1) ^ a * w i ^ (g - a)) • c a).prod

/-- A sum of Hodge integrals over the exponents is the integral of a product of sums of powers. -/
theorem sum_prod_mul_hodgeIntegral (P : MvPolynomial ℕ ℂ) (N : ℕ) (a : Fin n → ℕ → ℂ) :
    ∑ k : Fin n → Fin N, (∏ j, a j (k j)) * hodgeIntegral g (univ.val.map fun j => (k j : ℕ)) P =
      data.integral g n ((∏ j, ∑ k : Fin N, a j k • evenPsi data j ^ (k : ℕ)) *
        MvPolynomial.aeval (hodgeFamily g n) P : evenRing (data.space g n)) := by
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul, AddSubmonoidClass.coe_finsetSum, map_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [hodgeIntegral_eq_integral_data P fun j => (k j : ℕ), ← smul_eq_mul, ← map_smul, prod_smul,
    smul_mul_assoc]
  rfl

/-- The dual Hodge polynomial at the Chern classes. -/
theorem aeval_dualHodgePolynomial {A : Type*} [CommRing A] [Algebra ℂ A] (g : ℕ) (w : ℂ)
    (c : ℕ → A) : MvPolynomial.aeval c (dualHodgePolynomial g w) =
      ∑ a ∈ range (g + 1), ((-1) ^ a * w ^ (g - a)) • c a := by
  rw [dualHodgePolynomial, map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.smul_def]

/-- **The vertex contribution of a stable component** is the integral
`∫ ∏ᵢ Λ^∨(wᵢ) wᵢ ^ (m - 1) / ∏ⱼ (u_j (u_j - ν_j ψ_j))` over the space `M̄_{g,m}` of stable curves,
with the Chern classes of the Hodge bundle and the cotangent line classes. -/
theorem vertexContribution_eq_integral_of_stable (h : 2 < 2 * g + n)
    {c : ℕ → ComplexCohomology (Moduli g n)} (hc : IsHodgeClasses c) (w : Fin 3 → ℂ)
    (flag : Fin n → ℂ × ℕ) :
    vertexContribution g w flag =
      (∏ i, w i) ^ ((n : ℤ) - 1) * DeligneMumford.integral g n (integrand c w flag) := by
  rw [vertexContribution, if_neg (by omega), if_neg (by omega)]
  congr 1
  refine (sum_prod_mul_hodgeIntegral _ (3 * g + n + 1)
    fun j k => ((flag j).2 : ℂ) ^ k / (flag j).1 ^ (k + 2)).trans ?_
  refine congrArg (DeligneMumford.data.integral g n) ((Subalgebra.coe_mul _ _ _).trans
    (congrArg₂ _ ?_ ?_))
  · rw [← List.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    congr 2
    funext j
    rw [Function.comp_apply, AddSubmonoidClass.coe_finsetSum,
      ← Fin.sum_univ_eq_sum_range fun k =>
        (((flag j).2 : ℂ) ^ k / (flag j).1 ^ (k + 2)) • DeligneMumford.psi (g := g) j ^ k,
      ← DeligneMumford.psiClass_data]
    rfl
  · rw [map_prod, ← List.prod_ofFn, SubmonoidClass.coe_list_prod, List.map_ofFn]
    congr 2
    funext i
    refine (congrArg Subtype.val (aeval_dualHodgePolynomial g (w i) (hodgeFamily g n))).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_congr rfl fun a _ => by rw [(isHodgeClasses_iff h).1 hc a]; rfl

end FurtherNotions.VertexIntegral

end

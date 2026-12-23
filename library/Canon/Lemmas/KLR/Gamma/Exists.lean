/-
The homomorphism `γ` of Khovanov and Lauda exists.
-/
import Canon.Lemmas.KLR.Gamma.Free
import Canon.Lemmas.KLR.Gamma.IntegralHom
import Canon.Lemmas.KLR.Gamma.Semilinear
import Canon.Lemmas.KLR.Gamma.Serre
import Mathlib.LinearAlgebra.DirectSum.Basis

/-!
# Existence of the homomorphism `γ`

For a graph `G` and a field `k`, the Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the algebras
`R(ν)` of the graph is free over `ℤ[T; T⁻¹]`, hence without torsion, the classes of the divided
powers satisfy `[a]! [P_{i^(a)}] = [P_i]^a`, and the classes of the vertices satisfy the quantum
Serre relations. By the presentation of Lusztig's algebra `f` by these relations there is a ring
homomorphism from the integral form `A_f` to `K₀(R)` that sends `θ_i^(a)` to `[P_{i^(a)}]` and
is linear over `ℤ[q, q⁻¹]`; it sends every product of divided powers to the class of the
sequence, because that class is the product of the classes of its divided powers.

## Main results

* `KLRAlgebra.K0.free_directSum_graph`: `K₀(R)` is free over `ℤ[T; T⁻¹]`.
* `KLRAlgebra.exists_isGamma`: there is a homomorphism with the property `KLRAlgebra.IsGamma`.
-/

universe u v

open scoped DirectSum

namespace KLRAlgebra

open QuantumGroup

variable {I : Type u} [DecidableEq I] (G : SimpleGraph I) (k : Type v) [Field k]

omit [DecidableEq I] in
/-- The Grothendieck ring `K₀(R) = ⨁_ν K₀(R(ν))` of the algebras `R(ν)` of a graph is free over
`ℤ[T; T⁻¹]`. -/
theorem K0.free_directSum_graph :
    Module.Free (LaurentPolynomial ℤ) (⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν) :=
  haveI := fun ν => K0.free_graph G k ν
  Module.Free.directSum (LaurentPolynomial ℤ) _

/-- The Grothendieck ring `K₀(R)` of the algebras `R(ν)` of a graph has no torsion over
`ℤ[T; T⁻¹]`. -/
theorem K0.eq_zero_of_smul_eq_zero_graph {r : LaurentPolynomial ℤ} (hr : r ≠ 0)
    {x : ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν} (h : r • x = 0) : x = 0 :=
  haveI := K0.free_directSum_graph G k
  (smul_eq_zero.mp h).resolve_left hr

/-- **Existence of `γ`.** For a graph `G` and a field `k` there is a ring homomorphism from
Lusztig's integral form `A_f` to `K₀(R)` that is linear over `ℤ[q, q⁻¹]` and sends every
product of divided powers to the class of the sequence. -/
theorem exists_isGamma :
    ∃ γ : LusztigAlgebraB.integralForm (graphCartanDatum G) →+*
      ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν, IsGamma G k γ := by
  obtain ⟨γ, hsemi, hdiv⟩ := exists_ringHom_integralForm_of_qSerre (graphCartanDatum G)
    (K := ⨁ ν, K₀ (graphForm G) (graphDatum (k := k) G) ν)
    (fun r x hr h => K0.eq_zero_of_smul_eq_zero_graph G k hr h)
    (fun i n => K0.divClass (graphForm G) (graphDatum (k := k) G) [(i, n)])
    (fun i n => by
      change (qFactorial ((LaurentPolynomial.isUnit_T 1).unit ^ 1) n : LaurentPolynomial ℤ) • _ = _
      rw [pow_one]
      exact K0.qFactorial_smul_divClass_graph G k i n)
    (fun i j hij => by
      change qSerre (LaurentPolynomial ℤ) ((LaurentPolynomial.isUnit_T 1).unit ^ 1) _ _ _ = 0
      rw [pow_one]
      exact K0.qSerre_divClass_graph G k hij)
  refine ⟨γ, ?_, ?_⟩
  · intro x y hxy
    have hX : (RatFunc.X : RatFunc ℚ) ∈ laurentSubalgebra ℤ ℚ :=
      Algebra.subset_adjoin (Set.mem_insert _ _)
    have hy : y = (⟨RatFunc.X, hX⟩ : laurentSubalgebra ℤ ℚ) • x := Subtype.ext hxy
    rw [hy, hsemi, laurentEquiv_symm_eq_T 1 _ (zpow_one _).symm]
  · intro w
    induction w with
    | nil =>
      intro x hx
      have h1 : x = 1 := Subtype.ext hx
      rw [h1, map_one, K0.divClass_nil]
    | cons p w ih =>
      intro x hx
      rw [List.map_cons, List.prod_cons] at hx
      have ha := prod_dividedPower_mem_integralForm G [p]
      rw [List.map_singleton, List.prod_singleton] at ha
      have hx' : x = ⟨_, ha⟩ * ⟨_, prod_dividedPower_mem_integralForm G w⟩ := Subtype.ext hx
      rw [hx', map_mul, ih ⟨_, prod_dividedPower_mem_integralForm G w⟩ rfl, K0.divClass_cons]
      congr 1
      refine hdiv p.1 p.2 _ ?_
      change _ = dividedPowerB (_ ^ 1) _ _
      rw [pow_one]

end KLRAlgebra

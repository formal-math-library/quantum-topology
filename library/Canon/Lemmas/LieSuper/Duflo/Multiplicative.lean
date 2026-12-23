import Canon.Lemmas.LieSuper.Duflo.TangentialDivergence
import Canon.Lemmas.LieSuper.Duflo.Identity
import Canon.Lemmas.LieSuper.Duflo.EvenCoefficients
import Canon.Lemmas.LieSuper.Duflo.OddTrace
import Canon.Lemmas.NumberTheory.ModifiedBernoulli

/-!
# Multiplicativity of the Duflo-type map of a Kashiwara–Vergne solution

* `dufloMapOf_mul`: for a solution of the Kashiwara–Vergne problem with Duflo function `a` and
  a Lie superalgebra `g` on a finite-dimensional space, the map `χ ∘ ∂_{J_a}` is multiplicative
  on the invariants of `S(g)`.
* `dufloSqrtOf_eq_dufloSqrt`: for a metrized `g` and a power series `a` whose even coefficients
  from degree two on are the modified Bernoulli numbers, `J_a` is the square root `j^{1/2}` of
  the Duflo function, because the supertraces of the odd powers of `ad x` vanish.
-/

namespace LieSuper
namespace Duflo

open UniversalEnveloping

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

variable [FiniteDimensional k L]

/-- For a solution of the Kashiwara–Vergne problem with Duflo function `a`, the map
`χ ∘ ∂_{J_a}` is multiplicative on the invariants of `S(g)`, for every finite-dimensional Lie
superalgebra `g`. -/
theorem dufloMapOf_mul (u : KV.tder k 2)
    (h1 : KV.tanExp (u : Fin 2 → KV.Ass k (Fin 2)) (KV.Ass.gen 0 + KV.Ass.gen 1) =
      KV.ch (KV.Ass.gen 0) (KV.Ass.gen 1))
    (a : PowerSeries k) (h2 : KV.IsDufloFunction u a) {x y : Sym g}
    (hx : x ∈ symmetricInvariants g) (hy : y ∈ symmetricInvariants g) :
    dufloMapOf g a (x * y) = dufloMapOf g a x * dufloMapOf g a y := by
  have hP := incl_mul_incl_mem_symmetricInvariants g hx hy
  have hF : ∀ c ∈ UniversalEnveloping.part (ab g) 1, dufloSqrtOf g a c = 0 :=
    fun c hc => dufloSqrtOf_apply_of_mem_part_one g a hc
  have hL := LinearMap.congr_fun
    (symmetrization_comp_diffOp_comp_addMap g (dufloSqrtOf g a)) (incl g 0 x * incl g 1 y)
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, addMap_incl_mul_incl] at hL
  have hR := mul_comp_proj_apply_incl_mul_incl g (dufloMapOf g a) (dufloMapOf g a) x y
  rw [dufloMapOf] at hR ⊢
  rw [symmetrization_comp_diffOp_comp_proj_mul g (dufloSqrtOf g a) hF] at hR
  rw [hL, ← hR]
  exact duflo_identity g u h1 a h2 hP

/-- For a metrized `g` and a power series `a` whose even coefficients from degree two on
are the modified Bernoulli numbers, `J_a` is the square root of the Duflo function. -/
theorem dufloSqrtOf_eq_dufloSqrt (B : LinearMap.BilinForm k L) (hB : g.IsMetrized B)
    (a : PowerSeries k)
    (ha : ∀ n : ℕ, Even n → 2 ≤ n → PowerSeries.coeff n a = (modifiedBernoulli n : k)) :
    dufloSqrtOf g a = dufloSqrt g := by
  rw [dufloSqrt_eq_cexp, dufloSqrtOf]
  congr 3
  rw [dufloLogOf, dufloLog]
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [if_pos rfl, zero_smul, modifiedBernoulli_zero, Rat.cast_zero, zero_smul]
  · rw [if_neg hn.ne']
    rcases Nat.even_or_odd n with he | ho
    · rw [ha n he (by obtain ⟨m, rfl⟩ := he; omega)]
    · rw [supertrace_comp_adPow_eq_zero g B hB ho, smul_zero, smul_zero]

end Duflo

end LieSuper

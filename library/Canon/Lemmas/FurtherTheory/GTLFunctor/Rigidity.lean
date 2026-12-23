/-
Changes of the formulas of Gautam and Toledano Laredo.
-/
import Canon.Lemmas.FurtherTheory.GTLFunctor.Evaluation
import Canon.Lemmas.QuantumGroup.QuantumAffine.FieldRational
import Canon.Lemmas.StatementNotions.MeromorphicTensor.FunctorExamples

/-!
# Changes of the formulas of Gautam and Toledano Laredo

The formulas for `X^±_{i,k}` and `Ψ^±_i(z)` fit together by the relation between
`[X^+_{i,k}, X^-_{i,l}]` and `Ψ^±_{i,k+l}`.  On the images of the evaluation modules of the Yangian of
`𝔰𝔩₂` this fixes the factor before the integrals, the sign of the exponent and the points at which
`Ψ^±_i(z)` are expanded.

## Main results

* `FurtherTheory.GTLFunctor.x_smul_of_linearEquiv`: the operators `X^±_k` on the image of an
  evaluation module.
* `FurtherTheory.GTLFunctor.exp_eq_of_formulas`: a condition on changed formulas.
-/

noncomputable section

namespace FurtherTheory.GTLFunctor

open QuantumGroup QuantumGroup.Yangian QuantumGroup.GTL FurtherProofs.GautamToledanoLaredo
open YangianEvalSlTwo
open scoped ModuleCat

/-- A series in `exp(2πiu)` is determined by its sums for `u` high up. -/
theorem eq_of_hasSum_cycExp {b b' : ℕ → ℂ} {F : ℂ → ℂ} {T T' : ℝ}
    (h : ∀ u : ℂ, T < u.im → HasSum (fun k => b k * cycExp u ^ k) (F u))
    (h' : ∀ u : ℂ, T' < u.im → HasSum (fun k => b' k * cycExp u ^ k) (F u)) : b = b' := by
  refine funext fun n => sub_eq_zero.1 (coeff_eq_zero_of_hasSum (c := fun k => b k - b' k) ?_ n)
  filter_upwards [eventually_exists_cycExp_eq (max T T')] with w ⟨u, hu, hum⟩
  obtain ⟨h₁, h₂⟩ := max_lt_iff.1 hum
  refine (sub_self (F u) ▸ (h u h₁).sub (h' u h₂)).congr_fun fun k => ?_
  rw [hu, smul_eq_mul]
  ring

/-- `φ^±_{i,±1}` on a vector of highest weight. -/
theorem phi_units_smul {I : Type*} {C : CartanDatum I} {q : ℂˣ} {N : Type*} [AddCommGroup N]
    [Module ℂ N] [Module (QuantumAffine C q) N] [IsScalarTower ℂ (QuantumAffine C q) N]
    (hc : ∀ w : N, QuantumAffine.cHalf C q 1 • w = w) {i : I}
    (hq : (QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ) ≠ 0) (r : ℤˣ)
    {w₀ w₁ : N} {α β : ℂ} (h₀ : QuantumAffine.x C q (-1) i 0 • w₀ = β • w₁)
    (h₁ : QuantumAffine.x C q 1 i r • w₁ = α • w₀) (h₂ : QuantumAffine.x C q 1 i r • w₀ = 0) :
    QuantumAffine.phi C q r i r • w₀ =
      (((QuantumAffine.qPow C q i : ℂ) - ((QuantumAffine.qPow C q i)⁻¹ : ℂˣ)) *
        (((r : ℤ) : ℂ) * (α * β))) • w₀ := by
  have h := LinearMap.congr_fun (QuantumAffine.lsmul_x_commutator_zero hc i r) w₀
  simp only [LinearMap.sub_apply, Module.End.mul_apply, Algebra.lsmul_coe, LinearMap.smul_apply, h₀,
    h₂, smul_zero, sub_zero, smul_comm _ β, h₁, smul_smul] at h
  rw [mul_smul, mul_smul, mul_comm α, h, smul_comm _ _⁻¹, smul_inv_smul₀ hq]
  rcases Int.units_eq_one_or r with rfl | rfl <;> simp [QuantumAffine.phi, QuantumAffine.freePhi]

variable {h a : ℂ}

/-- `x^-_0` moves the top vector to the bottom one. -/
theorem unitOp_false_topVector : unitOp h a false (topVector h a) = bottomVector h a := by
  change Matrix.mulVec !![(0 : ℂ), 0; 1, 0] ![1, 0] = ![0, 1]
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- `x^+_0` kills the top vector. -/
theorem unitOp_true_topVector : unitOp h a true (topVector h a) = 0 := by
  change Matrix.mulVec !![(0 : ℂ), 1; 0, 0] ![1, 0] = 0
  ext j
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

variable {q : ℂˣ} {c : Bool → Fin 1 → ℂ} {M : ModuleCat.{0} (Yangian CartanDatum.slTwo h)}
  {N : ModuleCat.{0} (QuantumAffine CartanDatum.slTwo q)} {g : M ≃ₗ[ℂ] N}

/-- The weights of the two basis vectors. -/
theorem xi_smul_map (f : Eval h a ≃ₗ[Yangian CartanDatum.slTwo h] M) :
    xi CartanDatum.slTwo h 0 0 • f (topVector h a) =
        ((CartanDatum.slTwo.d 0 : ℂ) * 1) • f (topVector h a) ∧
      xi CartanDatum.slTwo h 0 0 • f (bottomVector h a) =
        ((CartanDatum.slTwo.d 0 : ℂ) * (-1)) • f (bottomVector h a) := by
  have key {m : ℂ} {v : Eval h a} (hv : xiOp CartanDatum.slTwo h (Eval h a) 0 0 v = m • v) :
      xi CartanDatum.slTwo h 0 0 • f v = ((CartanDatum.slTwo.d 0 : ℂ) * m) • f v := by
    rw [show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul]
    exact ((f.map_smul _ v).symm.trans (congrArg f hv)).trans
      ((f.toLinearMap.restrictScalars ℂ).map_smul _ _)
  constructor <;> refine key ((xiOp_eval_apply 0 _).trans (funext fun j => ?_))
  · change _ = 1 * (![1, 0] : Fin 2 → ℂ) j
    fin_cases j <;> simp [topVector]
  · change _ = -1 * (![0, 1] : Fin 2 → ℂ) j
    fin_cases j <;> simp [bottomVector]

/-- **The operators `X^±_k` on the image of a module isomorphic to the evaluation module at `a`** are
`c^± exp(2πika) / Γ(ħ)` times a matrix unit. -/
theorem x_smul_of_linearEquiv (hg : IsGTLAction (q := q) CartanDatum.slTwo h c g)
    (f : Eval h a ≃ₗ[Yangian CartanDatum.slTwo h] M) (s : Bool) (k : ℤ) (v : Eval h a) :
    QuantumAffine.x CartanDatum.slTwo q (if s then 1 else -1) 0 k • g (f v) =
      (c s 0 / Complex.Gamma h * Complex.exp (2 * Real.pi * Complex.I * k * a)) •
        g (f (unitOp h a s v)) := by
  have h0 : h ≠ 0 := by simpa using hg.irrational 0
  have := hg.nonCongruent.1
  have : FiniteDimensional ℂ (Eval h a) := inferInstanceAs (FiniteDimensional ℂ (Fin 2 → ℂ))
  have he := isGTLAction_gtlHom (isNonCongruent_xiPoles h0 hg.nonCongruent) hg.q_eq hg.irrational
    hg.const (hasBoundIn_of_injective (hasBoundIn_xiPoles h0 M) (g := f.toLinearMap) f.injective)
  rw [← StatementNotions.MeromorphicTensor.apply_symm_smul he hg f, symm_x_smul_eval he]
  exact (g.toLinearMap ∘ₗ f.toLinearMap.restrictScalars ℂ).map_smul _ _

/-- **A condition on changed formulas.**  Let the quantum loop algebra act on the space of the
evaluation module at `a` by the formulas with all integrals multiplied by `κ`, the index `k` in their
integrands replaced by `σ(k)`, and `φ^r_{rk}`, for a sign `r`, the coefficients of the monodromy at
`z = 0`.  Then `r κ² exp(2πi (σ(r) + σ(0)) a) = -exp(-2πia)`. -/
theorem exp_eq_of_formulas (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I * h))
    (hh : ∀ r : ℚ, h ≠ r) (hcc : ∀ i, c true i * c false i =
      CartanDatum.slTwo.d i * Complex.Gamma (h * CartanDatum.slTwo.d i) ^ 2)
    (hM : IsNonCongruentModule CartanDatum.slTwo h M)
    (f : Eval h a ≃ₗ[Yangian CartanDatum.slTwo h] M)
    (hc : ∀ w : N, QuantumAffine.cHalf CartanDatum.slTwo q 1 • w = w) (r : ℤˣ) {κ : ℂ} {σ : ℤ → ℤ}
    (hx : ∀ (s : Bool) (k : ℤ) (m : ℂ) (v : M),
      xi CartanDatum.slTwo h 0 0 • v = ((CartanDatum.slTwo.d 0 : ℂ) * m) • v →
        ∀ φ : Module.Dual ℂ M, ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          φ (g.symm (QuantumAffine.x CartanDatum.slTwo q (if s then 1 else -1) 0 k • g v)) =
            κ * (c s 0 * ∑ᶠ p ∈ RationalSeries.poles (xOp CartanDatum.slTwo h M s 0),
              (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(p, ε),
                Complex.exp (2 * Real.pi * Complex.I * σ k * z) *
                  gxCoeff CartanDatum.slTwo h s 0 m φ v z))
    (hφ : ∀ (v : M) (φ : Module.Dual ℂ M), ∃ T : ℝ, ∀ u : ℂ, T < u.im → HasSum (fun k : ℕ =>
      φ (g.symm (QuantumAffine.phi CartanDatum.slTwo q r 0 (r * k) • g v)) *
        Complex.exp (2 * Real.pi * Complex.I * u) ^ k)
          (monodromyCoeff CartanDatum.slTwo h 0 φ v u)) :
    r * κ ^ 2 * Complex.exp (2 * Real.pi * Complex.I * (σ r + σ 0) * a) =
      -Complex.exp (-(2 * Real.pi * Complex.I * a)) := by
  have := hM.1
  obtain ⟨G, e, he⟩ := exists_isGTLAction hq hh hcc M
    (isNonCongruent_xiPoles (by simpa using hh 0) hM)
  have hq' := qPow_sub_inv_ne_zero (C := CartanDatum.slTwo) hq hh 0
  have key (s : Bool) (k : ℤ) {m : ℂ} {v : Eval h a}
      (hv : xi CartanDatum.slTwo h 0 0 • f v = ((CartanDatum.slTwo.d 0 : ℂ) * m) • f v) :
      QuantumAffine.x CartanDatum.slTwo q (if s then 1 else -1) 0 k • g (f v) =
        (κ * (c s 0 / Complex.Gamma h * Complex.exp (2 * Real.pi * Complex.I * σ k * a))) •
          g (f (unitOp h a s v)) := by
    refine g.symm.injective (sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_))
    obtain ⟨ε, e₁, e₂⟩ := ((hx s k m _ hv φ).and (he.apply_x s 0 (σ k) m _ hv φ)).exists
    rw [map_sub, e₁, ← e₂, x_smul_of_linearEquiv he f, map_smul, map_smul, map_smul, map_smul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, smul_eq_mul, smul_eq_mul,
      mul_assoc κ, sub_self]
  obtain ⟨ht, hb⟩ := xi_smul_map f
  have x₀ := x_smul_of_linearEquiv he f false 0 (topVector h a)
  have x₁ := x_smul_of_linearEquiv he f true (-1) (bottomVector h a)
  have x₂ := x_smul_of_linearEquiv he f true (-1) (topVector h a)
  have y₀ := key false 0 ht
  have y₁ := key true r hb
  have y₂ := key true r ht
  rw [unitOp_false_topVector] at x₀ y₀
  rw [StatementNotions.MeromorphicTensor.unitOp_true_bottomVector] at x₁ y₁
  rw [unitOp_true_topVector, map_zero, map_zero, smul_zero] at x₂ y₂
  have e₁ := phi_units_smul hc hq' r y₀ y₁ y₂
  have e₂ := phi_units_smul he.cHalf_smul hq' (-1) x₀ x₁ x₂
  have e₃ : g.symm (QuantumAffine.phi CartanDatum.slTwo q r 0 r • g (f (topVector h a))) =
      e.symm (QuantumAffine.phi CartanDatum.slTwo q (-1) 0 (-1) • e (f (topVector h a))) := by
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    obtain ⟨T, hT⟩ := hφ (f (topVector h a)) φ
    obtain ⟨T', hT'⟩ := he.apply_phi 0 (f (topVector h a)) φ
    rw [map_sub, sub_eq_zero]
    simpa using congrFun (eq_of_hasSum_cycExp hT fun u hu => (hT' u).2 hu) 1
  rw [Units.val_neg, Units.val_one] at e₂
  rw [e₁, e₂, map_smul, map_smul, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at e₃
  have e₄ := mul_left_cancel₀ hq' (smul_left_injective ℂ (fun e =>
    StatementNotions.MeromorphicTensor.topVector_ne_zero h a (f.map_eq_zero_iff.1 e)) e₃)
  have hΓ : Complex.Gamma h ≠ 0 := Complex.Gamma_ne_zero fun n e => hh (-n) (by simp [e])
  have hAB : c true 0 / Complex.Gamma h * (c false 0 / Complex.Gamma h) = 1 := by
    rw [div_mul_div_comm, hcc 0, show CartanDatum.slTwo.d 0 = 1 from rfl, Nat.cast_one, one_mul,
      mul_one, sq, div_self (mul_ne_zero hΓ hΓ)]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
    mul_neg_one, neg_mul] at e₄
  rw [mul_add, add_mul, Complex.exp_add]
  linear_combination e₄ - (r * κ ^ 2 * Complex.exp (2 * Real.pi * Complex.I * σ r * a) *
    Complex.exp (2 * Real.pi * Complex.I * σ 0 * a) +
      Complex.exp (-(2 * Real.pi * Complex.I * a))) * hAB

end FurtherTheory.GTLFunctor

end

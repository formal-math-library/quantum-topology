import Canon.Algebra.Lie.YangBaxter.Trichotomy
import Canon.Lemmas.Lie.SpectralYangBaxter.NormalForm
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor

/-!
# From the normal form to gauge steps

A solution whose numerator `H` has a polynomial, or a Laurent polynomial in an exponential, as
`exp (-u ad a) H` is one gauge step from a rational map, or from a rational map of an exponential.

## Main results

* `LieAlgebra.IsSolutionOn.exists_isGaugeStep_rational`: the case `k = 0`.
* `LieAlgebra.IsSolutionOn.exists_isGaugeStep_exp`: the case `k ≠ 0`.
-/

noncomputable section

open TensorProduct Module Filter Topology Set

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

omit [IsSimple ℂ g] in
/-- The contraction of the action of `a` on a tensor is the commutator with `ad a`. -/
theorem killingContract_lie (a : g) (t : g ⊗[ℂ] g) (η : g) :
    killingContract ℂ g ⁅a, t⁆ η =
      ⁅a, killingContract ℂ g t η⁆ - killingContract ℂ g t ⁅a, η⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      killingContract_tmul, killingContract_tmul, killingContract_tmul, killingContract_tmul,
      lie_smul, ← lie_skew a η, map_neg, LinearMap.neg_apply, killingForm_lie_left, neg_smul,
      sub_neg_eq_add]
  | add x y hx hy =>
    simp only [lie_add, map_add, LinearMap.add_apply, hx, hy]
    abel

omit [IsSimple ℂ g] in
/-- The exponential of the inner derivation in the normed algebra of endomorphisms. -/
theorem expAdjoint_eq_exp (a : g) (u : ℂ) :
    expAdjoint a u = ((NormedSpace.exp (u • adCLM a) : g →L[ℂ] g) : g →ₗ[ℂ] g) := by
  have : CompleteSpace g := FiniteDimensional.complete ℂ g
  let := moduleTopology ℂ (Module.End ℂ g)
  have : IsModuleTopology ℂ (Module.End ℂ g) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing ℂ (Module.End ℂ g)
  have := IsModuleTopology.toContinuousAdd ℂ (Module.End ℂ g)
  let e : (g →L[ℂ] g) ≃ₗ[ℂ] Module.End ℂ g :=
    (LinearMap.toContinuousLinearMap : (g →ₗ[ℂ] g) ≃ₗ[ℂ] (g →L[ℂ] g)).symm
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have : T2Space (Module.End ℂ g) := (Homeomorph.mk e.toEquiv he he').t2Space
  let φ : (g →L[ℂ] g) →+* Module.End ℂ g :=
    { e.toLinearMap.toAddMonoidHom with
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (u • adCLM a)).map φ he
  have hf : (φ ∘ fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (u • adCLM a) ^ n) =
      fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (u • ad ℂ g a) ^ n := funext fun n ↦ by
    change e _ = _
    rw [map_smul]
    congr 1
    exact map_pow φ _ n
  rw [hf] at hs
  unfold expAdjoint
  rw [NormedSpace.exp_eq_tsum ℂ]
  exact hs.tsum_eq

/-- The exponential on the first leg of a tensor given by its contraction. -/
theorem rTensor_expAdjoint_symm (a : g) (u : ℂ) (T : g →L[ℂ] g) :
    LinearMap.rTensor g (expAdjoint a u) ((contractCLM g).symm T) =
      (contractCLM g).symm ((NormedSpace.exp (u • adCLM a)).comp T) := by
  refine (contractCLM g).eq_symm_apply.mpr (ContinuousLinearMap.ext fun η ↦ ?_)
  rw [contractCLM_apply, killingContract_rTensor, expAdjoint_eq_exp, LinearMap.comp_apply,
    ← contractCLM_apply, LinearEquiv.apply_symm_apply]
  rfl

namespace IsSolutionOn

variable {G H : ℂ → g →L[ℂ] g} {k : ℂ} (h : IsSolutionOn G univ)
  (hz : ∀ u, AnalyticAt ℂ G u ↔ degenerateSine k u ≠ 0)
  (hHG : ∀ u, degenerateSine k u ≠ 0 → H u = degenerateSine k u • G u)
  {a : g} (ha : ∀ u, AnalyticAt ℂ G u → ∀ η, ⁅a, G u η⁆ = G u ⁅a, η⁆)
include h hz hHG ha

/-- A map which gives `exp (-u ad a)` of the solution off the poles is one gauge step from it. -/
theorem isGaugeStep_of_eq {F : ℂ → g ⊗[ℂ] g}
    (hF : ∀ u, degenerateSine k u ≠ 0 → F u = (degenerateSine k u)⁻¹ •
      (contractCLM g).symm ((NormedSpace.exp (-u • adCLM a)).comp (H u))) :
    IsGaugeStep (fun u ↦ (contractCLM g).symm (G u)) F := by
  refine ⟨1, 1, LieEquiv.refl, -a, fun u hu ↦ ?_, ?_⟩
  · refine (contractCLM g).injective (ContinuousLinearMap.ext fun η ↦ ?_)
    have hA : AnalyticAt ℂ G u := by
      simpa only [LinearEquiv.apply_symm_apply] using analyticAt_contractCLM_iff.mpr hu
    rw [contractCLM_apply, killingContract_lie, ← contractCLM_apply, ← contractCLM_apply,
      LinearEquiv.apply_symm_apply, neg_lie, neg_lie, map_neg, sub_neg_eq_add, ha u hA,
      neg_add_cancel, map_zero]
    rfl
  · have key : ∀ u, degenerateSine k u ≠ 0 → F u =
        (1 : ℂ) • TensorProduct.map ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) : g →ₗ[ℂ] g)
          ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) : g →ₗ[ℂ] g)
          (LinearMap.rTensor g (expAdjoint (-a) u) ((contractCLM g).symm (G (1 * u)))) := by
      intro u hu
      rw [hF u hu, hHG u hu, ContinuousLinearMap.comp_smul, map_smul, inv_smul_smul₀ hu,
        rTensor_expAdjoint_symm, one_mul, one_smul, map_neg, smul_neg, ← neg_smul]
      exact (LinearMap.congr_fun TensorProduct.map_id _).symm
    refine mem_codiscrete.mpr fun u ↦ disjoint_principal_right.2 ?_
    rw [compl_compl]
    exact (h.eventually_degenerateSine_ne_zero_nhdsNE hz u).mono key

/-- For `k = 0` the solution is one gauge step from a rational map. -/
theorem exists_isGaugeStep_rational (hk : k = 0) (P : ℕ →₀ (g →L[ℂ] g))
    (hP : ∀ u, (NormedSpace.exp (-u • adCLM a)).comp (H u) = P.sum fun i v ↦ u ^ i • v) :
    ∃ f, IsRationalMap f ∧ IsGaugeStep (fun u ↦ (contractCLM g).symm (G u)) f := by
  refine ⟨fun u ↦ u⁻¹ • P.sum fun i v ↦ u ^ i • (contractCLM g).symm v,
    ⟨Polynomial.X, P.mapRange (contractCLM g).symm (map_zero _), Polynomial.X_ne_zero,
      fun u _ ↦ ?_⟩,
    h.isGaugeStep_of_eq hz hHG ha fun u hu ↦ ?_⟩
  · rw [Polynomial.eval_X, Finsupp.sum_mapRange_index fun i ↦ smul_zero _]
  · subst hk
    rw [degenerateSine_of_zero, hP, map_finsuppSum]
    simp only [map_smul]

/-- For `k ≠ 0` the solution is one gauge step from a rational map of an exponential. -/
theorem exists_isGaugeStep_exp (hk : k ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (P : ℤ →₀ (g →L[ℂ] g))
    (hP : ∀ u, (NormedSpace.exp (-u • adCLM a)).comp (H u) =
      P.sum fun i v ↦ Complex.exp (i * k * u / n) • v) :
    ∃ (k₁ : ℂ) (f : ℂ → g ⊗[ℂ] g), k₁ ≠ 0 ∧ IsRationalMap f ∧
      IsGaugeStep (fun u ↦ (contractCLM g).symm (G u))
        fun u ↦ f (Complex.exp (k₁ * u)) := by
  obtain ⟨M, hnM, hM⟩ : ∃ M : ℕ, n ≤ M ∧ ∀ i ∈ P.support, 0 ≤ i + M :=
    ⟨max n (P.support.sup Int.natAbs), le_max_left _ _, fun i hi ↦ by
      have := Finset.le_sup (f := Int.natAbs) hi
      omega⟩
  set q : Polynomial ℂ :=
    Polynomial.C (1 / (2 * k)) * (Polynomial.X ^ (M + n) - Polynomial.X ^ (M - n)) with hq
  set p : ℕ →₀ g ⊗[ℂ] g :=
    ∑ i ∈ P.support, Finsupp.single (i + M).toNat ((contractCLM g).symm (P i)) with hp
  refine ⟨k / n, fun z ↦ (q.eval z)⁻¹ • p.sum fun i v ↦ z ^ i • v,
    div_ne_zero hk (Nat.cast_ne_zero.mpr hn), ⟨q, p, ?_, fun z _ ↦ rfl⟩,
    h.isGaugeStep_of_eq hz hHG ha fun u hu ↦ ?_⟩
  · refine mul_ne_zero (Polynomial.C_ne_zero.mpr (one_div_ne_zero (mul_ne_zero two_ne_zero hk)))
      fun h0 ↦ ?_
    have := congrArg (fun r ↦ Polynomial.coeff r (M + n)) h0
    simp [Polynomial.coeff_X_pow, show M + n ≠ M - n by omega] at this
  · set z := Complex.exp (k / n * u) with hzdef
    have hz0 : z ≠ 0 := Complex.exp_ne_zero _
    have hzn : z ^ n = Complex.exp (k * u) := by
      rw [hzdef, ← Complex.exp_nat_mul]
      congr 1
      field_simp
    have hzi : ∀ i : ℤ, z ^ i = Complex.exp (i * k * u / n) := fun i ↦ by
      rw [hzdef, ← Complex.exp_int_mul]
      congr 1
      ring
    have hden : q.eval z = z ^ M * degenerateSine k u := by
      have hpow : z ^ (M - n) = z ^ M * (z ^ n)⁻¹ := pow_sub₀ z hz0 hnM
      rw [degenerateSine, if_neg hk, Complex.sinh, Complex.exp_neg, hq, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X, hpow, pow_add, hzn]
      ring
    have hnum : (p.sum fun i v ↦ z ^ i • v) =
        z ^ M • P.sum fun i v ↦ Complex.exp (i * k * u / n) • (contractCLM g).symm v := by
      rw [hp, ← Finsupp.sum_finsetSum_index (fun i ↦ by simp) (fun i v w ↦ by simp [smul_add]),
        Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finsupp.sum_single_index (by simp), smul_smul, ← hzi, ← zpow_natCast z M,
        ← zpow_add₀ hz0, ← zpow_natCast, Int.toNat_of_nonneg (hM i hi), add_comm]
    beta_reduce
    rw [hden, hnum, hP, mul_inv, map_finsuppSum, smul_smul,
      mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ hz0), one_mul]
    simp only [map_smul]

end IsSolutionOn

end LieAlgebra

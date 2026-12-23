/-
The functions of order zero of Hitchin's operators with mean zero.
-/
import Canon.Lemmas.Analysis.ParametricManifoldIntegral
import Canon.Lemmas.FurtherTheory.Faithful.Operator.InvariantPotential
import Canon.Lemmas.FurtherNotions.HitchinOperator.PotentialRotation

/-!
# The functions of order zero with mean zero

On a closed moduli space the functions of order zero of Hitchin's operators can be chosen with mean
zero.  Along every tangent vector `v` of Teichmüller space they are then the derivatives, along the
part of type `(1, 0)` of `2v`, of the logarithms of the densities with mean zero.

## Main results

* `FurtherNotions.HitchinOperator.exists_isPotentialFamily_sum_eq`
-/

open FurtherTheory.Faithful MeasureTheory QuantumRep.SUn
open scoped ContDiff

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {g n N r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}

/-- Functions of the parameter alone can be subtracted from the functions of order zero. -/
theorem isPotentialFamily_sub (hψ : IsPotentialFamily Q C r φ ψ)
    {e : EuclideanSpace ℝ (Fin N) → Fin N → ℂ} (he : ∀ a, ContDiff ℝ ∞ fun y => e y a) :
    IsPotentialFamily Q C r φ fun y a m => ψ y a m - e y a where
  contMDiff a := by
    let := Q.charted
    exact (hψ.contMDiff a).sub ((he a).contMDiff.comp contMDiff_fst)
  solves y a c G hc hG x hx b := by
    let := Q.charted
    have h1 := hψ.solves y a c G hc hG x hx b
    rw [← h1, fderiv_sub_const]

/-- **The functions of order zero with mean zero** are the derivatives of the logarithms of the
densities, when these have mean zero. -/
theorem exists_isPotentialFamily_sum_eq (hirr : irreducibleModuli g n d = Set.univ)
    (hr : moduliDim g n = 2 * r) (hφ : IsDensityFamily Q C r φ)
    (hφχ : ∀ y χ m, φ y (twistModuli χ m) = φ y m) [MeasurableSpace (irreducibleModuli g n d)]
    [BorelSpace (irreducibleModuli g n d)] {μ : Measure (irreducibleModuli g n d)}
    [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≠ 0) (h0 : ∀ y, ∫ m, φ y m ∂μ = 0) :
    ∃ ψ, IsPotentialFamily Q C r φ ψ ∧ (∀ y a χ m, ψ y a (twistModuli χ m) = ψ y a m) ∧
      ∀ (y : EuclideanSpace ℝ (Fin N)) (v w : Fin N → ℝ),
        (∀ m X, ∑ a, w a • coordVariation Q C y a m X =
          Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) m
            (∑ a, v a • coordVariation Q C y a m X)) →
        ∀ m, ∑ a, (v a : ℂ) * ψ y a m = ∑ a, ((v a : ℂ) - Complex.I * w a) *
          (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ) := by
  let := Q.charted
  let := Q.isManifold
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ (compactSpace_moduli (g := g) (n := n) (d := d)).1)
  obtain ⟨ψ, hψ⟩ := exists_isPotentialFamily hirr hr hφ
  obtain ⟨ψ, hψ, hψχ⟩ := hψ.exists_invariant (fun m v => (contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) C.isTeichmullerPoint_lift C.contDiff_lift
    m v).differentiable (by simp)) hφχ
  -- the means
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin N) → Fin N → ℂ, ∀ y a,
      e y a = ((μ.real Set.univ : ℝ) : ℂ)⁻¹ * ∫ m, ψ y a m ∂μ := ⟨_, fun _ _ => rfl⟩
  have hes : ∀ a, ContDiff ℝ ∞ fun y => e y a := fun a => by
    have h1 := ParametricManifoldIntegral.contDiffOn_integral (μ := μ) (w := fun _ => 1)
      isOpen_univ continuous_const (hψ.contMDiff a).contMDiffOn
    simp only [one_smul] at h1
    simp only [he]
    exact contDiff_const.mul (contDiffOn_univ.1 h1)
  have hψ' := isPotentialFamily_sub hψ hes
  refine ⟨_, hψ', fun y a χ m => congrArg (· - e y a) (hψχ y a χ m), fun y v w hvw m => ?_⟩
  obtain ⟨b, hb⟩ := exists_sum_potential_eq hr
    (fun _ => exists_primitive_irreducibleModuli Q.two_le_genus Q.rank_pos hirr)
    (fun _ hh _ => exists_forall_eq_of_isHolomorphicFunctionAt fun m =>
      HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
        (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh m)
    hφ hψ' hvw
  have hint : ∀ {f : irreducibleModuli g n d → ℂ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hψc : ∀ a, Continuous (ψ y a) := fun a => ((hψ.contMDiff a).comp
    (f := fun m : irreducibleModuli g n d => (y, m))
      (contMDiff_const.prodMk contMDiff_id)).continuous
  have hφc : ∀ a, Continuous fun m =>
      ((deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ) : ℂ) := fun a =>
    Complex.continuous_ofReal.comp ((contMDiff_lineDeriv_family hφ.contMDiff _).comp
      (f := fun m : irreducibleModuli g n d => (y, m))
        (contMDiff_const.prodMk contMDiff_id)).continuous
  have hsum : ∀ {f : Fin N → irreducibleModuli g n d → ℂ},
      (∀ a, Continuous (f a) ∧ ∫ m, f a m ∂μ = 0) →
        Integrable (fun m => ∑ a, f a m) μ ∧ ∫ m, ∑ a, f a m ∂μ = 0 := fun hf =>
    ⟨integrable_finsetSum _ fun a _ => hint (hf a).1, by
      rw [integral_finsetSum _ fun a _ => hint (hf a).1, Finset.sum_eq_zero fun a _ => (hf a).2]⟩
  have h1 := hsum (f := fun a m => (v a : ℂ) * (ψ y a m - e y a)) fun a =>
    ⟨continuous_const.mul ((hψc a).sub continuous_const), by
      rw [integral_const_mul, integral_sub (hint (hψc a)) (integrable_const _), integral_const, he,
        Complex.real_smul, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hμ), sub_self, mul_zero]⟩
  have h2 := hsum (f := fun a m => ((v a : ℂ) - Complex.I * w a) *
      (deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 : ℝ)) fun a => by
    have h3 := ParametricManifoldIntegral.fderiv_integral_apply (μ := μ) (w := fun _ => 1)
      isOpen_univ continuous_const hφ.contMDiff.contMDiffOn (Set.mem_univ y)
      (EuclideanSpace.single a 1)
    simp only [one_smul, h0, fderiv_fun_const] at h3
    have h4 : ∀ m, deriv (fun τ : ℝ => φ (y + τ • EuclideanSpace.single a 1) m) 0 =
        fderiv ℝ (fun z => φ z m) y (EuclideanSpace.single a 1) := fun m => by
      have h5 : ContDiff ℝ ∞ fun y => φ y m := contMDiff_iff_contDiff.1
        (hφ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := m))))
      exact (h5.differentiable (by simp) y).lineDeriv_eq_fderiv
    refine ⟨continuous_const.mul (hφc a), ?_⟩
    rw [integral_const_mul, integral_complex_ofReal, integral_congr_ae (.of_forall h4), ← h3]
    exact mul_eq_zero_of_right _ (congrArg Complex.ofReal rfl)
  have h3 := integral_congr_ae (μ := μ) (.of_forall hb)
  rw [h1.2, integral_add h2.1 (integrable_const b), h2.2, integral_const, zero_add] at h3
  rw [hb m, (smul_eq_zero.1 h3.symm).resolve_left hμ, add_zero]

end FurtherNotions.HitchinOperator

end

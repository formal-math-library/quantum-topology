/-
The Kähler potential of the moduli space for `(2, 2, 0)` in an affine chart.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.AffineChart
import Canon.Lemmas.FurtherNotions.MongeAmpere.FubiniStudy

/-!
# The Kähler potential in an affine chart

In an affine chart of the moduli space for `(2, 2, 0)` the logarithm of the norm of a homogeneous
coordinate is a potential of the Kähler form.  It differs from the potential of the Fubini–Study
form by a bounded function.

## Main result

* `FurtherNotions.HitchinOperator.IsAffineChart.exists_potential`
-/

open Filter FlatConnection FurtherTheory.Faithful Function QuantumRep.SUn Set FurtherNotions.MongeAmpere
open scoped ComplexOrder ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinOperator

variable {Q : QuantumModuli 2 2 0} {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} (F : ProjectiveFrame Q h hh 4) (j : Fin 4)

/-- The square norm of the homogeneous coordinates. -/
theorem normSqOne_eq {p : Q.Total} (hp : F.toFun p j ≠ 0) :
    normSqOne (fun i => F.toFun p (j.succAbove i) / F.toFun p j) =
      (∑ i, ‖F.toFun p i‖ ^ 2) / ‖F.toFun p j‖ ^ 2 := by
  have h0 : ‖F.toFun p j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hp)
  rw [Fin.sum_univ_succAbove _ j, add_div, div_self h0, normSqOne, Finset.sum_div]
  simp only [norm_div, div_pow]

/-- **The Kähler potential in an affine chart.** -/
theorem IsAffineChart.exists_potential
    {c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin 3 → ℂ)}
    (hc : IsAffineChart Q h hh F.toFun j c) : ∃ φ : (Fin 3 → ℂ) → ℝ,
      (∀ p : IrrTotal Q, F.toFun p.1 j ≠ 0 →
        φ (c (Q.projIrr p)) = -Real.log (‖F.toFun p.1 j‖ ^ 2)) ∧
      (letI := Q.charted
        ∀ w ∈ c.target, ContDiffAt ℝ ∞ φ w ∧
          levi φ w = kahlerMatrix (𝓡 (moduliDim 2 2)) Q.form c.symm w ∧ (levi φ w).PosDef) ∧
      ∃ B, ∀ w ∈ c.target, |φ w - fubiniStudy w| ≤ B := by
  let := Q.charted
  have := Q.isManifold
  have := nonempty_irrTotal Q
  obtain ⟨hc, hcs, hcv⟩ := hc
  let σ : irreducibleModuli 2 2 0 → IrrTotal Q := surjInv (surjective_projIrr Q)
  have hσ : ∀ m, Q.projIrr (σ m) = m := surjInv_eq (surjective_projIrr Q)
  have hf : IsHolomorphicFrameOn (rotation Q.toPrequantumModuli) Q.projIrr Q.θ
      (Q.complexStructure h hh) c.source fun p : IrrTotal Q => F.toFun p.1 j := by
    refine ⟨fun p _ => (F.mem_verlindeFibre j).1.1 p, fun τ p _ => ?_, fun p hp => (hcs p).1 hp,
      fun p _ => (F.mem_verlindeFibre j).2.1 p⟩
    have h1 := congrFun (F.toFun_smul rfl (Circle.exp τ) p.1) j
    rw [Pi.smul_apply, smul_eq_mul, Circle.coe_exp, mul_comm] at h1
    exact h1.symm
  let φ : (Fin 3 → ℂ) → ℝ := fun w => -Real.log (‖F.toFun (σ (c.symm w)).1 j‖ ^ 2)
  have hφ : ∀ p : IrrTotal Q, Q.projIrr p ∈ c.source →
      φ (c (Q.projIrr p)) = -Real.log (‖F.toFun p.1 j‖ ^ 2) := fun p hp => by
    obtain ⟨a, ha⟩ := (Q.proj_eq_iff p.1 (σ (Q.projIrr p)).1).1
      (congrArg Subtype.val (hσ (Q.projIrr p))).symm
    have h1 := congrFun (F.toFun_smul rfl a p.1) j
    rw [ha, Pi.smul_apply, smul_eq_mul] at h1
    simp only [φ]
    rw [c.left_inv hp, h1, norm_mul, Circle.norm_coe, one_mul]
  refine ⟨φ, fun p hp => hφ p ((hcs p).2 hp), fun w hw => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := surjective_projIrr Q (c.symm w)
    have hps : Q.projIrr p ∈ c.source := hp ▸ c.map_target hw
    obtain rfl : c (Q.projIrr p) = w := by rw [hp, c.right_inv hw]
    refine ⟨?_, hf.levi_eq (isCircleConnection Q.toPrequantumModuli) (Ω := Q.symplecticForm)
      Q.curvature (form_complexStructure Q h hh)
      (fun m X hX => form_complexStructure_pos Q h hh m hX) hc subset_rfl hφ hps⟩
    have h1 : ContMDiffAt (𝓡 (moduliDim 2 2 + 1)) 𝓘(ℝ) ∞
        (fun q : IrrTotal Q => -Real.log (‖F.toFun q.1 j‖ ^ 2)) p :=
      ContMDiffAt.comp (g := fun z : ℂ => -Real.log (‖z‖ ^ 2)) p
        (((contDiffAt_id.norm_sq ℝ).log (pow_ne_zero 2 (norm_ne_zero_iff.2
          ((hcs p).1 hps)))).neg).contMDiffAt ((F.mem_verlindeFibre j).1.1 p)
    have h2 := ((isCircleConnection Q.toPrequantumModuli).contMDiffAt_of_comp
      (u := fun m => φ (c m)) h1 (eventually_of_mem
        ((c.open_source.preimage Q.contMDiff_proj.continuous).mem_nhds hps) fun q hq => hφ q hq)).1
    refine ((h2.comp_of_eq (hc.contMDiffAt_symm hps) (c.left_inv hps)).congr_of_eventuallyEq
      ?_).contDiffAt
    filter_upwards [c.open_target.mem_nhds (c.map_source hps)] with w hw
    rw [Function.comp_apply, c.right_inv hw]
  · have h1 : Continuous fun p : Q.Total => Real.log (∑ i, ‖F.toFun p i‖ ^ 2) := by
      refine (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
        F.continuous_toFun).norm.pow 2).log fun p h0 => F.ne_zero p (funext fun i => ?_)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h0 i
        (Finset.mem_univ i)
      simpa using h2
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
    refine ⟨B, fun w hw => ?_⟩
    obtain ⟨p, hp⟩ := surjective_projIrr Q (c.symm w)
    have hps : Q.projIrr p ∈ c.source := hp ▸ c.map_target hw
    obtain rfl : c (Q.projIrr p) = w := by rw [hp, c.right_inv hw]
    have hj := (hcs p).1 hps
    have h2 : fubiniStudy (c (Q.projIrr p)) =
        Real.log (∑ i, ‖F.toFun p.1 i‖ ^ 2) - Real.log (‖F.toFun p.1 j‖ ^ 2) := by
      rw [fubiniStudy, funext (hcv p), normSqOne_eq F j hj, Real.log_div ?_
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hj))]
      exact (Finset.sum_pos' (f := fun i => ‖F.toFun p.1 i‖ ^ 2) (fun i _ => sq_nonneg _)
        ⟨j, Finset.mem_univ j, pow_pos (norm_pos_iff.2 hj) 2⟩).ne'
    rw [hφ p hps, h2, show ∀ a b : ℝ, -a - (b - a) = -b from fun a b => by ring, abs_neg]
    exact hB p.1 (mem_univ _)

end FurtherNotions.HitchinOperator

end

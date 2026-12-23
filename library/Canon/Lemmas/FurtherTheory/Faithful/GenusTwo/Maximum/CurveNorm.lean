/-
The norm of a homogeneous coordinate along curves of representations of the group of genus two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FormBound
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Maximum.FrameNorm

/-!
# The norm of a homogeneous coordinate along curves

Along a smooth curve of quadruples of quaternions the logarithm of the norm of a homogeneous
coordinate of the moduli space of genus two changes at most by a constant times the size of the
constant terms of the Szegő kernels times the speed.

## Main results

* `FurtherTheory.Faithful.exists_norm_curveVelocity_le`: the velocity in terms of quaternions.
* `FurtherTheory.Faithful.exists_abs_log_norm_le`: the estimate.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge Filter Function Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Quaternion

noncomputable section

namespace FurtherTheory.Faithful

/-- The velocity of a curve of representations is bounded by that of its quadruple. -/
theorem exists_norm_curveVelocity_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ → Tip.Rep) (t : ℝ)
    (v : Tip.Quadruple), HasDerivAt (fun s => Tip.quad (γ s)) v t →
      ∑ x, ‖toVec (curveVelocity γ t (FreeGroup.of x))‖ ≤ C * ‖v‖ := by
  let L : ℍ[ℝ] →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := LinearMap.toContinuousLinearMap
    Quaternion.toMatrix.toLinearMap
  let E : ℍ[ℝ] →L[ℝ] EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    ((toVecCLM 2).restrictScalars ℝ).comp L
  refine ⟨4 * ‖E‖, by positivity, fun γ t v hv => ?_⟩
  have h1 : ∀ x, ‖toVec (curveVelocity γ t (FreeGroup.of x))‖ ≤ ‖E‖ * ‖v‖ := fun x => by
    have h2 : ∀ s, wordHom (γ s) (FreeGroup.of x) = L (Tip.quad (γ s) x) := fun s => by
      rw [wordHom, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact (Tip.toMatrix_quat _).symm
    have h3 : HasDerivAt (fun s => wordHom (γ s) (FreeGroup.of x)) (L (v x)) t := by
      simp only [h2]
      exact L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.1 hv x)
    have h4 : curveVelocity γ t (FreeGroup.of x) = L (v x * star (Tip.quad (γ t) x)) := by
      rw [curveVelocity, variation, wordHom_inv, h2, fderiv_apply_one_eq_deriv, h3.deriv]
      exact (congrArg (_ * ·) (Quaternion.toMatrix_star _).symm).trans
        (map_mul Quaternion.toMatrix _ _).symm
    rw [h4]
    refine (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_mul, norm_star, Tip.isUnitary_quad, mul_one]
    exact norm_le_pi_norm v x
  refine (Finset.sum_le_sum fun x _ => h1 x).trans_eq ?_
  simp
  ring

/-- **The norm of a homogeneous coordinate** changes along a smooth curve of quadruples, irreducible
between its ends, at most by a constant times the size of the constant terms of the Szegő kernels
times the speed. -/
theorem exists_abs_log_norm_le (Q : QuantumModuli 2 2 0) {h : SurfaceGroupExtension 2 →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h)
    {β : irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ}
    (hβ : IsHiggsForm Q h (Subtype.val ⁻¹' (spinorLocus h)ᶜ)
      (fun ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1))) β) {s : Q.Total → ℂ}
    (hs : IsPotentialFrame Q (spinorLocus h)ᶜ (fun m => β m) s) :
    ∃ (K : Set ℂ) (C : ℝ), IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧ 0 ≤ C ∧
      ∀ γ : ℝ → Tip.Rep, (ContDiff ℝ ∞ fun t => Tip.quad (γ t)) →
        (∀ t, Quotient.mk'' (γ t) ∉ spinorLocus h) →
        (∀ t ∈ Ioo (0 : ℝ) 1, Quotient.mk'' (γ t) ∈ irreducibleModuli 2 2 0) →
        ∀ M N, 0 ≤ M → (∀ t ∈ Ioo (0 : ℝ) 1, ∀ z ∈ K,
            ‖szegoDiagonal (szegoKernel (markingHom h) (surfaceHom (γ t))) z‖ ≤ M) →
          (∀ t ∈ Ioo (0 : ℝ) 1, ‖deriv (fun t => Tip.quad (γ t)) t‖ ≤ N) →
          ∀ p p₀, Q.proj p = Quotient.mk'' (γ 1) → Q.proj p₀ = Quotient.mk'' (γ 0) →
            |Real.log ‖s p‖ - Real.log ‖s p₀‖| ≤ C * M * N := by
  obtain ⟨K, C, hK, hKU, hC, hF⟩ := exists_formAlong_le Q hh
  obtain ⟨C', hC', hv⟩ := exists_norm_curveVelocity_le
  have hB := isFormField_szegoDiagonal le_rfl hh
  refine ⟨K, C * C', hK, hKU, by positivity, fun γ hγq hγD hγI M N hM0 hM hN p p₀ hp hp₀ => ?_⟩
  have hγ := Tip.isSmoothCurve_of_quad hγq
  obtain ⟨f, hf, hfβ⟩ := exists_higgsForm_curve Q isOpen_univ (h := fun _ : ℝ => h) (fun _ _ => hh)
    (fun _ _ _ _ _ => contDiffAt_const) hγ
    (b := fun _ t => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom (γ t))))
    (fun y hy => (IsEntrySmoothAt.comp (τ := fun y : (ℝ × ℝ) × ℂ => (y.1.1, y.2))
      (F := fun y => γ y.1.2) (hB.isEntrySmoothAt _ (mem_univ _) _ (hγD _) _ hy.2) (by fun_prop)
        (ContDiffAt.comp (g := fun t => entries (γ t)) y (contDiffAt_pi.2 fun x =>
          contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => (hγ x i j).contDiffAt)
            (by fun_prop))).contDiffWithinAt)
    (fun z hz t => hB.isVarietyForm z hz _ (hγD t)) (O := fun _ => Subtype.val ⁻¹' (spinorLocus h)ᶜ)
    (B := fun _ ρ => szegoDiagonal (szegoKernel (markingHom h) (surfaceHom ρ.1)))
    (fun z _ ρ t ht => ⟨show Quotient.mk'' ρ.1 ∈ (spinorLocus h)ᶜ from ht ▸ hγD t,
      by rw [ht]; exact fun _ _ => rfl⟩) (β := fun _ => β) (fun _ _ => hβ)
  obtain ⟨c, hc⟩ := exists_isParallelLift Q hγ
  have hcf : IsHorizontalLift Q (fun m => β m) γ c fun t => f (0, t) :=
    ⟨hc, hf.continuousOn.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, mem_univ _⟩,
      fun γ' t h => hfβ 0 (mem_univ _) γ' t h⟩
  -- the points of a fibre have one norm
  have hfib : ∀ t p, Q.proj p = Quotient.mk'' (γ t) → ‖s p‖ = ‖s (c t)‖ := fun t p hp => by
    obtain ⟨u, hu⟩ := (Q.proj_eq_iff _ _).1 (hp.trans (hc.proj_eq t).symm)
    rw [← hs.smul_mul u p (hp ▸ hγD t), norm_mul, Circle.norm_coe, mul_one, hu]
  rw [hfib 1 p hp, hfib 0 p₀ hp₀]
  refine (hs.abs_log_norm_sub_le hcf (fun t _ => hc.proj_eq t ▸ hγD t)
    (fun t ht => hc.proj_eq t ▸ hγI t ht) (δ := C * M * (C' * N)) fun t ht => ?_).trans_eq (by ring)
  -- the value of the form at a time between the ends
  classical
  have hirr : ∀ {s}, (Quotient.mk'' (γ s) : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0 →
    IsIrreducible (γ s).1 := fun h => isIrreducible_of_mk_mem h
  let F : ℝ → IrreducibleRep 2 2 0 := fun s =>
    if h : (Quotient.mk'' (γ s) : SpecialUnitaryModuli 2 2 0) ∈ irreducibleModuli 2 2 0 then
      ⟨γ s, hirr h⟩ else ⟨γ t, hirr (hγI t ht)⟩
  have hFγ : ∀ᶠ s in 𝓝 t, (F s).1 = γ s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simp only [F, dif_pos (hγI s hs)]
  have hFs : ∀ᶠ s in 𝓝 t, IsSmoothFamilyAt 𝓘(ℝ, ℝ) F s := by
    filter_upwards [hFγ.eventually_nhds] with s hs x i j
    exact ((hγ x i j).contDiffAt.congr_of_eventuallyEq
      (hs.mono fun r hr => by simp [IrreducibleRep.holonomy, hr])).contMDiffAt
  have h1 : ∀ x, variation (fun s => holonomyHom (F s)) t 1 (FreeGroup.of x) =
      curveVelocity γ t (FreeGroup.of x) := fun x => by
    have h2 : ∀ w, (fun s => holonomyHom (F s) w) =ᶠ[𝓝 t] fun s => wordHom (γ s) w := fun w =>
      hFγ.mono fun s hs => by
        beta_reduce
        rw [← hs]
        rfl
    rw [curveVelocity, variation, variation, (h2 _).fderiv_eq]
    exact congrArg (_ * ·) (h2 _).self_of_nhds
  have h2 := hF hβ hFs (show Quotient.mk'' (F t).1 ∈ (spinorLocus h)ᶜ from
    hFγ.self_of_nhds ▸ hγD t) M fun z hz => by
      rw [hFγ.self_of_nhds]
      exact hM t ht z hz
  simp only [h1] at h2
  refine (congrArg norm (hfβ 0 (mem_univ _) F t hFγ)).trans_le (h2.trans
    (mul_le_mul_of_nonneg_left ((hv γ t _ ((hγq.differentiable (by simp)) t).hasDerivAt).trans
      (mul_le_mul_of_nonneg_left (hN t ht) hC')) (mul_nonneg hC hM0)))

end FurtherTheory.Faithful

end

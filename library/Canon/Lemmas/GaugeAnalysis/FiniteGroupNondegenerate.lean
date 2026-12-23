/-
Flat connections over a finite fundamental group are non-degenerate.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerOrbit
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.AffineTransport
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.InstantonFloer.ConstantFamily

/-!
# Non-degeneracy over a finite fundamental group

Let `A` be a flat connection on a closed connected three-manifold with finite fundamental group.
The translations of the affine holonomy of a form `b` with `*d_A b = 0` are a cocycle with values
in the imaginary quaternions, and their average over the group shows that they are a coboundary.
So `b` is `d_A φ`, and if `d_A^* b = 0` it vanishes: every critical point of the unperturbed
functional is non-degenerate, reducible or not.  On a homology sphere every constant cylinder
function is small.

## Main results

* `GaugeAnalysis.exists_covDeriv_eq_of_finite`: twisted closed forms are exact.
* `GaugeAnalysis.isNondegenerate_zero_of_finite`: non-degeneracy.
* `GaugeAnalysis.isNondegenerate_loopFreeFamily_of_finite`: the same for constant cylinder functions.
* `GaugeAnalysis.isSmall_loopFreeFamily`: they are small on a homology sphere.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory
open InstantonFloer.Closed FarTopology.InstantonClosed FarTopology.InstantonClosed.Poincare

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **Twisted closed forms are exact** over a finite fundamental group. -/
theorem exists_covDeriv_eq_of_finite {x₀ : M} [Finite (FundamentalGroup M x₀)] {A b : Form M}
    (hA : IsConnection A) (hflat : starCurvature e A = 0) (hb : IsConnection b)
    (hcl : starCovCurl e A b = 0) :
    ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ y, (φ y).re = 0) ∧
      covDeriv e A φ = b := by
  obtain ⟨Φ, hre, hsec⟩ := exists_affineHolonomy hA hflat hb hcl x₀
  have : Fintype (FundamentalGroup M x₀) := Fintype.ofFinite _
  set N : ℝ := (Fintype.card (FundamentalGroup M x₀) : ℝ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set T := ∑ δ, translation (Φ δ) with hT
  have hfix : ∀ γ, T - linearPart (Φ γ) * T * star (linearPart (Φ γ)) = N • translation (Φ γ) := by
    intro γ
    rw [sub_eq_iff_eq_add]
    calc T = ∑ δ, translation (Φ (γ * δ)) :=
          (Equiv.sum_comp (Equiv.mulLeft γ) fun δ => translation (Φ δ)).symm
      _ = _ := by
          simp only [map_mul, translation_mul, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, ← Finset.mul_sum, ← Finset.sum_mul, hN, hT, Nat.cast_smul_eq_nsmul]
  have hT0 : T.re = 0 := Finset.sum_induction _ (fun q : ℍ[ℝ] => q.re = 0)
    (fun p q hp hq => by simp [hp, hq]) rfl fun δ _ => hre δ
  obtain ⟨φ, hφ, hφ0, hd, -⟩ := hsec (N⁻¹ • T) 1 (by simp [hT0]) fun γ => by
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hfix, smul_smul, inv_mul_cancel₀ hN0]
  exact ⟨φ, hφ, hφ0, by rwa [one_smul] at hd⟩

variable [MeasurableSpace M] [BorelSpace M]

omit [T2Space M] [ConnectedSpace M] in
/-- A continuous form whose square integral vanishes is zero. -/
theorem eq_zero_of_integral_inner_self {b : Form M} (hb : ∀ a, Continuous (b a))
    (h : ∫ x, ∑ a, ⟪b a x, b a x⟫ ∂Manifold.frameVolume e.toFun = 0) : b = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hc : Continuous fun x => ∑ a, ⟪b a x, b a x⟫ :=
    continuous_finsetSum _ fun a _ => (hb a).inner (hb a)
  have hz := eq_zero_of_integral_eq_zero (e := e) hc
    (fun _ => Finset.sum_nonneg fun _ _ => real_inner_self_nonneg)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) h
  funext a x
  have hx := congrFun hz x
  simp only [Pi.zero_apply] at hx
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg] at hx
  exact inner_self_eq_zero.1 (hx a (Finset.mem_univ a))

/-- **Every flat connection over a finite fundamental group is non-degenerate.**  The extended
Hessian is symmetric, so its kernel is the sum of the parallel functions and of the closed and
coclosed forms. -/
theorem isNondegenerate_zero_of_finite {x₀ : M} [Finite (FundamentalGroup M x₀)]
    (P : PerturbationFamily e) {A : Form M} (hA : A ∈ criticalSet P P.zero) :
    IsNondegenerate P P.zero A := by
  intro u hu hhess
  have hflat : starCurvature e A = 0 := by
    have h := hA
    rw [criticalSet_zero_eq_flat] at h
    exact h.2
  have hgd : ∀ b, P.gradientDeriv P.zero A b = 0 := fun b => by
    funext a y
    simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]
  simp only [hessian, hgd, Prod.mk_zero_zero, add_zero] at hhess
  have hd := Casson.isConnection_covDeriv_of_smooth (e := e) hA.1 hu.1 hu.2.1
  have hzero : covDeriv e A (0 : M → ℍ[ℝ]) = 0 := by
    funext a y
    simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact add_zero 0
  have hv : extendedHessian e A ((0 : M → ℍ[ℝ]), covDeriv e A u.1) =
      (covAdjoint e A (covDeriv e A u.1), 0) :=
    Prod.ext rfl (funext fun a => funext fun y => by
      simp [extendedHessian, hzero, hflat,
        Casson.starCovCurl_covDeriv_eq_lie hA.1 hu.1 hu.2.1 a y, Ring.lie_def])
  have hγ : covDeriv e A u.1 = 0 := eq_zero_of_integral_inner_self (e := e)
    (fun a => (hd a).1.continuous) (by
      have hsymm := integral_inner_extendedHessian e A hA.1 u
        ((0 : M → ℍ[ℝ]), covDeriv e A u.1) hu.1 (fun a => (hu.2.2 a).1) contMDiff_const
        fun a => (hd a).1
      rw [hhess, hv] at hsymm
      simp only [pairInner, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, inner_zero_left,
        inner_zero_right, Finset.sum_const_zero, add_zero, integral_zero] at hsymm
      rw [← Cylinder.integral_inner_covAdjoint_covDeriv e hA.1 hu.1 hu.1, hsymm]
      simp only [real_inner_comm])
  have h1 : covAdjoint e A u.2 = 0 := congrArg Prod.fst hhess
  have hcurl : starCovCurl e A u.2 = 0 := by
    simpa [extendedHessian, hγ] using congrArg Prod.snd hhess
  obtain ⟨φ, hφ, hφre, hdφ⟩ := exists_covDeriv_eq_of_finite (x₀ := x₀) hA.1 hflat hu.2.2 hcurl
  refine ⟨eq_zero_of_integral_inner_self (e := e) (fun a => (hu.2.2 a).1.continuous) ?_, hγ⟩
  rw [← hdφ, ← Cylinder.integral_inner_covAdjoint_covDeriv e hA.1 hφ hφ, hdφ, h1]
  simp

omit [T2Space M] [ConnectedSpace M] in
/-- The gradients of constant cylinder functions vanish. -/
theorem gradient_loopFreeFamily (π : (loopFreeFamily e).Element) (A : Form M) :
    (loopFreeFamily e).gradient π A = 0 := by
  funext a x
  simp [PerturbationFamily.gradient, loopFreeFamily, PerturbationFamily.ofConstant]

omit [T2Space M] [ConnectedSpace M] in
/-- Constant cylinder functions do not move the critical points. -/
theorem criticalSet_loopFreeFamily (π : (loopFreeFamily e).Element) :
    criticalSet (loopFreeFamily e) π = criticalSet (loopFreeFamily e) (loopFreeFamily e).zero := by
  simp [criticalSet, vectorField, gradient_loopFreeFamily]

omit [T2Space M] [ConnectedSpace M] in
/-- Constant cylinder functions do not move non-degeneracy. -/
theorem isNondegenerate_loopFreeFamily_iff (π : (loopFreeFamily e).Element) (A : Form M) :
    IsNondegenerate (loopFreeFamily e) π A ↔
      IsNondegenerate (loopFreeFamily e) (loopFreeFamily e).zero A := by
  have h : ∀ π' b, (loopFreeFamily e).gradientDeriv π' A b = 0 := fun π' b => by
    funext a x
    simp [PerturbationFamily.gradientDeriv, gradient_loopFreeFamily]
  simp [IsNondegenerate, hessian, h]

/-- Every critical point of a constant cylinder function over a finite fundamental group is
non-degenerate. -/
theorem isNondegenerate_loopFreeFamily_of_finite {x₀ : M} [Finite (FundamentalGroup M x₀)]
    {π : (loopFreeFamily e).Element} {A : Form M} (hA : A ∈ criticalSet (loopFreeFamily e) π) :
    IsNondegenerate (loopFreeFamily e) π A :=
  (isNondegenerate_loopFreeFamily_iff π A).2
    (isNondegenerate_zero_of_finite (x₀ := x₀) _ (criticalSet_loopFreeFamily π ▸ hA))

omit [ConnectedSpace M] in
/-- **Constant cylinder functions on a homology sphere are small**, of whatever norm. -/
theorem isSmall_loopFreeFamily (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (π : (loopFreeFamily e).Element) : IsSmall (loopFreeFamily e) π := by
  obtain ⟨h0, hnd, hred⟩ := hasOnlyTrivialReducible_zero (loopFreeFamily e) hM
  exact ⟨(loopFreeFamily e).norm π + 1, lt_add_one _, fun π' _ =>
    ⟨criticalSet_loopFreeFamily π' ▸ h0, (isNondegenerate_loopFreeFamily_iff π' 0).2 hnd,
      fun A hA => hred A (criticalSet_loopFreeFamily π' ▸ hA)⟩⟩

end GaugeAnalysis

end

import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Teichmuller.Moebius
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Homotopy.Lifting

/-!
# Immersed closed curves of a surface covered by the half-plane

The immersed closed curves of a surface that the half-plane covers correspond to the regular curves
of the half-plane whose projection is periodic.  The file also has a coordinate square of the
half-plane.
-/

open UpperHalfPlane Manifold Set
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The half-plane is a surface. -/
instance {n : WithTop ℕ∞} : IsManifold 𝓘(ℝ, ℂ) n ℍ := isOpenEmbedding_coe.isManifold_singleton

/-- The coordinate of the half-plane is smooth. -/
theorem contMDiff_coe_real {n : WithTop ℕ∞} :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) n ((↑) : ℍ → ℂ) :=
  fun _ => contMDiffAt_extChartAt

/-- A curve of the half-plane is smooth if its coordinate is. -/
theorem contMDiff_of_contDiff_coe {n : WithTop ℕ∞} {κ : ℝ → ℍ}
    (h : ContDiff ℝ n fun t => (κ t : ℂ)) : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) n κ :=
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_coe (contMDiff_iff_contDiff.2 h)

/-- The velocity of a curve of the half-plane is the derivative of its coordinate. -/
theorem mfderiv_eq_deriv_coe {κ : ℝ → ℍ} {t : ℝ} (h : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) κ t) :
    mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) κ t (1 : ℝ) = deriv (fun s => (κ s : ℂ)) t := by
  rw [h.mfderiv]
  have h1 : writtenInExtChartAt 𝓘(ℝ) 𝓘(ℝ, ℂ) t κ = fun s => (κ s : ℂ) := rfl
  have h2 : Set.range 𝓘(ℝ) = Set.univ := by simp
  have h3 : extChartAt 𝓘(ℝ) t t = t := rfl
  rw [h1, h2, h3, fderivWithin_univ]
  change fderiv ℝ (fun s => (κ s : ℂ)) t (1 : ℝ) = _
  exact fderiv_apply_one_eq_deriv

/-- The velocity of the image of a regular curve under a local diffeomorphism is nonzero. -/
theorem mfderiv_comp_ne_zero {p : ℍ → S} (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {κ : ℝ → ℍ}
    {t : ℝ} (hκ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) κ t) :
    mfderiv 𝓘(ℝ) I (p ∘ κ) t ≠ 0 ↔ deriv (fun s => (κ s : ℂ)) t ≠ 0 := by
  rw [mfderiv_comp t (hp.mdifferentiable (by simp) _) hκ, ← mfderiv_eq_deriv_coe hκ, not_iff_not]
  constructor
  · intro h
    have h1 : mfderiv 𝓘(ℝ, ℂ) I p (κ t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) κ t (1 : ℝ)) = 0 :=
      congrArg (fun L : ℝ →L[ℝ] E => L 1) h
    exact (hp.mfderivToContinuousLinearEquiv (by simp) (κ t)).injective (h1.trans (map_zero _).symm)
  · intro h
    refine ContinuousLinearMap.ext_ring ?_
    exact (congrArg (mfderiv 𝓘(ℝ, ℂ) I p (κ t)) h).trans (map_zero _)

/-- The velocity depends on the curve alone. -/
private theorem mfderiv_ne_zero_congr {f g : ℝ → S} (h : f = g) {t : ℝ}
    (hg : mfderiv 𝓘(ℝ) I g t ≠ 0) : mfderiv 𝓘(ℝ) I f t ≠ 0 := by
  subst h
  exact hg

/-- A regular curve of the half-plane that projects to a periodic curve of the surface gives an
immersed closed curve. -/
theorem exists_circle_of_curve {p : ℍ → S} (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p) {κ : ℝ → ℍ}
    (hκ : ContDiff ℝ ∞ fun t => (κ t : ℂ)) (hreg : ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0)
    (hper : Function.Periodic (p ∘ κ) 1) :
    ∃ K : C(Circle, S), (∀ t : ℝ, K (Circle.exp (2 * Real.pi * t)) = p (κ t)) ∧
      ContMDiff 𝓘(ℝ) I ∞ (fun t : ℝ => K (Circle.exp t)) ∧
        ∀ t : ℝ, mfderiv 𝓘(ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0 := by
  have hpi := Real.two_pi_pos.ne'
  have hκ' : ContDiff ℝ ∞ fun t => (κ (t / (2 * Real.pi)) : ℂ) := hκ.comp (by fun_prop)
  have hm := contMDiff_of_contDiff_coe hκ'
  have hK (t : ℝ) : p (κ ((Circle.exp t : ℂ).arg / (2 * Real.pi))) = p (κ (t / (2 * Real.pi))) := by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm, add_div, mul_div_cancel_right₀ _ hpi]
    simpa using hper.int_mul m (t / (2 * Real.pi))
  refine ⟨⟨fun z => p (κ ((z : ℂ).arg / (2 * Real.pi))), ?_⟩, fun t => ?_, ?_, fun t => ?_⟩
  · rw [isQuotientMap_circleExp.continuous_iff]
    exact (hp.contMDiff.continuous.comp hm.continuous).congr fun t => (hK t).symm
  · exact (hK _).trans (by rw [mul_div_cancel_left₀ _ hpi])
  · exact (hp.contMDiff.comp hm).congr hK
  · refine mfderiv_ne_zero_congr (g := p ∘ fun t => κ (t / (2 * Real.pi))) (funext hK)
      ((mfderiv_comp_ne_zero hp (hm.mdifferentiableAt (by simp))).2 ?_)
    have h1 := ((hκ.differentiable (by simp)) (t / (2 * Real.pi))).hasDerivAt.scomp t
      ((hasDerivAt_id t).div_const (2 * Real.pi))
    have h2 : deriv (fun s => (κ (s / (2 * Real.pi)) : ℂ)) t = _ := h1.deriv
    rw [h2]
    exact smul_ne_zero (one_div_ne_zero hpi) (hreg _)

/-- A closed immersed curve of the surface lifts to a regular curve of the half-plane. -/
theorem exists_curve_of_circle {p : ℍ → S} (hp : IsLocalDiffeomorph 𝓘(ℝ, ℂ) I ∞ p)
    (hcov : IsCoveringMap p) (hsurj : Function.Surjective p) {K : C(Circle, S)}
    (hK : ContMDiff 𝓘(ℝ) I ∞ fun t : ℝ => K (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ) I (fun t : ℝ => K (Circle.exp t)) t ≠ 0) :
    ∃ κ : ℝ → ℍ, (∀ t : ℝ, p (κ t) = K (Circle.exp (2 * Real.pi * t))) ∧
      ContDiff ℝ ∞ (fun t => (κ t : ℂ)) ∧ ∀ t, deriv (fun s => (κ s : ℂ)) t ≠ 0 := by
  obtain ⟨z, hz⟩ := hsurj (K (Circle.exp 0))
  obtain ⟨η, ⟨-, hη⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (K.comp Circle.exp) (0 : ℝ) z hz
  have hpη : p ∘ η = fun t : ℝ => K (Circle.exp t) := hη
  -- the lift is smooth
  have hm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ η := fun t => by
    have ht := hp (η t)
    have h1 : ContMDiffAt 𝓘(ℝ) I ∞ (p ∘ η) t := by
      rw [hpη]
      exact hK t
    refine (ht.localInverse_contMDiffAt.comp t h1).congr_of_eventuallyEq ?_
    filter_upwards [η.continuous.continuousAt.preimage_mem_nhds
      (ht.localInverse.open_target.mem_nhds ht.localInverse_mem_target)] with s hs
    exact (ht.localInverse_left_inv hs).symm
  have hc : ContDiff ℝ ∞ fun t => (η t : ℂ) :=
    contMDiff_iff_contDiff.1 (contMDiff_coe_real.comp hm)
  have hd (t : ℝ) : deriv (fun s => (η s : ℂ)) t ≠ 0 :=
    (mfderiv_comp_ne_zero hp (hm.mdifferentiableAt (by simp))).1
      (mfderiv_ne_zero_congr hpη (hreg t))
  refine ⟨fun t => η (2 * Real.pi * t), fun t => congrFun hpη _, hc.comp (by fun_prop), fun t => ?_⟩
  have h1 := ((hc.differentiable (by simp)) (2 * Real.pi * t)).hasDerivAt.scomp t
    ((hasDerivAt_id t).const_mul (2 * Real.pi))
  have h2 : deriv (fun s => (η (2 * Real.pi * s) : ℂ)) t = _ := h1.deriv
  rw [h2, mul_one]
  exact smul_ne_zero Real.two_pi_pos.ne' (hd _)

/-- A coordinate square of the half-plane: the point with coordinates `x` and `e ^ y`. -/
noncomputable def square (x : EuclideanSpace ℝ (Fin 2)) : ℍ :=
  ⟨⟨x 0, Real.exp (x 1)⟩, Real.exp_pos _⟩

/-- The differential of the coordinate square. -/
noncomputable def squareFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((EuclideanSpace.proj (0 : Fin 2)).prod (Real.exp (x 1) • EuclideanSpace.proj (1 : Fin 2)))

/-- The coordinate square is differentiable. -/
theorem hasFDerivAt_square (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun x => (square x : ℂ)) (squareFDeriv x) x := by
  refine Complex.equivRealProdCLM.symm.hasFDerivAt.comp x (HasFDerivAt.prodMk
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt ?_)
  exact (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.exp

/-- The differential of the coordinate square is invertible. -/
theorem bijective_squareFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (squareFDeriv x) := by
  have he := (Real.exp_pos (x 1)).ne'
  refine Complex.equivRealProdCLM.symm.bijective.comp
    ⟨fun v w hvw => ?_, fun v => ⟨!₂[v.1, v.2 / Real.exp (x 1)], ?_⟩⟩
  · have h2 : v 0 = w 0 := congrArg Prod.fst hvw
    have h3 : Real.exp (x 1) * v 1 = Real.exp (x 1) * w 1 := congrArg Prod.snd hvw
    ext i
    fin_cases i
    exacts [h2, mul_left_cancel₀ he h3]
  · exact Prod.ext rfl (mul_div_cancel₀ _ he)

/-- The coordinate square is smooth. -/
theorem contMDiff_square : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ square :=
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_coe (contMDiff_iff_contDiff.2
    (Complex.equivRealProdCLM.symm.contDiff.comp ((EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.prodMk (EuclideanSpace.proj (1 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.exp)))

/-- The differential of the coordinate square is invertible. -/
theorem bijective_mfderiv_square (x : EuclideanSpace ℝ (Fin 2)) :
    Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) square x) := by
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) square x = fderiv ℝ (fun x => (square x : ℂ)) x := by
    rw [(contMDiff_square.mdifferentiableAt (by simp)).mfderiv]
    have h2 : Set.range (𝓡 2) = Set.univ := by simp
    rw [h2, fderivWithin_univ]
    rfl
  rw [h1, (hasFDerivAt_square x).fderiv]
  exact bijective_squareFDeriv x

end Teichmuller

/-
The flat connections on the complement of the Hopf link with its arc are non-degenerate.
-/
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Harmonic
import Canon.Lemmas.GaugeAnalysis.HopfHessian.Rigidity

/-!
# The Hopf link with its arc has non-degenerate critical points

The Hopf link with an arc is `K♮` of the unknot.  Its only flat singular connection is cut out
transversally: a pair `(γ, b)` in the kernel of the extended Hessian has `d_B * d_B γ = 0`, so
`γ = 0` and `d_B b = 0`, so `b = d_B ξ` with `ξ` bounded, and `d_B * b = 0` gives `b = 0`.

## Main results

* `GaugeAnalysis.HopfHessian.hasInjectiveHessian_hopf`: non-degeneracy for the Hopf link with its arc.
* `GaugeAnalysis.HopfHessian.hasInjectiveHessian_greatDisk`: non-degeneracy for the disk of the
  unknot.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric SingularInstanton GaugeAnalysis.InstantonChain GaugeAnalysis.HopfFlat

noncomputable section

namespace GaugeAnalysis.HopfHessian

/-- The covariant divergence on the complement depends on the values there. -/
theorem covDiv_congr {A β β' : Form} (h : ∀ a, ∀ x ∈ greatHopf.complement, β a x = β' a x)
    {x : ℍ[ℝ]} (hx : x ∈ greatHopf.complement) : covDiv A β x = covDiv A β' x :=
  Finset.sum_congr rfl fun a _ => by
    rw [frameDeriv_congr_of_eqOn isOpen_hopfCone complement_greatHopf_eq a (h a) hx, h a x hx]

/-- The star of a form at a point depends on the values at the point. -/
theorem starOne_congr {G : Gram} {b b' : Form} {x : ℍ[ℝ]} (h : ∀ a, b a x = b' a x) (a : Fin 3) :
    starOne G b a x = starOne G b' a x := by
  simp only [starOne, h]

/-- **Non-degeneracy**: at every critical point of the unperturbed functional on the complement
of the Hopf link with its arc the extended Hessian is injective. -/
theorem hasInjectiveHessian_hopf {B : Form}
    (hB : B ∈ criticalSet greatHopf.complement (coneMetric hopfFn) hopfModel fun _ => 0) :
    HasInjectiveHessian greatHopf.complement (coneMetric hopfFn) hopfModel (fun _ => 0) B := by
  set V := greatHopf.complement
  set G := coneMetric hopfFn
  have hU := isOpen_hopfCone
  have hV := complement_greatHopf_eq
  obtain ⟨hs, hre⟩ := smoothOn_of_mem_configurationSpace hB.1
  have hflat : ∀ a, ∀ x ∈ V, curvatureForm B a x = 0 := fun a x hx => by
    have h := hB.2 a x hx
    rw [variation_zero hU hV, Pi.zero_apply, Pi.zero_apply, add_zero] at h
    exact h
  have hirr := isIrreducible_of_mem_configurationSpace_hopfModel hB.1
  intro u hu hker
  obtain ⟨hγ, hb, hure, hbdd⟩ := hu
  obtain ⟨C, hC⟩ := hbdd 0
  simp only [Function.iterate_zero, id_eq] at hC
  have hG : ∀ x, (G x).PosDef := posDef_coneMetric hopfFn
  have h1 : ∀ x ∈ V, covDiv B (starOne G u.2) x = 0 ∧
      ∀ a, starTwo G (covCurl B u.2) a x = covDeriv B u.1 a x := fun x hx => by
    obtain ⟨e1, e2⟩ := hker x hx
    rw [perturbedHessian_zero_perturbation hU hV] at e1 e2
    exact ⟨(smul_eq_zero.1 e1).resolve_left (inv_ne_zero (Real.sqrt_pos.2 (hG x).det_pos).ne'),
      fun a => sub_eq_zero.1 (e2 a)⟩
  have hstar : ∀ a, ∀ x ∈ V, starOne G (covDeriv B u.1) a x = covCurl B u.2 a x := fun a x hx =>
    starOne_starTwo (hG x) (h1 x hx).2 a
  have hnorm : ∀ x ∈ V, ‖u.1 x‖ ≤ |C| ∧
      ∀ a, ‖u.2 a x‖ ≤ |C| * Real.sqrt (G x a a) := fun x hx => by
    refine ⟨?_, fun a => ?_⟩
    · have h0 : (0 : ℝ) ≤ ∑ a, ∑ d, (G x)⁻¹ a d * ⟪u.2 a x, u.2 d x⟫ := by
        have h := sum_inner_starOne_nonneg (hG x) u.2
        have hs0 := Real.sqrt_pos.2 (hG x).det_pos
        have e : ∑ c, ⟪starOne G u.2 c x, u.2 c x⟫ =
            Real.sqrt (G x).det * ∑ a, ∑ d, (G x)⁻¹ a d * ⟪u.2 a x, u.2 d x⟫ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [starOne, real_inner_smul_left, sum_inner]
          refine congrArg _ (Finset.sum_congr rfl fun d _ => ?_)
          rw [real_inner_smul_left, real_inner_comm]
        rw [e] at h
        exact nonneg_of_mul_nonneg_right h hs0
      refine le_trans ?_ ((hC x hx).trans (le_abs_self C))
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right h0)
    · rw [mul_comm]
      exact (norm_snd_le_pairNorm (hG x) u a).trans
        (mul_le_mul_of_nonneg_left ((hC x hx).trans (le_abs_self C)) (Real.sqrt_nonneg _))
  -- the function
  have hγ0 : ∀ a, ∀ x ∈ V, covDeriv B u.1 a x = 0 := fun a x hx =>
    covDeriv_eq_zero_of_harmonic hs hre hγ (fun y hy => (hnorm y hy).1)
      (fun y hy => by
        rw [covDiv_congr hstar hy]
        exact covDiv_covCurl_eq_zero hU hV hs hflat hb hy) a hx
  have hclosed : ∀ a, ∀ x ∈ V, covCurl B u.2 a x = 0 := fun a x hx => by
    rw [← hstar a x hx, starOne_congr (b' := 0) (fun d => hγ0 d x hx) a, starOne_zero]
    rfl
  -- the form
  obtain ⟨ξ, hξ, hξre, ⟨M, hM⟩, hξd⟩ := exists_bounded_potential hB.1 hflat hb
    (fun a x hx => (hure x hx).2 a) hclosed (abs_nonneg C) fun a x hx => (hnorm x hx).2 a
  intro x hx
  refine ⟨eq_zero_of_covDeriv_eq_zero hU hV hre hirr hγ (fun y hy => (hure y hy).1) hγ0 hx,
    fun a => ?_⟩
  rw [← hξd a x hx]
  exact covDeriv_eq_zero_of_harmonic hs hre hξ hM (fun y hy => by
    rw [covDiv_congr (fun c z hz => starOne_congr (fun d => hξd d z hz) c) hy]
    exact (h1 y hy).1) a hx

/-- The critical points of the unknot's `K♮`, the Hopf link with its arc, are non-degenerate. -/
theorem hasInjectiveHessian_greatDisk :
    ∀ β ∈ criticalSet greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel (fun _ => 0),
      HasInjectiveHessian greatDisk.arcLink.complement (coneMetric hopfFn) hopfModel
        (fun _ => 0) β := by
  rw [greatDisk_complement]
  exact fun _ hβ => hasInjectiveHessian_hopf hβ

end GaugeAnalysis.HopfHessian

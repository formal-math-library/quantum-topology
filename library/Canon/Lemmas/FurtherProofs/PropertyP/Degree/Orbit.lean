/-
The derivatives of the time and of the angle on a manifold with translations and rotations.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.Transport

/-!
# The time and the angle

The derivatives of the time and of the angle are invariant and closed, and they are the components
of the velocities of the translations and rotations.

## Main results

* `FurtherProofs.PropertyP.IsPlaneMotion.sum_inner_placeRate`: the time and the angle along the
  motions.
* `FurtherProofs.PropertyP.IsPlaneMotion.frameDeriv_placeRate_sub`: their differentials are
  closed.
* `FurtherProofs.PropertyP.IsPlaneMotion.formPullback_orbit`: forms along the motions of a point.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M}

/-- The derivative of a function along a path. -/
theorem HasVelocityAt.deriv_comp {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ι → (x : M) → TangentSpace I x} {p : ℝ → M} {v : ι → ℝ} {s : ℝ}
    (h : HasVelocityAt e p v s) {f : M → V} (hf : MDifferentiableAt I 𝓘(ℝ, V) f (p s)) :
    deriv (fun r => f (p r)) s = ∑ i, v i • frameDeriv e i f (p s) := by
  obtain ⟨D, hD, hD1⟩ : ∃ D : ℝ →L[ℝ] V, HasFDerivAt (fun r => f (p r)) D s ∧
      D 1 = ∑ i, v i • frameDeriv e i f (p s) := by
    refine ⟨_, (hf.hasMFDerivAt.comp s h).hasFDerivAt, ?_⟩
    refine (congrArg (mfderiv I 𝓘(ℝ, V) f (p s)) (one_smul ℝ _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  exact hD.hasDerivAt.deriv.trans hD1

namespace IsPlaneMotion

variable (h : IsPlaneMotion G e v ρ μ)
include h

/-- The motions preserve the derivatives of the time and of the angle. -/
theorem placeRate_move (z : ℂ) (i : Fin 4) (x : M) :
    placeRate e ρ i (μ z x) = placeRate e ρ i x := by
  have h1 := h.frameDeriv_comp (z := z) (x := x) (h.contMDiff_place.mdifferentiable (by simp) _) i
  have h2 := frameDeriv_fun_mul e i (p := fun _ => Complex.exp (2 * Real.pi * z))
    mdifferentiableAt_const (h.contMDiff_place.mdifferentiable (by simp) x)
  simp only [h.place_eq] at h1
  rw [h2, frameDeriv_fun_const, zero_mul, add_zero] at h1
  rw [placeRate, placeRate, ← h1, h.place_eq, mul_left_comm,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

/-- The derivatives of the time and of the angle along the motions. -/
theorem sum_inner_placeRate (c : ℂ) (x : M) :
    ∑ i, inner ℝ c (v i x) • placeRate e ρ i x = c := by
  have h1 := (h.hasVelocityAt c x).deriv_comp (h.contMDiff_place.mdifferentiable (by simp) _)
  have h2 : HasDerivAt (fun r : ℝ => ρ (μ (r * c) x)) (2 * Real.pi * c * ρ x) 0 := by
    have h3 : HasDerivAt (fun r : ℝ => (2 * Real.pi * (r * c) : ℂ)) (2 * Real.pi * c) 0 := by
      simpa using (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).const_mul
        (2 * Real.pi : ℂ))
    simpa [h.place_eq] using h3.cexp.mul_const (ρ x)
  rw [h2.deriv] at h1
  have h0 := h.place_ne_zero x
  have hπ : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [Complex.ofReal_zero, zero_mul, h.zero] at h1
  have h3 : ∀ i, inner ℝ c (v i x) • placeRate e ρ i x =
      (inner ℝ c (v i x) • frameDeriv e i ρ x) / (2 * Real.pi * ρ x) := fun i =>
    (smul_div_assoc _ _ _).symm
  rw [Finset.sum_congr rfl fun i _ => h3 i, ← Finset.sum_div, ← h1]
  field_simp

theorem contMDiff_placeRate [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 4) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (placeRate e ρ i) := fun x => by
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => p.1 / (2 * Real.pi * p.2))
      (frameDeriv e i ρ x, ρ x) := by
    simp only [div_eq_mul_inv]
    refine contDiffAt_fst.mul ((contDiffAt_const.mul contDiffAt_snd).inv ?_)
    simp [Real.pi_ne_zero, h.place_ne_zero x]
  exact h1.comp_contMDiffAt (f := fun x => (frameDeriv e i ρ x, ρ x)) ((contMDiff_frameDeriv
    (contMDiffOn_univ.1 (he.contMDiffOn i)) h.contMDiff_place).prodMk_space h.contMDiff_place x)

/-- The differentials of the time and of the angle are closed. -/
theorem frameDeriv_placeRate_sub [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] (he : IsLocalFrameOn I E ∞ e univ) (i j : Fin 4) (x : M) :
    frameDeriv e i (placeRate e ρ j) x - frameDeriv e j (placeRate e ρ i) x =
      ∑ k, structureFunction he i j k x • placeRate e ρ k x := by
  have h0 : ∀ y, (2 * Real.pi * ρ y : ℂ) ≠ 0 := fun y => by
    simp [Real.pi_ne_zero, h.place_ne_zero y]
  have hd := h.contMDiff_place.mdifferentiable (by simp) x
  have h1 : ∀ i y, frameDeriv e i ρ y = (2 * Real.pi * ρ y) * placeRate e ρ i y := fun i y =>
    (mul_div_cancel₀ _ (h0 y)).symm
  have h2 : ∀ i j, frameDeriv e i (frameDeriv e j ρ) x = (2 * Real.pi * ρ x) *
      (frameDeriv e i (placeRate e ρ j) x +
        2 * Real.pi * (placeRate e ρ i x * placeRate e ρ j x)) := fun i j => by
    have h3 := frameDeriv_fun_mul e i (p := fun y => 2 * Real.pi * ρ y) (q := placeRate e ρ j)
      (x := x) (mdifferentiableAt_const.mul hd)
      ((h.contMDiff_placeRate he j).mdifferentiable (by simp) x)
    have h4 := frameDeriv_fun_mul e i (p := fun _ => (2 * Real.pi : ℂ)) mdifferentiableAt_const hd
    simp only [← h1] at h3
    rw [h3, h4, frameDeriv_fun_const, h1 i x]
    ring
  have h3 := frameDeriv_frameDeriv_sub he i j h.contMDiff_place x
  refine mul_left_cancel₀ (h0 x) (Eq.trans ?_ (h3.trans ?_))
  · rw [h2, h2]
    ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [h1 k x, mul_smul_comm]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] (he : IsLocalFrameOn I E ∞ e univ)
  {A : Fin 4 → M → ℍ[ℝ]} (x₀ : M)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
theorem contMDiff_orbit : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z => μ z x₀ :=
  h.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

omit [FiniteDimensional ℝ E] in
/-- The velocities of the motions of a point. -/
theorem coeff_mfderiv_orbit (z c : ℂ) (i : Fin 4) :
    he.coeff i (μ z x₀) (mfderiv 𝓘(ℝ, ℂ) I (fun z => μ z x₀) z c) =
      inner ℝ c (v i (μ z x₀)) := by
  have h1 : HasDerivAt (fun r : ℝ => r * c + z) c 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c).add_const z
  have h2 := h.hasVelocityAt c (μ z x₀)
  simp only [← h.add] at h2
  have h3 := h2.coeff_mfderiv he (F := fun z => μ z x₀) (φ := fun r : ℝ => r * c + z)
    ((h.contMDiff_orbit x₀).mdifferentiable (by simp) _) h1 i
  rwa [show ((0 : ℝ) : ℂ) * c + z = z by simp] at h3

/-- The pull-back of a form along the motions of a point. -/
theorem formPullback_orbit (z c : ℂ) :
    formPullback he (fun z => μ z x₀) A z c = moveValue v A c (μ z x₀) := by
  rw [formPullback_apply]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (· • A i (μ z x₀)) (h.coeff_mfderiv_orbit he x₀ z c i)

end IsPlaneMotion

end FurtherProofs.PropertyP

/-
A sheared parametrization of a solid torus.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.PeripheralCircles
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Knot.TubeCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A sheared tube

The shear `(t, w) ↦ (s, e^{-2 i sin s} w)` with `s = t + Im w` is a diffeomorphism of `ℝ × ℂ`
that keeps the core and the norm of `w`.  The tube that it makes of a tube `T` has the same
solid tori and the same core, and its meridian circle crosses the parallel circle of `T` in at
least three points.

## Main results

* `Knot.Tube.shear`: the sheared tube.
* `Knot.Tube.closedTube_shear`: it has the same solid tori.
* `Knot.Tube.exists_three_mem_meridian_shear`: three points of its meridian circle on the
  parallel circle of the tube.
-/

open scoped Manifold ContDiff

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The shear `(t, w) ↦ (s, e^{-2 i sin s} w)`, `s = t + Im w`, of `ℝ × ℂ`. -/
noncomputable def shearMap (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 + p.2.im, Complex.exp ((-(2 * Real.sin (p.1 + p.2.im)) : ℝ) * Complex.I) * p.2)

/-- The inverse of the shear of `ℝ × ℂ`. -/
noncomputable def shearInv (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 - (Complex.exp ((2 * Real.sin p.1 : ℝ) * Complex.I) * p.2).im,
    Complex.exp ((2 * Real.sin p.1 : ℝ) * Complex.I) * p.2)

theorem shearInv_shearMap (p : ℝ × ℂ) : shearInv (shearMap p) = p := by
  have h : Complex.exp ((2 * Real.sin (p.1 + p.2.im) : ℝ) * Complex.I) *
      (Complex.exp ((-(2 * Real.sin (p.1 + p.2.im)) : ℝ) * Complex.I) * p.2) = p.2 := by
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_neg_cancel,
      Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  simp only [shearInv, shearMap, h, add_sub_cancel_right]

theorem shearMap_shearInv (p : ℝ × ℂ) : shearMap (shearInv p) = p := by
  simp only [shearInv, shearMap, sub_add_cancel]
  rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, neg_add_cancel,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]

theorem norm_shearMap_snd (p : ℝ × ℂ) : ‖(shearMap p).2‖ = ‖p.2‖ := by
  rw [shearMap, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- A unit complex function of a smooth real function is smooth. -/
theorem contDiff_exp_ofReal_mul_I {f : ℝ × ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun p => Complex.exp ((f p : ℂ) * Complex.I) :=
  (Complex.contDiff_exp.restrict_scalars ℝ (𝕜' := ℂ)).comp
    ((Complex.ofRealCLM.contDiff.comp hf).mul contDiff_const)

theorem contDiff_shearMap : ContDiff ℝ ∞ shearMap :=
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.1 + p.2.im :=
    contDiff_fst.add (Complex.imCLM.contDiff.comp contDiff_snd)
  hs.prodMk ((contDiff_exp_ofReal_mul_I
    (contDiff_const.mul (Real.contDiff_sin.comp hs)).neg).mul contDiff_snd)

theorem contDiff_shearInv : ContDiff ℝ ∞ shearInv :=
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      Complex.exp ((2 * Real.sin p.1 : ℝ) * Complex.I) * p.2 :=
    (contDiff_exp_ofReal_mul_I
      (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).mul contDiff_snd
  (contDiff_fst.sub (Complex.imCLM.contDiff.comp h)).prodMk h

theorem contMDiff_shearMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ shearMap := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_shearMap.contMDiff

theorem contMDiff_shearInv :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ shearInv := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contDiff_shearInv.contMDiff

theorem mfderiv_shearMap_injective (p : ℝ × ℂ) :
    Function.Injective
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) shearMap p) := by
  have hcomp := mfderiv_comp p (contMDiff_shearInv.mdifferentiable (by simp) (shearMap p))
    (contMDiff_shearMap.mdifferentiable (by simp) p)
  have hid : shearInv ∘ shearMap = id := funext shearInv_shearMap
  rw [hid, mfderiv_id] at hcomp
  intro v₁ v₂ hv
  exact (congrArg (fun A => A v₁) hcomp).trans
    ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) shearInv (shearMap p))
      hv).trans (congrArg (fun A => A v₂) hcomp).symm)

theorem shearMap_add_two_pi (t : ℝ) (w : ℂ) :
    shearMap (t + 2 * Real.pi, w) = ((shearMap (t, w)).1 + 2 * Real.pi, (shearMap (t, w)).2) := by
  simp only [shearMap, add_right_comm t (2 * Real.pi) w.im, Real.sin_add_two_pi]

/-- The sheared tube: the same solid tori and the same cores as `T`. -/
noncomputable def shear (T : Tube L) : Tube L where
  toFun i p := T i (shearMap p)
  contMDiff' i := (T.contMDiff i).comp contMDiff_shearMap
  periodic' i t w := by
    rw [shearMap_add_two_pi, T.periodic]
  mfderiv_injective' i p := by
    have hcomp : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ shearMap) p =
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) (shearMap p)).comp
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) shearMap p) :=
      mfderiv_comp p ((T.contMDiff i).mdifferentiable (by simp) _)
        (contMDiff_shearMap.mdifferentiable (by simp) p)
    show Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i ∘ shearMap) p)
    rw [hcomp]
    exact (T.mfderiv_injective i _).comp (mfderiv_shearMap_injective p)
  injective' i j s t w w' h := by
    obtain ⟨hij, hw, k, hk⟩ := T.injective h
    simp only at hw hk
    have hs : Real.sin (s + w.im) = Real.sin (t + w'.im) := by
      rw [show s + w.im = t + w'.im + k * (2 * Real.pi) by linarith,
        Real.sin_add_int_mul_two_pi]
    rw [hs] at hw
    have hw' := mul_left_cancel₀ (Complex.exp_ne_zero _) hw
    exact ⟨hij, hw', k, by rw [hw'] at hk; linarith⟩
  core' i t := by
    rw [show shearMap (t, 0) = (t, 0) by simp [shearMap], T.core']

theorem shear_apply (T : Tube L) (i : Fin n) (p : ℝ × ℂ) : T.shear i p = T i (shearMap p) :=
  rfl

/-- The sheared tube has the same solid tori. -/
theorem closedTube_shear (T : Tube L) : T.shear.closedTube = T.closedTube := by
  refine Set.iUnion_congr fun i => Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨shearMap p, ⟨Set.mem_univ _, ?_⟩, rfl⟩
    rwa [mem_closedBall_zero_iff, norm_shearMap_snd, ← mem_closedBall_zero_iff]
  · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
    refine ⟨shearInv p, ⟨Set.mem_univ _, ?_⟩, congrArg (T i) (shearMap_shearInv p)⟩
    rw [mem_closedBall_zero_iff, ← norm_shearMap_snd, shearMap_shearInv]
    exact mem_closedBall_zero_iff.1 hp

/-- A positive angle `θ` with `θ = 2 sin (sin θ)` and `0 < sin θ`. -/
theorem exists_eq_two_mul_sin_sin : ∃ θ : ℝ, θ = 2 * Real.sin (Real.sin θ) ∧ 0 < Real.sin θ := by
  have hb : (0.46875 : ℝ) < Real.sin (1 / 2) := by
    have := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num at this ⊢
    linarith
  have hπ := Real.pi_lt_four
  have hπ3 := Real.pi_gt_three
  have ha : Real.pi / 6 - 2 * Real.sin (Real.sin (Real.pi / 6)) ≤ 0 := by
    rw [Real.sin_pi_div_six]
    linarith
  have hb' : 0 ≤ Real.pi - 2 * Real.sin (Real.sin Real.pi) := by
    rw [Real.sin_pi, Real.sin_zero]
    linarith
  obtain ⟨θ, ⟨h1, h2⟩, h⟩ := intermediate_value_Icc (by linarith : Real.pi / 6 ≤ Real.pi)
    (by fun_prop : ContinuousOn (fun θ => θ - 2 * Real.sin (Real.sin θ))
      (Set.Icc (Real.pi / 6) Real.pi)) ⟨ha, hb'⟩
  have h' : θ - 2 * Real.sin (Real.sin θ) = 0 := h
  refine ⟨θ, by linarith, Real.sin_pos_of_pos_of_lt_pi (by linarith) ?_⟩
  refine lt_of_le_of_ne h2 fun he => ?_
  rw [he, Real.sin_pi, Real.sin_zero] at h'
  linarith

/-- The meridian circle of the sheared tube meets the parallel circle of the tube in at least
three points. -/
theorem exists_three_mem_meridian_shear (T : Tube L) (i : Fin n) :
    ∃ p q r : M, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      ∀ x ∈ ({p, q, r} : Set M), x ∈ (T.shear.meridian i).carrier ∧ x ∈ (T.parallel i).carrier := by
  obtain ⟨θ, hθ, hpos⟩ := exists_eq_two_mul_sin_sin
  have hle := Real.sin_le_one θ
  have mem : ∀ φ : ℝ, φ = 2 * Real.sin (Real.sin φ) →
      T i (Real.sin φ, 1) ∈ (T.shear.meridian i).carrier ∧
        T i (Real.sin φ, 1) ∈ (T.parallel i).carrier := fun φ hφ => by
    refine ⟨?_, ?_⟩
    · rw [carrier_meridian]
      refine ⟨(0, Complex.exp (φ * Complex.I)), ⟨rfl, ?_⟩, ?_⟩
      · simp [Complex.norm_exp_ofReal_mul_I]
      · rw [shear_apply]
        congr 1
        simp only [shearMap, Complex.exp_ofReal_mul_I_im, zero_add, ← Complex.exp_add,
          ← add_mul, ← Complex.ofReal_add]
        rw [← hφ, neg_add_cancel, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    · rw [carrier_parallel]
      exact ⟨(Real.sin φ, 1), ⟨Set.mem_univ _, rfl⟩, rfl⟩
  have ne : ∀ a b : ℝ, 0 < a - b → a - b ≤ 2 → T i (a, 1) ≠ T i (b, 1) := fun a b h0 h2 e => by
    obtain ⟨-, -, k, hk⟩ := T.injective e
    have hπ := Real.pi_gt_three
    have hk0 : (0 : ℤ) < k := by
      by_contra! hk'
      have : (k : ℝ) ≤ 0 := by exact_mod_cast hk'
      nlinarith
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    nlinarith
  have h0 : Real.sin (-θ) = -Real.sin θ := Real.sin_neg θ
  refine ⟨T i (Real.sin θ, 1), T i (Real.sin 0, 1), T i (Real.sin (-θ), 1),
    ne _ _ (by rw [Real.sin_zero]; linarith) (by rw [Real.sin_zero]; linarith),
    ne _ _ (by linarith) (by linarith),
    ne _ _ (by rw [Real.sin_zero]; linarith) (by rw [Real.sin_zero]; linarith), ?_⟩
  rintro x (rfl | rfl | rfl)
  · exact mem θ hθ
  · exact mem 0 (by simp)
  · exact mem (-θ) (by rw [h0, Real.sin_neg]; linarith)

end Knot.Tube

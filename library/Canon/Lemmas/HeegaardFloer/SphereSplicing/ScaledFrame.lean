/-
The scaling of one coordinate by a holomorphic function, near its zeros.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.RingField
import Canon.Lemmas.HeegaardFloer.SphereSplicing.Splice

/-!
# Zeros of the scaling of one coordinate

Between complex frames over a disc of the plane, the first coordinate is multiplied by a holomorphic
function.  At a zero of the function the image is a complex hyperplane, and the derivative on the
kernel is the derivative of the function.

## Main results

* `HeegaardFloer.SphereSplicing.apply_eq_zero_iff_mem_range`: the image.
* `HeegaardFloer.SphereSplicing.inverse_fderiv_apply_of_eq_zero`: the derivative on the kernel.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} {c : ℝ × ℝ} {C C' M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-! ### The disc -/

/-- The point with a given coordinate. -/
theorem planeCoord_eq_iff (c q : ℝ × ℝ) (z : ℂ) :
    planeCoord c q = z ↔ q = (c.1 + z.re, c.2 + z.im) := by
  rw [planeCoord, Complex.ext_iff, Prod.ext_iff]
  simp [sub_eq_iff_eq_add']

/-! ### Scaling the first coordinate by a holomorphic function -/

section FirstScale

variable [NeZero d] {f : ℂ → ℂ} {q : ℝ × ℝ}

/-- The derivative of the scaling by a holomorphic function. -/
theorem hasFDerivAt_firstScale (hf : DifferentiableAt ℂ f (planeCoord c q)) :
    HasFDerivAt (fun x => firstScale d (f (planeCoord c x)))
      ((firstEntry d).comp ((ContinuousLinearMap.toSpanSingleton ℂ
        (deriv f (planeCoord c q))).restrictScalars ℝ ∘L
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
            Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))) q :=
  ((firstEntry d).hasFDerivAt.comp q (((hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp q
    (hasFDerivAt_planeCoord c q)).sub_const 1)).const_add 1

/-- Where the first coordinate is scaled by zero, the image is where the first coordinate is zero,
in the frames. -/
theorem apply_eq_zero_iff_mem_range {A A' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : IsUnit A)
    (hA' : IsUnit A') (w : Fin d → ℂ) : Ring.inverse A' w 0 = 0 ↔
      w ∈ range (A' * firstScale d 0 * Ring.inverse A) := by
  have h1 := fun w => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hA') w
  have h2 := fun w => DFunLike.congr_fun (Ring.mul_inverse_cancel _ hA') w
  have h3 := fun w => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hA) w
  refine ⟨fun h => ⟨A (Ring.inverse A' w), ?_⟩, ?_⟩
  · show A' (firstScale d 0 (Ring.inverse A (A _))) = w
    rw [show Ring.inverse A (A _) = _ from h3 _]
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (h2 w)
    rw [firstScale_apply]
    split_ifs with hi
    · rw [zero_mul, show i = 0 from Fin.ext hi]
      exact h.symm
    · rfl
  · rintro ⟨u, rfl⟩
    refine (congrFun (h1 (firstScale d 0 (Ring.inverse A u))) 0).trans ?_
    exact (firstScale_apply _ _ _).trans (by simp)

/-- At a zero of the scaling, the derivative on the kernel, in the frames. -/
theorem inverse_fderiv_apply_of_eq_zero (hC : DifferentiableAt ℝ C q)
    (hC' : DifferentiableAt ℝ C' q) (hu : IsUnit (C q)) (hu' : IsUnit (C' q))
    (hf : DifferentiableAt ℂ f (planeCoord c q)) (h0 : f (planeCoord c q) = 0)
    (hM : M =ᶠ[𝓝 q] fun x => C' x * firstScale d (f (planeCoord c x)) * Ring.inverse (C x)) :
    M q (C q (Pi.single 0 1)) = 0 ∧ ∀ u : ℝ × ℝ,
      Ring.inverse (C' q) (fderiv ℝ M q u (C q (Pi.single 0 1))) 0 =
        (u.1 + Complex.I * u.2) * deriv f (planeCoord c q) := by
  have h1 : ∀ w, Ring.inverse (C' q) (C' q w) = w :=
    fun w => DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu') w
  have h3 : Ring.inverse (C q) (C q (Pi.single 0 1)) = Pi.single 0 1 :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu) _
  have hw : firstScale d 0 (Pi.single 0 1) = 0 := funext fun i => by
    rw [firstScale_apply]
    split_ifs with hi
    · simp
    · rw [Pi.single_eq_of_ne fun h => hi (by rw [h]; rfl)]
      rfl
  obtain ⟨v, hv⟩ := hu
  have hE : DifferentiableAt ℝ (fun x => Ring.inverse (C x)) q :=
    ((hv ▸ v.contDiffAt_ringInverse (n := 1) : ContDiffAt ℝ 1 Ring.inverse (C q)).differentiableAt
      (by simp)).comp q hC
  have hMq : HasFDerivAt M _ q := ((hC'.hasFDerivAt.mul' (hasFDerivAt_firstScale hf)).mul'
    hE.hasFDerivAt).congr_of_eventuallyEq hM
  refine ⟨?_, fun u => ?_⟩
  · rw [hM.self_of_nhds]
    beta_reduce
    rw [h0]
    show C' q (firstScale d 0 (Ring.inverse (C q) (C q _))) = 0
    rw [h3, hw, map_zero]
  · rw [hMq.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, mul_apply_eq_comp,
      op_smul_eq_mul, ContinuousLinearMap.comp_apply, Pi.mul_apply, h3, h0, hw, map_zero, add_zero,
      map_add, Pi.add_apply, h1, firstScale_apply, firstEntry_apply]
    simp [add_mul]

end FirstScale

end HeegaardFloer.SphereSplicing

/-
Bands of a surface read in coordinates, and bands squeezed towards their cores.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Zone
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Reading bands in coordinates

A band of a surface is immersed at a point exactly when, in smooth coordinates there, the ratio of
the derivatives along the two variables is not real.  A band is squeezed towards its core by
`t ↦ t / √(1 + (k t)²)`, which does not change it to first order on the core.

## Main results

* `FurtherTheory.ColouredRelUnique.injective_reading_iff`,
  `FurtherTheory.ColouredRelUnique.crossField_reading_iff`.
* `FurtherTheory.ColouredRelUnique.squeeze`, with its elementary properties.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherTheory.ColouredRelUnique

/-- The squeeze of the cross variable of a band to the width `1 / k`. -/
def squeeze (k t : ℝ) : ℝ :=
  t / Real.sqrt (1 + (k * t) ^ 2)

theorem squeeze_den_pos (k t : ℝ) : 0 < Real.sqrt (1 + (k * t) ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

@[simp] theorem squeeze_zero_left (t : ℝ) : squeeze 0 t = t := by simp [squeeze]

@[simp] theorem squeeze_zero_right (k : ℝ) : squeeze k 0 = 0 := by simp [squeeze]

/-- The squeeze is smooth in both variables. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ fun p : ℝ × ℝ => squeeze p.1 p.2 :=
  contDiff_snd.div ((contDiff_const.add ((contDiff_fst.mul contDiff_snd).pow 2)).sqrt
    fun p => ne_of_gt (by positivity)) fun p => (squeeze_den_pos _ _).ne'

/-- The squeeze does not lengthen. -/
theorem abs_squeeze_le (k t : ℝ) : |squeeze k t| ≤ |t| := by
  rw [squeeze, abs_div, abs_of_pos (squeeze_den_pos k t)]
  exact div_le_self (abs_nonneg t) (Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (k * t)]))

theorem squeeze_mem_Icc (k : ℝ) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    squeeze k t ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_squeeze_le k t).trans (abs_le.2 ht))

/-- A large parameter squeezes into a narrow interval. -/
theorem abs_squeeze_le_inv {k : ℝ} (hk : 0 < k) (t : ℝ) : |squeeze k t| ≤ k⁻¹ := by
  rw [squeeze, abs_div, abs_of_pos (squeeze_den_pos k t), div_le_iff₀ (squeeze_den_pos k t),
    inv_mul_eq_div, le_div_iff₀ hk]
  calc |t| * k = Real.sqrt ((k * t) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hk, mul_comm]
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

/-- On the core the squeeze has derivative one. -/
theorem hasDerivAt_squeeze (k : ℝ) : HasDerivAt (squeeze k) 1 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + (k * t) ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul k).pow 2).const_add 1
  have h2 := (hasDerivAt_id (0 : ℝ)).div (h1.sqrt (by simp)) (by simp)
  have he : squeeze k = fun t => t / Real.sqrt (1 + (k * t) ^ 2) := rfl
  rw [he]
  refine h2.congr_deriv ?_
  simp

/-- Derivatives on a smaller interval are the same. -/
theorem derivWithin_eq_of_subset {g : ℝ → ℂ} {J J' : Set ℝ} {s : ℝ} (h : J' ⊆ J)
    (hg : DifferentiableWithinAt ℝ g J s) (hu : UniqueDiffWithinAt ℝ J' s) :
    derivWithin g J' s = derivWithin g J s :=
  (hg.hasDerivWithinAt.mono h).derivWithin hu

/-- Squeezing does not change the cross derivative on the core. -/
theorem derivWithin_comp_squeeze {g : ℝ → ℂ} (k : ℝ)
    (hg : DifferentiableWithinAt ℝ g (Icc (-1) 1) 0) :
    derivWithin (fun t => g (squeeze k t)) (Icc (-1) 1) 0 = derivWithin g (Icc (-1) 1) 0 := by
  have hu : UniqueDiffWithinAt ℝ (Icc (-1 : ℝ) 1) 0 :=
    uniqueDiffOn_Icc (by norm_num) 0 (by norm_num)
  have h := HasDerivWithinAt.scomp_of_eq (0 : ℝ) hg.hasDerivWithinAt
    (hasDerivAt_squeeze k).hasDerivWithinAt (fun t ht => squeeze_mem_Icc k ht)
    (squeeze_zero_right k).symm
  rw [one_smul] at h
  exact h.derivWithin hu

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {ψ : OpenPartialHomeomorph F ℂ}

/-- The differential of smooth coordinates is injective. -/
theorem injective_mfderiv_chart (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm ψ.target) {x : F} (hx : x ∈ ψ.source) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ x) := by
  intro v w hvw
  have h1 := (hψ.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h2 := (hψ'.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hx))).mdifferentiableAt
    (by simp)
  have he : (ψ.symm ∘ ψ) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (ψ.open_source.mem_nhds hx) fun y hy => ψ.left_inv hy
  have h := mfderiv_comp x h2 h1
  rw [he.mfderiv_eq, mfderiv_id] at h
  exact (DFunLike.congr_fun h v).trans ((congrArg
    (fun z => mfderiv 𝓘(ℝ, ℂ) (𝓡 2) ψ.symm (ψ x) z) hvw).trans (DFunLike.congr_fun h w).symm)

variable {f : ℝ × ℝ → F} {J T : Set ℝ} {s t : ℝ}

/-- The two derivatives of a band read in coordinates. -/
theorem derivs_reading (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)) (hs : s ∈ J) (ht : t ∈ T)
    (hJ : UniqueDiffWithinAt ℝ J s) (hT : UniqueDiffWithinAt ℝ T t) (hx : f (s, t) ∈ ψ.source) :
    let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (f (s, t))
    derivWithin (fun r => ψ (f (r, t))) J s = B (A (1, 0)) ∧
      derivWithin (fun r => ψ (f (s, r))) T t = B (A (0, 1)) := by
  intro A B
  have hd : HasFDerivWithinAt (ψ ∘ f) (B.comp A) (J ×ˢ T) (s, t) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((((hψ.contMDiffAt (ψ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)).hasMFDerivAt
        ).comp_hasMFDerivWithinAt (s, t) hf.hasMFDerivWithinAt)
  have hl : HasDerivWithinAt (fun r : ℝ => (r, t)) ((1 : ℝ), (0 : ℝ)) J s :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_id s J) (hasDerivWithinAt_const s J t)
  have hr' : HasDerivWithinAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) T t :=
    HasDerivWithinAt.prodMk (hasDerivWithinAt_const t T s) (hasDerivWithinAt_id t T)
  have hml : MapsTo (fun r : ℝ => (r, t)) J (J ×ˢ T) := fun r hr => ⟨hr, ht⟩
  have hmr : MapsTo (fun r : ℝ => (s, r)) T (J ×ˢ T) := fun r hr => ⟨hs, hr⟩
  exact ⟨(HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := s) hd hl hml rfl).derivWithin hJ,
    (HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := t) hd hr' hmr rfl).derivWithin hT⟩

/-- **A band is immersed** where the ratio of its two derivatives in coordinates is not real. -/
theorem injective_reading_iff (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)) (hs : s ∈ J) (ht : t ∈ T)
    (hJ : UniqueDiffWithinAt ℝ J s) (hT : UniqueDiffWithinAt ℝ T t) (hx : f (s, t) ∈ ψ.source) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)) ↔
      (derivWithin (fun r => ψ (f (s, r))) T t /
        derivWithin (fun r => ψ (f (r, t))) J s).im ≠ 0 := by
  obtain ⟨h1, h2⟩ := derivs_reading hψ hf hs ht hJ hT hx
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (f (s, t))
  have hB : Function.Injective B := injective_mfderiv_chart hψ hψ' hx
  rw [h1, h2, show ((B (A (0, 1))) / (B (A (1, 0)))).im ≠ 0 ↔ Function.Injective (B.comp A) from
    (injective_iff_im_div_ne_zero (B.comp A)).symm, ContinuousLinearMap.coe_comp,
    hB.of_comp_iff]
  rfl

/-- **The cross field of a band** read in coordinates. -/
theorem crossField_reading_iff (hψ : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ψ.source)
    (hψ' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 2) ∞ ψ.symm ψ.target)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)) (hs : s ∈ J) (ht : t ∈ T)
    (hJ : UniqueDiffWithinAt ℝ J s) (hT : UniqueDiffWithinAt ℝ T t) (hx : f (s, t) ∈ ψ.source) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t) ((0, 1) : ℝ × ℝ) ≠ 0 ↔
      derivWithin (fun r => ψ (f (s, r))) T t ≠ 0 := by
  rw [(derivs_reading hψ hf hs ht hJ hT hx).2]
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (J ×ˢ T) (s, t)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) ψ (f (s, t))
  have hB : Function.Injective B := injective_mfderiv_chart hψ hψ' hx
  show A (0, 1) ≠ 0 ↔ B (A (0, 1)) ≠ 0
  exact (map_ne_zero_iff B hB).symm

end FurtherTheory.ColouredRelUnique

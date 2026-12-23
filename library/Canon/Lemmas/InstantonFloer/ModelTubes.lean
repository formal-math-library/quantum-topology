/-
Families of parallel loops in the flat torus.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Families of loops in the flat three-torus

* `InstantonFloer.Closed.discDensity`: a smooth density on the plane, supported in the disc.
* `InstantonFloer.Closed.tube`: the loops round the first circle, immersed everywhere.
* `InstantonFloer.Closed.cubicTube`: the same loops with the disc mapped by `y ↦ ‖y‖² y`,
  immersed away from the central loop only.
* `InstantonFloer.Closed.shiftedTube`: the same loops, started half a turn later in the middle of
  the disc and at the same time near its boundary.
* `InstantonFloer.Closed.swayingTube φ`: the same loops moved across themselves by `φ τ` at the
  time `τ`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open MeasureTheory
open Manifold.FlatTorus (proj)

noncomputable section

namespace InstantonFloer.Closed

/-- A density on the disc. -/
def discDensity : EuclideanSpace ℝ (Fin 2) → ℝ :=
  ({ rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num } :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin 2))).normed volume

/-- The linear map `(τ, y) ↦ (τ / 2π, y₀, y₁)`. -/
def tubeMap : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((1 / (2 * Real.pi)) • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).smulRight
      (EuclideanSpace.single 0 1) +
    ((EuclideanSpace.proj (0 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).smulRight
      (EuclideanSpace.single 1 1) +
    ((EuclideanSpace.proj (1 : Fin 2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)))).smulRight
      (EuclideanSpace.single 2 1)

theorem tubeMap_apply (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    tubeMap (τ, y) = (τ / (2 * Real.pi)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      y 0 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      y 1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  simp [tubeMap, div_eq_inv_mul]

theorem tubeMap_injective : Function.Injective tubeMap := by
  rintro ⟨τ, y⟩ ⟨τ', y'⟩ h
  rw [tubeMap_apply, tubeMap_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp at h0 h1 h2
  refine Prod.ext ?_ (WithLp.ofLp_injective 2 (funext fun i => ?_))
  · simpa [Real.pi_ne_zero] using h0
  · fin_cases i
    · exact h1
    · exact h2

/-- `l` copies of the loops round the first circle of the torus. -/
def tube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Manifold.FlatTorus 3 := proj (tubeMap (τ, y))

/-- The loops round the first circle, composed with a change `g` of the parameters, are immersed
where the derivative of the change is injective. -/
theorem injective_mfderiv_tube_comp
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)}
    {L : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hg : HasFDerivAt g L p) (hL : Function.Injective L) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun q => proj (tubeMap (g q))) p) := by
  have hc : HasFDerivAt (fun q => tubeMap (g q)) (tubeMap.comp L) p :=
    tubeMap.hasFDerivAt.comp p hg
  have h1 := mfderiv_comp p
    (((Manifold.FlatTorus.contMDiff_proj 1) (tubeMap (g p))).mdifferentiableAt one_ne_zero)
    hc.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hc.fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
  intro v w hvw
  apply hL
  apply tubeMap_injective
  exact ((congrFun (congrArg DFunLike.coe h1) v).symm.trans hvw).trans
    (congrFun (congrArg DFunLike.coe h1) w)

/-- The loops round the first circle are immersed. -/
theorem injective_mfderiv_tube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tube p.1 p.2) (τ, y)) :=
  injective_mfderiv_tube_comp (hasFDerivAt_id (τ, y)) Function.injective_id

/-- The loops are smooth after a smooth change of the parameters. -/
theorem contMDiff_tube_comp
    {g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ fun q => proj (tubeMap (g q)) :=
  (Manifold.FlatTorus.contMDiff_proj ∞).comp (tubeMap.contDiff.comp hg).contMDiff

/-- A full turn returns to the same point. -/
theorem tube_add_two_pi (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    tube (τ + 2 * Real.pi) y = tube τ y := by
  have e : tubeMap (τ + 2 * Real.pi, y) =
      tubeMap (τ, y) + EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    rw [tubeMap_apply, tubeMap_apply, add_div, div_self (by positivity), add_smul, one_smul]
    abel
  change proj (tubeMap (τ + 2 * Real.pi, y)) = proj (tubeMap (τ, y))
  rw [e, Manifold.FlatTorus.proj_add_single_one]

/-- The loops with the disc mapped by `y ↦ ‖y‖² y`. -/
def cubicTube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Manifold.FlatTorus 3 :=
  tube τ (‖y‖ ^ 2 • y)

/-- The derivative of the change of parameters of `InstantonFloer.Closed.cubicTube`. -/
def cubicChange (y : EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((‖y‖ ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
      (2 • innerSL ℝ y).smulRight y).comp (ContinuousLinearMap.snd ℝ ℝ _))

/-- The change of parameters has that derivative. -/
theorem hasFDerivAt_cubicChange (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, ‖p.2‖ ^ 2 • p.2))
      (cubicChange y) (τ, y) := by
  have h : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => ‖w‖ ^ 2 • w)
      (‖y‖ ^ 2 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (2 • innerSL ℝ y).smulRight y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.smul (hasFDerivAt_id y)
  have h' := h.comp (τ, y) (hasFDerivAt_snd (𝕜 := ℝ) (p := (τ, y)))
  exact (hasFDerivAt_fst (𝕜 := ℝ) (p := (τ, y))).prodMk h'

/-- Away from the central loop the cubic loops are immersed. -/
theorem injective_mfderiv_cubicTube (τ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => cubicTube p.1 p.2) (τ, y)) := by
  refine injective_mfderiv_tube_comp (hasFDerivAt_cubicChange τ y) ?_
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨a, h⟩ := v
  have ha : a = 0 := congrArg Prod.fst hv
  have hh : ‖y‖ ^ 2 • h + (2 * ⟪y, h⟫) • y = 0 := by
    have := congrArg Prod.snd hv
    simpa [cubicChange, two_smul, two_mul, add_smul] using this
  have h2 := congrArg (fun w => ⟪y, w⟫) hh
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right] at h2
  have hn : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hy)
  have h3 : ⟪y, h⟫ = 0 := by
    have e : ⟪y, h⟫ * (3 * ‖y‖ ^ 2) = 0 := by linear_combination h2
    exact (mul_eq_zero.1 e).resolve_right (mul_ne_zero (by norm_num) hn)
  rw [h3, mul_zero, zero_smul, add_zero] at hh
  exact Prod.ext ha ((smul_eq_zero.1 hh).resolve_left hn)

/-- At the central loop the cubic loops are not immersed. -/
theorem not_injective_mfderiv_cubicTube :
    ¬ Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => cubicTube p.1 p.2)
      ((0, 0) : ℝ × EuclideanSpace ℝ (Fin 2))) := by
  intro hinj
  have hc : HasFDerivAt
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => tubeMap (p.1, ‖p.2‖ ^ 2 • p.2))
      (tubeMap.comp (cubicChange 0)) ((0, 0) : ℝ × EuclideanSpace ℝ (Fin 2)) :=
    tubeMap.hasFDerivAt.comp _ (hasFDerivAt_cubicChange 0 0)
  have h1 := mfderiv_comp ((0, 0) : ℝ × EuclideanSpace ℝ (Fin 2))
    (((Manifold.FlatTorus.contMDiff_proj 1) _).mdifferentiableAt one_ne_zero)
    hc.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hc.fderiv, Manifold.FlatTorus.mfderiv_proj] at h1
  let v : ℝ × EuclideanSpace ℝ (Fin 2) := (0, EuclideanSpace.single 0 1)
  have hz : cubicChange 0 v = cubicChange 0 0 := by simp [cubicChange, v]
  have hv : v = 0 := hinj (((congrFun (congrArg DFunLike.coe h1) v).trans
    (congrArg tubeMap hz)).trans (congrFun (congrArg DFunLike.coe h1) 0).symm)
  have := congrArg (fun w : ℝ × EuclideanSpace ℝ (Fin 2) => w.2 0) hv
  simp [v] at this

/-- A bump on the disc: one near the middle and zero from the radius one half. -/
def discBump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The loops started half a turn later in the middle of the disc. -/
def shiftedTube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Manifold.FlatTorus 3 :=
  tube (τ + Real.pi * discBump y) y

/-- From the radius one the shifted loops are the unshifted ones. -/
theorem shiftedTube_of_one_le (τ : ℝ) {y : EuclideanSpace ℝ (Fin 2)} (hy : 1 ≤ ‖y‖) :
    shiftedTube τ y = tube τ y := by
  rw [shiftedTube, discBump.zero_of_le_dist (by simp [discBump]; linarith), mul_zero, add_zero]

/-- The shifted loops are immersed. -/
theorem injective_mfderiv_shiftedTube (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => shiftedTube p.1 p.2) (τ, y)) := by
  have hb : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => Real.pi * discBump w)
      (Real.pi • fderiv ℝ discBump y) y :=
    (((discBump.contDiff (n := 1)).differentiable one_ne_zero) y).hasFDerivAt.const_mul _
  have hg := ((hasFDerivAt_fst (𝕜 := ℝ) (p := (τ, y))).add
    (hb.comp (τ, y) (hasFDerivAt_snd (𝕜 := ℝ) (p := (τ, y))))).prodMk
    (hasFDerivAt_snd (𝕜 := ℝ) (p := (τ, y)))
  refine injective_mfderiv_tube_comp hg ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨a, h⟩ := v
  have h2 : h = 0 := congrArg Prod.snd hv
  have h1 := congrArg Prod.fst hv
  simp [h2] at h1
  exact Prod.ext h1 h2

/-- In the middle the shift is half a turn. -/
theorem shiftedTube_zero_ne : shiftedTube 0 0 ≠ tube 0 0 := by
  intro h
  have hb : discBump (0 : EuclideanSpace ℝ (Fin 2)) = 1 :=
    discBump.one_of_mem_closedBall (by simp [discBump])
  rw [shiftedTube, hb, mul_one, zero_add] at h
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 0
  rw [tubeMap_apply, tubeMap_apply] at hn
  simp at hn
  have e : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) ∨ ((2 * n : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by
    push_cast
    have hp := Real.pi_pos
    field_simp at hn
    exact Or.inr (by linarith)
  rcases e with e | e <;> have := Int.cast_injective e <;> omega

/-- The loops moved by `φ τ` at the time `τ`, in the first direction of the disc. -/
def swayingTube (φ : ℝ → ℝ) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Manifold.FlatTorus 3 :=
  tube τ (y + φ τ • EuclideanSpace.single 0 1)

/-- The swaying loops of a differentiable function are immersed. -/
theorem injective_mfderiv_swayingTube {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3)
      (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => swayingTube φ p.1 p.2) (τ, y)) := by
  have hg := (hasFDerivAt_fst (𝕜 := ℝ) (p := (τ, y))).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (τ, y))).add
      ((((hφ τ).hasFDerivAt).comp (τ, y) (hasFDerivAt_fst (𝕜 := ℝ) (p := (τ, y)))).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))
  refine injective_mfderiv_tube_comp hg ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  obtain ⟨a, h⟩ := v
  have ha : a = 0 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  simp [ha] at h2
  exact Prod.ext ha h2

/-- The swaying loops of a smooth function are smooth. -/
theorem contMDiff_swayingTube {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) => swayingTube φ p.1 p.2 :=
  contMDiff_tube_comp
    (contDiff_fst.prodMk (contDiff_snd.add ((hφ.comp contDiff_fst).smul contDiff_const)))

/-- The swaying loops of a `2π`-periodic function are closed. -/
theorem swayingTube_add_two_pi {φ : ℝ → ℝ} (hφ : Function.Periodic φ (2 * Real.pi)) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    swayingTube φ (τ + 2 * Real.pi) y = swayingTube φ τ y := by
  rw [swayingTube, swayingTube, hφ τ, tube_add_two_pi]

/-- Where the sway is strictly between `0` and `1` the swaying loops leave the loops. -/
theorem swayingTube_ne_tube {φ : ℝ → ℝ} {τ : ℝ} (h0 : 0 < φ τ) (h1 : φ τ < 1)
    (y : EuclideanSpace ℝ (Fin 2)) : swayingTube φ τ y ≠ tube τ y := by
  intro h
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h 1
  rw [tubeMap_apply, tubeMap_apply] at hn
  simp at hn
  have h2 : (0 : ℝ) < |(n : ℝ)| ∧ |(n : ℝ)| < 1 := by
    rcases le_or_gt (n : ℝ) 0 with hneg | hpos
    · rw [abs_of_nonpos hneg]; constructor <;> linarith
    · rw [abs_of_pos hpos]; constructor <;> linarith
  have h3 : (0 : ℤ) < |n| ∧ |n| < 1 := by exact_mod_cast h2
  omega

end InstantonFloer.Closed

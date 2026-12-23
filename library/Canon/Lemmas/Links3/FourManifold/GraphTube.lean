/-
Thickened graphs of entire functions.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Thickened graphs

The graph of an entire function `φ`, with its normal planes, is the image of `ℂ × ℂ` under the
shear `(x, y) ↦ (x, y + φ x)`.  Families of such graphs are examples of families of thickened
discs in a 4-manifold.

## Main definitions and results

* `Published3.FourManifold.graphTube φ i`: the thickened graph of `φ i`.
* `Published3.FourManifold.mfderiv_graphTube`: its differential.
-/

open Function
open scoped ContDiff Manifold

noncomputable section

namespace Published3.FourManifold

variable {ι : Type*} {φ : ι → ℂ → ℂ}

/-- The thickened graph of the function `φ i`. -/
def graphTube (φ : ι → ℂ → ℂ) (i : ι) (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 + φ i p.1)

/-- Two graphs meet where the functions have the same value. -/
theorem graphTube_zero_eq_iff {i j : ι} {x y : ℂ} :
    graphTube φ i (x, 0) = graphTube φ j (y, 0) ↔ x = y ∧ φ i x = φ j y := by
  simp [graphTube]

/-- Over a point there are at most as many points of the graphs as there are graphs. -/
theorem encard_graphTube_le (φ : ι → ℂ → ℂ) (s : Set ℂ) (y : ℂ × ℂ) :
    {p : ι × ℂ | p.2 ∈ s ∧ graphTube φ p.1 (p.2, 0) = y}.encard ≤ ENat.card ι := by
  have h : Set.InjOn Prod.fst {p : ι × ℂ | p.2 ∈ s ∧ graphTube φ p.1 (p.2, 0) = y} := by
    rintro ⟨i, x⟩ ⟨-, hx⟩ ⟨j, x'⟩ ⟨-, hx'⟩ hij
    exact Prod.ext hij ((congrArg Prod.fst hx).trans (congrArg Prod.fst hx').symm)
  rw [← h.encard_image, ← Set.encard_univ]
  exact Set.encard_le_encard (Set.subset_univ _)

/-- The thickened graph of an entire function is smooth. -/
theorem contMDiff_graphTube {i : ι} (h : Differentiable ℂ (φ i)) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (graphTube φ i) :=
  (contDiff_fst.prodMk (contDiff_snd.add
    ((h.contDiff (n := ∞)).restrict_scalars ℝ |>.comp contDiff_fst))).contMDiff

/-- The differential of the thickened graph of an entire function. -/
theorem mfderiv_graphTube {i : ι} (h : Differentiable ℂ (φ i)) (p v : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ i) p v =
      (v.1, v.2 + deriv (φ i) p.1 * v.1) := by
  have h1 := (h p.1).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add (h1.comp p hasFDerivAt_fst))
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (graphTube φ i) p v = _
  rw [show fderiv ℝ (graphTube φ i) p = _ from h2.fderiv]
  simp [mul_comm]

/-- The thickened graph of an entire function is an immersion. -/
theorem bijective_mfderiv_graphTube {i : ι} (h : Differentiable ℂ (φ i)) (p : ℂ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ i) p) := by
  have h1 : (fun v : ℂ × ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ i) p v) =
      fun v => (v.1, v.2 + deriv (φ i) p.1 * v.1) := funext fun v => mfderiv_graphTube h p v
  change Bijective fun v : ℂ × ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ i) p v
  rw [h1]
  refine ⟨fun v w hvw => ?_, fun (w : ℂ × ℂ) => ⟨(w.1, w.2 - deriv (φ i) p.1 * w.1), ?_⟩⟩
  swap
  · exact Prod.ext rfl (sub_add_cancel _ _)
  obtain ⟨h2, h3⟩ := Prod.mk.inj hvw
  exact Prod.ext h2 (by simpa [h2] using h3)

/-- Two graphs are transverse where their slopes differ. -/
theorem exists_mfderiv_graphTube_add {i j : ι} (hi : Differentiable ℂ (φ i))
    (hj : Differentiable ℂ (φ j)) {x y : ℂ} (h : deriv (φ i) x ≠ deriv (φ j) y) (w : ℂ × ℂ) :
    ∃ u v : ℂ,
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ i) (x, 0) (u, 0)) +
        (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (graphTube φ j) (y, 0) (v, 0)) = w := by
  have h' := sub_ne_zero.2 h
  refine ⟨(w.2 - deriv (φ j) y * w.1) / (deriv (φ i) x - deriv (φ j) y),
    (deriv (φ i) x * w.1 - w.2) / (deriv (φ i) x - deriv (φ j) y), ?_⟩
  rw [mfderiv_graphTube hi, mfderiv_graphTube hj]
  refine Prod.ext ?_ ?_
  · change _ / _ + _ / _ = _
    field_simp
    ring
  · change 0 + _ * (_ / _) + (0 + _ * (_ / _)) = _
    field_simp
    ring

/-- The function `|t| t` is differentiable. -/
theorem hasDerivAt_abs_mul_self (t : ℝ) : HasDerivAt (fun t : ℝ => |t| * t) (2 * |t|) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds (2 * |0|)) :=
      (continuous_abs.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add, mul_zero, sub_zero, smul_eq_mul]
    field_simp
  · refine ((hasDerivAt_abs ht).mul (hasDerivAt_id t)).congr_deriv ?_
    rw [id, mul_one, mul_comm, self_mul_sign]
    ring

/-- The function `|t| t` is not twice differentiable. -/
theorem not_contDiff_abs_mul_self : ¬ ContDiff ℝ 2 fun t : ℝ => |t| * t := by
  intro h
  have h1 := (contDiff_succ_iff_deriv (n := 1)).1 h
  rw [show deriv (fun t : ℝ => |t| * t) = fun t => 2 * |t| from
    funext fun t => (hasDerivAt_abs_mul_self t).deriv] at h1
  refine not_differentiableAt_abs_zero ?_
  simpa using ((h1.2.2.differentiable (by simp)) 0).const_mul (1 / 2)

/-- The thickened graph of `|t| t`, where `t` is the real part of `x`. -/
def kinkTube (p : ℂ × ℂ) : ℂ × ℂ := (p.1, p.2 + (|p.1.re| * p.1.re : ℝ))

/-- The thickened graph of `|t| t` is an immersion. -/
theorem bijective_mfderiv_kinkTube (p : ℂ × ℂ) :
    Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) kinkTube p) := by
  have h1 := (hasDerivAt_abs_mul_self p.1.re).hasFDerivAt.comp p
    (Complex.reCLM.hasFDerivAt.comp p hasFDerivAt_fst)
  have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add (Complex.ofRealCLM.hasFDerivAt.comp p h1))
  have h3 : ∀ v : ℂ × ℂ, mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) kinkTube p v =
      (v.1, v.2 + ((2 * |p.1.re| * v.1.re : ℝ) : ℂ)) := fun v => by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ kinkTube p v = _
    rw [show fderiv ℝ kinkTube p = _ from h2.fderiv]
    simp [mul_comm]
  change Bijective fun v : ℂ × ℂ => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) kinkTube p v
  rw [funext h3]
  refine ⟨fun v w hvw => ?_, fun (w : ℂ × ℂ) =>
    ⟨(w.1, w.2 - ((2 * |p.1.re| * w.1.re : ℝ) : ℂ)), Prod.ext rfl (sub_add_cancel _ _)⟩⟩
  obtain ⟨h4, h5⟩ := Prod.mk.inj hvw
  exact Prod.ext h4 (by simpa [h4] using h5)

/-- The two lines `y = 0` and `y = x` with thickenings that induce opposite orientations. -/
def reversedLines (b : Bool) : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ :=
  if b then
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ) + ContinuousLinearMap.fst ℝ ℂ ℂ))
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod (Complex.conjCLE.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ - ContinuousLinearMap.fst ℝ ℂ ℂ)))
      (fun v => by simp) fun v => by simp
  else ContinuousLinearEquiv.refl ℝ (ℂ × ℂ)

/-- The second line with its thickening. -/
theorem reversedLines_true (v : ℂ × ℂ) :
    reversedLines true v = (v.1, (starRingEnd ℂ) v.2 + v.1) :=
  rfl

/-- The first line with its thickening. -/
theorem reversedLines_false (v : ℂ × ℂ) : reversedLines false v = v := rfl

/-- The second thickening reverses the orientation. -/
theorem det_reversedLines_true :
    LinearMap.det (reversedLines true : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) < 0 := by
  let A : (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun v => (v.1, v.2 + v.1)
      map_add' := fun v w => Prod.ext rfl (by simp; ring)
      map_smul' := fun a v => Prod.ext rfl (by simp; ring)
      invFun := fun v => (v.1, v.2 - v.1)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have h : (reversedLines true : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) =
      (A : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).restrictScalars ℝ ∘ₗ
        LinearMap.prodMap LinearMap.id (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
    LinearMap.ext fun v => rfl
  have hA : 0 < LinearMap.det ((A : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ).restrictScalars ℝ) := by
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, Complex.normSq_pos]
    exact A.isUnit_det'.ne_zero
  rw [h, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, Complex.det_conjAe]
  linarith

/-- The discs in the two lines are those in the graphs of `0` and of the identity: only the
thickenings differ. -/
theorem reversedLines_zero (b : Bool) (x : ℂ) :
    reversedLines b (x, 0) = graphTube (fun (b : Bool) x => if b then x else 0) b (x, 0) := by
  cases b <;> simp [graphTube, reversedLines_true, reversedLines_false]

/-- The thickened lines are linear, so each is its own differential. -/
theorem mfderiv_reversedLines (b : Bool) (p : ℂ × ℂ) :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (reversedLines b) p =
      (reversedLines b : ℂ × ℂ →L[ℝ] ℂ × ℂ) := by
  rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]

/-- The two lines meet in the origin alone. -/
theorem eq_zero_of_reversedLines_eq {i j : Bool} {x y : ℂ} (hne : (i, x) ≠ (j, y))
    (h : reversedLines i (x, 0) = reversedLines j (y, 0)) : i ≠ j ∧ x = 0 ∧ y = 0 := by
  rw [reversedLines_zero, reversedLines_zero] at h
  obtain ⟨rfl, h⟩ := graphTube_zero_eq_iff.1 h
  have hij : i ≠ j := fun hij => hne (Prod.ext hij rfl)
  cases i <;> cases j <;> simp_all

/-- The two lines are transverse. -/
theorem exists_mfderiv_reversedLines_add {i j : Bool} (hij : i ≠ j) (p q w : ℂ × ℂ) :
    ∃ u v : ℂ, (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (reversedLines i) p (u, 0)) +
      (show ℂ × ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (reversedLines j) q (v, 0)) = w := by
  rw [mfderiv_reversedLines, mfderiv_reversedLines]
  change ∃ u v : ℂ, reversedLines i (u, 0) + reversedLines j (v, 0) = w
  cases i <;> cases j
  · exact absurd rfl hij
  · exact ⟨w.1 - w.2, w.2, by simp [reversedLines_true, reversedLines_false]⟩
  · exact ⟨w.2, w.1 - w.2, by simp [reversedLines_true, reversedLines_false]⟩
  · exact absurd rfl hij

end Published3.FourManifold

/-
The components of harmonic forms on the covering of a curve of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveForm
import Canon.Lemmas.FurtherProofs.PropertyP.Number.NullField
import Canon.Lemmas.FurtherProofs.PropertyP.Number.ProductCokernel

/-!
# The components of harmonic forms

On the covering of a curve of genus two let `w` be a one-form with values in the imaginary
quaternions which is harmonic and twisted by the half turns.  Its components are the real parts of
multiples of three holomorphic forms.  The squares of the three forms are independent.

## Main definition

* `FurtherProofs.PropertyP.quaternionPart`: the components of imaginary quaternions.

## Main results

* `FurtherProofs.PropertyP.formSquare_eq_sum`: the square in terms of the components.
* `FurtherProofs.PropertyP.exists_sum_div_coverForm`: the squares are independent.
* `FurtherProofs.PropertyP.exists_quaternionPart_eq`: the components of harmonic forms.
-/

open FloerAnalysis.Diag.Hyperelliptic
open Set Filter Topology Manifold
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

private theorem unitI_parts : unitI.re = 0 ∧ unitI.imI = 1 ∧ unitI.imJ = 0 ∧ unitI.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem unitJ_parts : unitJ.re = 0 ∧ unitJ.imI = 0 ∧ unitJ.imJ = 1 ∧ unitJ.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The components `i`, `j` and `k` of a quaternion. -/
def quaternionPart (l : Fin 3) : ℍ[ℝ] →L[ℝ] ℝ :=
  innerSL ℝ ((![unitI, unitJ, unitI * unitJ] : Fin 3 → ℍ[ℝ]) l)

/-- The components in terms of the parts of a quaternion. -/
theorem quaternionPart_apply (v : ℍ[ℝ]) (l : Fin 3) :
    quaternionPart l v = ![v.imI, v.imJ, v.imK] l := by
  rw [quaternionPart, innerSL_apply_apply, Quaternion.inner_def]
  fin_cases l <;> simp [unitI_parts, unitJ_parts]

/-- The inner product of an imaginary quaternion and a quaternion. -/
theorem inner_eq_sum_quaternionPart {v w : ℍ[ℝ]} (hv : v.re = 0) :
    ⟪v, w⟫ = ∑ l, quaternionPart l v * quaternionPart l w := by
  simp [quaternionPart_apply, Fin.sum_univ_three, Quaternion.inner_def, hv]

/-- The half turns change the signs of the components. -/
theorem quaternionPart_pairTwist (g : Fin 2 → ℤˣ) (l : Fin 3) (v : ℍ[ℝ]) :
    quaternionPart l (pairTwist g * v * (pairTwist g)⁻¹) =
      (quaternionSign g l : ℤ) * quaternionPart l v := by
  have h : (pairTwist g)⁻¹ = star (pairTwist g) := inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_pairTwist, mul_one,
      Quaternion.coe_one])
  rw [h, quaternionPart_apply, quaternionPart_apply]
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;> fin_cases l <;>
    simp [pairTwist, quaternionSign, unitI_parts, unitJ_parts, h0, h1]

/-- **The square** of the real part of the form with the components `F`. -/
theorem formSquare_eq_sum {n : Fin 3 → ℝ} {a : FormSpace} (ha : a ∈ imaginaryForms) {X : Fin 3 → ℂ}
    (hX : IsQuarterTurn n X) {F : Fin 3 → ℂ}
    (hF : ∀ l i, quaternionPart l (a i.succ) = (F l * X i).re) (v : Fin 3 → ℝ) :
    formSquare n v a = ∑ l, (F l * ∑ i, v i • X i) ^ 2 := by
  have h1 : ∀ (c : Fin 3 → ℝ) l, quaternionPart l (formAlong c a) = (F l * ∑ i, c i • X i).re :=
    fun c l => by
      rw [formAlong_apply, map_sum, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hF, mul_smul_comm, Complex.smul_re]
  have h2 : ∀ c, (formAlong c a).re = 0 := fun c => by
    rw [formAlong_apply]
    simp only [Fin.sum_univ_three, Quaternion.re_add, Quaternion.re_smul, mem_imaginaryForms.1 ha,
      smul_zero, add_zero]
  set ξ := ∑ i, v i • X i with hξ
  have h3 : ∑ i, turnedVector n v i • X i = Complex.I * ξ := by
    have a0 := hX 0
    have a1 := hX 1
    have a2 := hX 2
    simp only [hξ, turnedVector, Fin.sum_univ_three, Fin.reduceAdd, zero_add, Complex.real_smul]
      at a0 a1 a2 ⊢
    push_cast
    linear_combination -(v 0 * a0 + v 1 * a1 + v 2 * a2)
  have h4 : ∀ l, quaternionPart l (formAlong (turnedVector n v) a) = -(F l * ξ).im := fun l => by
    rw [h1, h3, mul_left_comm, Complex.I_mul_re]
  have h5 : ∀ l, quaternionPart l (formAlong v a) = (F l * ξ).re := h1 v
  apply Complex.ext
  · simp only [formSquare, inner_eq_sum_quaternionPart (h2 _), h5, h4, Complex.re_sum, sq,
      Complex.mul_re (F _ * ξ), Finset.sum_sub_distrib, neg_mul_neg]
  · simp only [formSquare, inner_eq_sum_quaternionPart (h2 _), h5, h4, Complex.im_sum, sq,
      Complex.mul_im (F _ * ξ), mul_neg, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring

/-- The squares of the three forms are independent at three points. -/
theorem exists_sum_div_coverForm : ∃ (p : Fin 3 → curveRoots.Cover) (v : Fin 3 → Fin 4 → ℂ),
    (∀ k, curveRoots.proj (p k) ∈ ordinary 2 ∧ IsCoverLift (p k) (v k)) ∧
      ∀ c : Fin 3 → ℂ, (∀ k, ∑ l, c l / coverForm l (v k) ^ 2 = 0) → c = 0 := by
  have h1 : ∀ x : ℂ, poly 2 false x ≠ 0 → ∃ p v, (curveRoots.proj p ∈ ordinary 2 ∧
      IsCoverLift p v) ∧ ∀ c : Fin 3 → ℂ, ∑ l, c l / coverForm l v ^ 2 = 0 →
        c 0 * (curveFactor x 1 1 * curveFactor x 1 2) +
          c 1 * (curveFactor x 1 2 * curveFactor x 1 0) +
            c 2 * (curveFactor x 1 0 * curveFactor x 1 1) = 0 := fun x hx => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (poly 2 false x) two_pos
    obtain ⟨r, -, hr, hrc⟩ := exists_point (g := 2) (k := false) (c := (x, y)) hy
    obtain ⟨p, rfl⟩ := surjective_proj_curveRoots r
    obtain ⟨v, hv⟩ := IsCoverLift.exists_eq p
    have hy0 : y ≠ 0 := fun h0 => hx (by rw [← hy, h0, zero_pow two_ne_zero])
    refine ⟨p, v, ⟨⟨hr, by rw [hrc]; exact hy0⟩, hv⟩, fun c h2 => ?_⟩
    have h4 : ∏ m, curveFactor x 1 m ≠ 0 := (prod_curveFactor x 1).trans_ne hx
    rw [Fin.prod_univ_four, mul_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff] at h4
    obtain ⟨⟨⟨e0, e1⟩, e2⟩, e3⟩ := h4
    simp only [Fin.sum_univ_three, (hv.1.exists_ne_zero hr).2, hrc, Fin.castSucc_zero,
      Fin.castSucc_one, Fin.reduceCastSucc] at h2
    field_simp at h2
    linear_combination h2
  have f0 : ∀ x, curveFactor x 1 0 = 21 * (x + 1) := fun _ => rfl
  have f1 : ∀ x, curveFactor x 1 1 = 5 * x + 3 * 1 := fun _ => rfl
  have f2 : ∀ x, curveFactor x 1 2 = -(26 * x + 24 * 1) := fun _ => rfl
  have f3 : ∀ x, curveFactor x 1 3 =
      (x - 1) * (5 * x - 3 * 1) * (13 * x - 12 * 1) / 177450 := fun _ => rfl
  have h2 : ∀ x, poly 2 false x = ∏ m, curveFactor x 1 m := fun x => (prod_curveFactor x 1).symm
  simp only [h2, Fin.prod_univ_four, f0, f1, f2, f3] at h1
  choose p v hp hv using fun k : Fin 3 => h1 (![0, 2, 3] k) (by fin_cases k <;> norm_num)
  refine ⟨p, v, hp, fun c hc => ?_⟩
  have h3 := hv 0 c (hc 0)
  have h4 := hv 1 c (hc 1)
  have h5 := hv 2 c (hc 2)
  simp only [Matrix.cons_val] at h3 h4 h5
  have e0 : c 0 = 0 := by linear_combination -h3 / 2 + h4 / 2 - h5 / 4
  have e1 : c 1 = 0 := by linear_combination -13 / 588 * h3 + 3 / 196 * h4 - 13 / 1764 * h5
  have e2 : c 2 = 0 := by linear_combination -323 / 441 * h3 + 34 / 49 * h4 - 152 / 441 * h5
  funext l
  fin_cases l
  exacts [e0, e1, e2]

variable {n : Fin 3 → curveRoots.Cover → ℝ}
  {u : Fin 3 → (r : curveRoots.Cover) → TangentSpace 𝓘(ℝ, ℂ) r} {W : curveRoots.Cover → FormSpace}

/-- **The components of harmonic forms** are the real parts of multiples of the three forms. -/
theorem exists_quaternionPart_eq (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hJ : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (ht : IsTwist u pairTwist)
    (hW : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, FormSpace) ∞ W)
    (hg : ∀ (g : Fin 2 → ℤˣ) r, W (g • r) = twistForm pairTwist g (W r))
    (hW0 : ∀ r, W r 0 = 0 ∧ ∑ i, n i r • W r i.succ = 0) {z : ℂ}
    (hD : ∀ r, deformationAdjointAt (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn) 0
      (fun x : ℂ × curveRoots.Cover => W x.2) (z, r) = 0) :
    ∃ c : Fin 3 → ℂ, ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ v, IsCoverLift p v → ∀ l m,
      quaternionPart l (W p (Fin.succ m)) =
        (c l / coverForm l v * frameDeriv u m coverCoord p).re := by
  have : IsManifold 𝓘(ℂ) ω curveRoots.Cover :=
    RootData.isLocalHomeomorph_proj.isManifold_pullbackChartedSpace 𝓘(ℂ) ω
  have : CompactSpace curveRoots.Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := curveRoots) isCompact_univ⟩
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := curveRoots.Cover)
  have hφ : ∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) z) := fun z => by
    rw [mfderiv_id]
    exact Function.injective_id
  have hJ' : ∀ r, IsQuarterTurn (fun i => 1 * n i r) fun i => u i r := by simpa only [one_mul]
  have h1 := fun l => (isRealPart_of_deformationAdjointAt contMDiff_id hφ isLocalFrameOn_planeFrame
    hn hJ' hψ hψ' (structureFunction_planeFrame 0 1) hW (fun r => (hW0 r).1) (fun r => (hW0 r).2) z
      hD (quaternionPart l)).exists_eq (l := l) hn.exists_eq ht
        fun g p m => by rw [hg, twistForm_apply, quaternionPart_pairTwist]
  choose c hc using h1
  exact ⟨c, fun p hp v hv l => hc l p hp v hv⟩

/-- Forms are determined by their components at the ordinary points. -/
theorem eq_zero_of_quaternionPart_eq_zero (hW : Continuous W) (hWi : ∀ r, W r ∈ imaginaryForms)
    (hW0 : ∀ r, W r 0 = 0) (h : ∀ p, curveRoots.proj p ∈ ordinary 2 → ∀ l m,
      quaternionPart l (W p (Fin.succ m)) = 0) : W = 0 := by
  refine Continuous.ext_on ((dense_ordinary 2).preimage (f := curveRoots.proj)
    RootData.isLocalHomeomorph_proj.isOpenMap) hW continuous_const fun p hp => ?_
  ext i : 1
  refine Fin.cases (hW0 p) (fun m => ?_) i
  have h1 := inner_eq_sum_quaternionPart (w := W p m.succ) (hWi p m.succ)
  simpa [h p hp] using h1

end FurtherProofs.PropertyP

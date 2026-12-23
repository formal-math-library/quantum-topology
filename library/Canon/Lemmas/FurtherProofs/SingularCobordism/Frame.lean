/-
Orthonormal frames of orbifold metrics on ℝ × S³.
-/
import Canon.Lemmas.InstantonFloer.OrthogonalStructure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OfGram
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Orthonormal
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic
import Canon.Lemmas.FurtherProofs.SingularCobordism.ConeMetric

/-!
# The orthonormal frame of an orbifold metric along a surface

Off the surface an orbifold metric on `ℝ × S³` is a Riemannian metric.  The frame
`(∂/∂t, e₁, e₂, e₃)` is turned to an orthonormal one: the first vector is divided by its length, and
the projections of the others off it are turned by the square root of the inverse of their Gram
matrix.  Where the metric is a product this is the product of the frames.

## Main definitions

* `FurtherProofs.Orbifold.IsCobordismFrame`: orthonormal frames for a metric on `ℝ × S³`.
* `FurtherProofs.Orbifold.orthonormalMatrix`: the matrix of the frame.

## Main results

* `FurtherProofs.Orbifold.orthonormalMatrix_productGram`: the frame of a product.
* `SingularInstanton.IsOrbifoldMetricAlong.isCobordismFrame`: the frame of an orbifold metric.
-/

open scoped ContDiff Quaternion Matrix MatrixOrder Topology
open Set SingularInstanton Filter

noncomputable section

namespace FurtherProofs.Orbifold

/-- The matrices `R` turn the frame `(∂/∂t, e₁, e₂, e₃)` over the open part `{(t, x) | x ∈ W t}` of
`ℝ × S³` to an orthonormal frame for the metric with the Gram matrices `G`, whose first vector is a
multiple of `∂/∂t`. -/
structure IsCobordismFrame (W : ℝ → Set ℍ[ℝ]) (G R : Gram4) : Prop where
  isSmoothOver (μ ν : Fin 4) : InstantonKnot.IsSmoothOver W fun t x => R t x μ ν
  mul_mul_transpose {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → R t x * G t x * (R t x)ᵀ = 1
  det_pos {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → 0 < (R t x).det
  apply_zero_succ {t : ℝ} {x : ℍ[ℝ]} (a : Fin 3) : x ∈ W t → R t x 0 a.succ = 0

/-- The matrix which turns a frame with the Gram matrix `g` to an orthonormal one whose first vector
is a multiple of that of the frame. -/
def orthonormalMatrix (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    CFC.sqrt (Matrix.of fun i j => g i.succ j.succ - g i.succ 0 * g 0 j.succ / g 0 0)⁻¹
  Matrix.of (Fin.cons (Fin.cons (√(g 0 0))⁻¹ 0)
    fun i => Fin.cons (-(∑ j, S i j * g j.succ 0) / g 0 0) (S i))

/-- Products of the line and a three-manifold. -/
theorem orthonormalMatrix_productGram (g : Matrix (Fin 3) (Fin 3) ℝ) :
    orthonormalMatrix (productGram g) = productGram (CFC.sqrt g⁻¹) := by
  have h1 : (Matrix.of fun i j : Fin 3 => productGram g i.succ j.succ -
      productGram g i.succ 0 * productGram g 0 j.succ / productGram g 0 0) = g := by
    ext i j
    simp [productGram]
  ext i j
  rw [orthonormalMatrix, h1]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [productGram]

section

variable {g : Matrix (Fin 4) (Fin 4) ℝ}

/-- The Gram matrix of the projections of the last three vectors of a frame off the first. -/
private def projected (g : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => g i.succ j.succ - g i.succ 0 * g 0 j.succ / g 0 0

private theorem apply_comm (hg : g.PosDef) (i j : Fin 4) : g i j = g j i := by
  simpa using hg.isHermitian.apply j i

private theorem posDef_projected (hg : g.PosDef) : (projected g).PosDef := by
  have h0 : g 0 0 ≠ 0 := (hg.diag_pos (i := 0)).ne'
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i j => ?_) fun c hc => ?_
  · simp [projected, apply_comm hg j.succ i.succ, apply_comm hg j.succ 0, apply_comm hg 0 i.succ,
      mul_comm]
  · have h1 : (Fin.cons (-(∑ j, g 0 j.succ * c j) / g 0 0) c : Fin 4 → ℝ) ≠ 0 := fun h =>
      hc (funext fun i => congrFun h i.succ)
    refine (hg.dotProduct_mulVec_pos h1).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, star_trivial, Fin.sum_univ_succ (n := 3), Fin.cons_zero,
      Fin.cons_succ, projected, Matrix.of_apply, Fin.sum_univ_three, apply_comm hg (Fin.succ _) 0]
    field_simp
    ring

/-- The rows are orthonormal. -/
theorem orthonormalMatrix_mul_mul_transpose (hg : g.PosDef) :
    orthonormalMatrix g * g * (orthonormalMatrix g)ᵀ = 1 := by
  have h0 : 0 < g 0 0 := hg.diag_pos
  have h1 := InstantonKnot.sqrt_inv_mul_mul_transpose (posDef_projected hg)
  set S := CFC.sqrt (projected g)⁻¹ with hS
  set R := orthonormalMatrix g
  have h2 (i : Fin 3) : R i.succ 0 = -(∑ j, S i j * g j.succ 0) / g 0 0 := rfl
  have h3 (i j : Fin 3) : R i.succ j.succ = S i j := rfl
  have h4 : R 0 0 = (√(g 0 0))⁻¹ := rfl
  have h5 (i : Fin 3) : R 0 i.succ = 0 := rfl
  have h6 (ν : Fin 4) : (R * g) 0 ν = (√(g 0 0))⁻¹ * g 0 ν := by
    simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), h4, h5]
  have h7 (i : Fin 3) : (R * g) i.succ 0 = 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [h2, h3]
    field_simp
    ring
  have h8 (i j : Fin 3) : (R * g) i.succ j.succ = (S * projected g) i j := by
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
    simp only [h2, h3, projected, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [Fin.sum_univ_three]
    ring
  ext μ ν
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
    simp only [Matrix.transpose_apply, h2, h3, h4, h5, h6, h7, h8]
  · simp only [mul_zero, Finset.sum_const_zero, add_zero, Matrix.one_apply_eq]
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne']
  · rw [Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
    simp only [apply_comm hg 0 (Fin.succ _), Fin.sum_univ_three]
    field_simp
    ring
  · rw [Matrix.one_apply_ne (Fin.succ_ne_zero i)]
    simp
  · have h9 := congrFun (congrFun h1 i) j
    rw [Matrix.mul_apply] at h9
    rw [zero_mul, zero_add]
    refine h9.trans ?_
    simp [Matrix.one_apply]

/-- The frames have the same orientation. -/
theorem det_orthonormalMatrix_pos (hg : g.PosDef) : 0 < (orthonormalMatrix g).det := by
  have h1 : 0 < (CFC.sqrt (projected g)⁻¹).det :=
    (InstantonKnot.posDef_sqrt (posDef_projected hg).inv).det_pos
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have h2 (i : Fin 3) : orthonormalMatrix g 0 i.succ = 0 := rfl
  have h3 : orthonormalMatrix g 0 0 = (√(g 0 0))⁻¹ := rfl
  have h4 : (orthonormalMatrix g).submatrix Fin.succ (Fin.succAbove 0) =
    CFC.sqrt (projected g)⁻¹ := rfl
  simp only [h2, h3, h4]
  simp only [Fin.val_zero, pow_zero, one_mul, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hg.diag_pos)) h1

/-- The orthonormal frame depends smoothly on the metric. -/
theorem contDiffOn_orthonormalMatrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {A : E → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => A x μ ν) s) (hpos : ∀ x ∈ s, (A x).PosDef) (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => orthonormalMatrix (A x) μ ν) s := by
  have h0 : ∀ x ∈ s, 0 < A x 0 0 := fun x hx => (hpos x hx).diag_pos
  have h1 (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => projected (A x) i j) s :=
    (hA _ _).sub (((hA _ _).mul (hA _ _)).div (hA 0 0) fun x hx => (h0 x hx).ne')
  have h2 (i j : Fin 3) : ContDiffOn ℝ ∞ (fun x => CFC.sqrt (projected (A x))⁻¹ i j) s :=
    (InstantonKnot.contMDiffOn_sqrt (Manifold.contMDiffOn_matrix_inv
      (fun i j => (h1 i j).contMDiffOn) fun x hx => (posDef_projected (hpos x hx)).det_pos.ne')
      (fun x hx => (posDef_projected (hpos x hx)).inv) i j).contDiffOn
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact ((hA 0 0).sqrt fun x hx => (h0 x hx).ne').inv fun x hx => (Real.sqrt_pos.2 (h0 x hx)).ne'
  · exact contDiffOn_const
  · exact ((ContDiffOn.sum fun j _ => (h2 i j).mul (hA _ _)).neg).div (hA 0 0) fun x hx =>
      (h0 x hx).ne'
  · exact h2 i j

end

variable {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4}

/-- Off the surface the metric is smooth. -/
theorem _root_.SingularInstanton.IsOrbifoldMetricAlong.isSmoothOver (h : IsOrbifoldMetricAlong S G)
    (μ ν : Fin 4) : InstantonKnot.IsSmoothOver (sliceComplement S P) fun t x => G t x μ ν := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  set r : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] := fun z => (z.1, ‖z.2‖⁻¹ • z.2)
  have hy1 : ‖(r y).2‖ = 1 := hy.1
  have hy0 : y.2 ≠ 0 := fun h0 => by simp [r, h0] at hy1
  obtain ⟨U, ζ, Q, hU, hζ, hQ, -, h3, -⟩ := h.2 (r y).1 (r y).2 hy1
  have hr {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) : ContDiffAt ℝ ∞ r z :=
    contDiffAt_fst.prodMk ((contDiffAt_inv_norm_smul hz).comp z contDiffAt_snd)
  have hne {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) : ∀ᶠ z : ℝ × ℍ[ℝ] in 𝓝 z, z.2 ≠ 0 :=
    (isOpen_ne.preimage continuous_snd).mem_nhds hz
  have hrU {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) (hzU : r z ∈ U) : ∀ᶠ z in 𝓝 z, r z ∈ U :=
    (hr hz).continuousAt.preimage_mem_nhds (hζ.1.mem_nhds hzU)
  set Z : ℝ × ℍ[ℝ] → ℂ := fun q => ζ q.1 (‖q.2‖⁻¹ • q.2)
  have hZ {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) (hzU : r z ∈ U) : ContDiffAt ℝ ∞ Z z :=
    hζ.2.1.contDiffAt ((hne hz).and (hrU hz hzU))
  have hrr {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) : ‖(r z).2‖ = 1 := norm_smul_inv_norm hz
  have hZr {z : ℝ × ℍ[ℝ]} (hz : z.2 ≠ 0) (hzU : r z ∈ U) : ContDiffAt ℝ ∞ Z (r z) := by
    refine hZ (fun h0 => ?_) ?_
    · simpa [h0] using hrr hz
    · have h1 : r (r z) = r z := Prod.ext rfl (by simp [r, hrr hz])
      rwa [h1]
  have hZ0 : Z y ≠ 0 := fun h0 => hy.2.1 ((hζ.2.2.1 _ _ hy1 hU).1 h0)
  -- a root of the local equation
  obtain ⟨w₀, hw₀⟩ : ∃ w : ℂ, w ^ 2 = Z y := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  set w : ℝ × ℍ[ℝ] → ℂ := fun z => w₀ * Complex.exp (Complex.log (Z z / Z y) / 2) with hw
  have hws : ContDiffAt ℝ ∞ w y := by
    have h1 : Z y / Z y ∈ Complex.slitPlane := by simp [hZ0]
    have h2 : ContDiffAt ℝ ∞ (fun z => Complex.log (Z z / Z y)) y :=
      ((Complex.contDiffAt_log h1).restrict_scalars ℝ).comp (f := fun z => Z z / Z y) y
        ((hZ hy0 hU).div_const _)
    exact contDiffAt_const.mul (h2.div_const _).cexp
  have hw0 (z : ℝ × ℍ[ℝ]) : w z ≠ 0 := mul_ne_zero
    (fun e => hZ0 (by rw [← hw₀, e, zero_pow two_ne_zero])) (Complex.exp_ne_zero _)
  have hw2 : ∀ᶠ z in 𝓝 y, w z ^ 2 = Z z := by
    filter_upwards [(hZ hy0 hU).continuousAt.eventually_ne hZ0] with z hz
    rw [hw, mul_pow, hw₀, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ (two_ne_zero' ℂ), Complex.exp_log (div_ne_zero hz hZ0),
      mul_div_cancel₀ _ hZ0]
  have h4 (c : Fin 4 → ℝ) : ContDiffAt ℝ ∞
      (fun z => ∑ μ, ∑ ν, G (r z).1 (r z).2 μ ν * c μ * c ν) y := by
    have h5 : ContDiffAt ℝ ∞ (fun z => ∑ a : Fin 3, c a.succ • ((r z).2 * imUnit a)) y :=
      ContDiffAt.sum fun a _ => ((hr hy0).snd.mul contDiffAt_const).const_smul _
    have h6 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ Z (r z)
        (c 0, ∑ a : Fin 3, c a.succ • ((r z).2 * imUnit a))) y :=
      (((hZr hy0 hU).fderiv_right le_rfl).comp y (hr hy0)).clm_apply (contDiffAt_const.prodMk h5)
    have h7 : ContDiffAt ℝ ∞ (fun z => Q (((r z).1, (r z).2, w z), liftVector (r z).2 c
        (fderiv ℝ Z (r z) (c 0, ∑ a : Fin 3, c a.succ • ((r z).2 * imUnit a)) / (2 * w z)))) y := by
      simp only [div_eq_mul_inv]
      exact hQ.contDiffAt.comp y (((hr hy0).fst.prodMk ((hr hy0).snd.prodMk hws)).prodMk
        (contDiffAt_const.prodMk (h5.prodMk
          (h6.mul ((contDiffAt_const.mul hws).inv (mul_ne_zero two_ne_zero (hw0 y)))))))
    refine h7.congr_of_eventuallyEq ?_
    filter_upwards [hne hy0, hrU hy0 hU, hw2] with z h8 h9 h10
    rw [fderiv_radial (hrr h8) ((hZr h8 h9).differentiableAt (by simp)) c]
    exact h3 _ _ _ ⟨hrr h8, h9, h10⟩ (hw0 z) c
  refine ((((h4 (Pi.single μ 1 + Pi.single ν 1)).sub (h4 (Pi.single μ 1))).sub
    (h4 (Pi.single ν 1))).div_const 2).congr_of_eventuallyEq ?_
  filter_upwards [hne hy0, hrU hy0 hU, hw2] with z h5 h6 h7
  have h8 := (h.1 (r z).1 (r z).2 (hrr h5) fun h9 => hw0 z ?_).apply μ ν
  · change G (r z).1 (r z).2 μ ν = _
    simp only [Pi.add_apply, Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [h8]
    ring
  · exact pow_eq_zero_iff two_ne_zero |>.1 (h7.trans ((hζ.2.2.1 _ _ (hrr h5) h6).2 h9))

/-- **The orthonormal frame** of an orbifold metric along a surface. -/
theorem _root_.SingularInstanton.IsOrbifoldMetricAlong.isCobordismFrame
    (h : IsOrbifoldMetricAlong S G) :
    IsCobordismFrame (sliceComplement S P) G fun t x => orthonormalMatrix (G t x) := by
  have h1 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ sliceComplement S P t) := h.posDef hx.1 hx.2.1
  refine ⟨fun μ ν => ?_, fun hx => orthonormalMatrix_mul_mul_transpose (h1 hx),
    fun hx => det_orthonormalMatrix_pos (h1 hx), fun a _ => rfl⟩
  exact contDiffOn_orthonormalMatrix h.isSmoothOver (fun q hq => h1 hq) μ ν

end FurtherProofs.Orbifold

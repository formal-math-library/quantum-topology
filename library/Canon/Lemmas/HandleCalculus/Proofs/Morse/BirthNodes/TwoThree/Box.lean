/-
The box at the lower of the two new zeros of a birth of indices two and three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.ModelField
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Box
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ChartCurve

/-!
# The box at a new zero of index two

With `w = (p₀ - 1) / (p₀ + 1)` the linearisable field of a birth of the indices two and three is
`w' = w`, `(p₁, p₂)' = -(p₁, p₂)`, `p₃' = p₃` near the point `(1, 0)`, so this point has an explicit
box in the chart of the birth.

## Main definitions

* `HandleCalculus.BirthModel.saddlePoint`: the box in the model.

## Main results

* `HandleCalculus.Cerf.isFlowBox_saddlePoint`: it is a box of every flow which reads as the model
  field in the chart.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace BirthModel

/-- The first coordinate of a point of the box. -/
def saddleAxis (y : ℝ) : ℝ := (8 + y) / (8 - y)

/-- The box at the point `(1, 0)` in the model of a birth of the indices two and three. -/
def saddlePoint (q : ℂ × ℂ) : Space 3 := !₂[saddleAxis q.2.re, q.1.re, q.1.im, q.2.im / 8]

/-- The coordinates of a point of the box. -/
def saddleCoord (p : Space 3) : ℂ × ℂ := (⟨p 1, p 2⟩, ⟨8 * (p 0 - 1) / (p 0 + 1), 8 * p 3⟩)

theorem transSq_three (p : Space 3) : transSq p = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  simp [transSq, Fin.sum_univ_three]

theorem transForm_two (p : Space 3) :
    transForm (morseSign 2) p = -p 1 ^ 2 - p 2 ^ 2 + p 3 ^ 2 := by
  simp [transForm, Fin.sum_univ_three, morseSign]
  ring!

theorem saddleAxis_mem {y : ℝ} (hy : |y| < 2) : saddleAxis y ∈ Ioo (3 / 5 : ℝ) (5 / 3) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have : (0 : ℝ) < 8 - y := by linarith
  exact ⟨by rw [saddleAxis, lt_div_iff₀ this]; linarith,
    by rw [saddleAxis, div_lt_iff₀ this]; linarith⟩

theorem re_im_lt_of_mem_boxDomain {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    |q.2.re| < 2 ∧ |q.2.im| < 2 :=
  ⟨(Complex.abs_re_le_norm _).trans_lt hq.2, (Complex.abs_im_le_norm _).trans_lt hq.2⟩

theorem norm_saddlePoint_le {q : ℂ × ℂ} (hq : q ∈ boxDomain) : ‖saddlePoint q‖ ≤ 3 := by
  obtain ⟨h1, h2⟩ := re_im_lt_of_mem_boxDomain hq
  have hu := saddleAxis_mem h1
  have hz : q.1.re ^ 2 + q.1.im ^ 2 ≤ 4 := by
    have := Complex.sq_norm q.1
    rw [Complex.normSq_apply] at this
    nlinarith [hq.1, norm_nonneg q.1]
  have h3 : q.2.im ^ 2 ≤ 4 := by nlinarith [abs_lt.1 h2]
  have h := norm_sq_eq (saddlePoint q)
  rw [transSq_three] at h
  simp [saddlePoint] at h ⊢
  nlinarith [hu.1, hu.2, norm_nonneg !₂[saddleAxis q.2.re, q.1.re, q.1.im, q.2.im / 8]]

theorem saddleCoord_saddlePoint {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    saddleCoord (saddlePoint q) = q := by
  obtain ⟨h1, -⟩ := re_im_lt_of_mem_boxDomain hq
  have h8 : (8 : ℝ) - q.2.re ≠ 0 := by linarith [(abs_lt.1 h1).2]
  refine Prod.ext rfl (Complex.ext ?_ ?_)
  · simp [saddleCoord, saddlePoint, saddleAxis]
    field_simp
    ring
  · simp [saddleCoord, saddlePoint]
    ring

theorem contDiffAt_saddlePoint {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    ContDiffAt ℝ ∞ saddlePoint q := by
  obtain ⟨h1, -⟩ := re_im_lt_of_mem_boxDomain hq
  have h8 : (8 : ℝ) - q.2.re ≠ 0 := by linarith [(abs_lt.1 h1).2]
  have hre := Complex.reCLM.contDiff (n := ∞)
  have him := Complex.imCLM.contDiff (n := ∞)
  have hy : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => q.2.re) q := (hre.comp contDiff_snd).contDiffAt
  refine contDiffAt_piLp' 2 fun i => ?_
  fin_cases i
  · exact (contDiffAt_const.add hy).div (contDiffAt_const.sub hy) h8
  · exact (hre.comp contDiff_fst).contDiffAt
  · exact (him.comp contDiff_fst).contDiffAt
  · exact ((him.comp contDiff_snd).div_const 8).contDiffAt

theorem differentiableAt_saddleCoord {p : Space 3} (hp : p 0 + 1 ≠ 0) :
    DifferentiableAt ℝ saddleCoord p := by
  have h : ∀ i, DifferentiableAt ℝ (fun p : Space 3 => p i) p := fun i =>
    (EuclideanSpace.proj i : Space 3 →L[ℝ] ℝ).differentiableAt
  have hm : ∀ {a b : Space 3 → ℝ}, DifferentiableAt ℝ a p → DifferentiableAt ℝ b p →
      DifferentiableAt ℝ (fun p => (⟨a p, b p⟩ : ℂ)) p := fun ha hb =>
    Complex.equivRealProdCLM.symm.differentiableAt.comp p (ha.prodMk hb)
  exact (hm (h 1) (h 2)).prodMk (hm
    ((((h 0).sub_const 1).const_mul 8).mul (((h 0).add_const 1).inv hp)) ((h 3).const_mul 8))

theorem bijective_fderiv_saddlePoint {q : ℂ × ℂ} (hq : q ∈ boxDomain) :
    Bijective (fderiv ℝ saddlePoint q) := by
  obtain ⟨h1, -⟩ := re_im_lt_of_mem_boxDomain hq
  have hd := (contDiffAt_saddlePoint hq).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ saddleCoord (saddlePoint q) :=
    differentiableAt_saddleCoord (by
      show saddleAxis q.2.re + 1 ≠ 0
      linarith [(saddleAxis_mem h1).1])
  have hev : saddleCoord ∘ saddlePoint =ᶠ[𝓝 q] id :=
    eventuallyEq_of_mem (isOpen_boxDomain.mem_nhds hq) fun x hx => saddleCoord_saddlePoint hx
  have hinj : Injective (fderiv ℝ saddlePoint q) := by
    have e := (hev.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_comp q hc hd, fderiv_id] at e
    exact fun a b hab => (DFunLike.congr_fun e a).symm.trans
      ((congrArg (fderiv ℝ saddleCoord (saddlePoint q)) hab).trans (DFunLike.congr_fun e b))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ saddlePoint q).toLinearMap)
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

/-- A curve in the model is differentiated coordinate by coordinate. -/
theorem hasDerivAt_coord {n : ℕ} {f : ℝ → Space n} {v : Space n} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun u => f u i) (v i) t) : HasDerivAt f v t :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt t (hasDerivAt_pi.2 h)

theorem axisField_two (p : Space 3) :
    axisField (morseSign 2) p = !₂[(p 0 ^ 2 - 1) / 2, -p 1, -p 2, p 3] := by
  have h := axisField_apply_succ (morseSign 2) p
  ext i
  fin_cases i
  · simp
  · exact (h 0).trans (by simp [morseSign])
  · exact (h 1).trans (by simp [morseSign])
  · exact (h 2).trans (by simp [morseSign])

theorem hasDerivAt_saddlePoint {q : ℂ × ℂ} {t : ℝ} (h : boxFlow t q ∈ boxDomain) :
    HasDerivAt (fun u => saddlePoint (boxFlow u q))
      (axisField (morseSign 2) (saddlePoint (boxFlow t q))) t := by
  obtain ⟨h1, -⟩ := re_im_lt_of_mem_boxDomain h
  simp only [boxFlow_apply, Complex.smul_re, smul_eq_mul] at h1
  have h8 : 8 - Real.exp t * q.2.re ≠ 0 := by linarith [(abs_lt.1 h1).2]
  have hn : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t :=
    ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  have he := Real.hasDerivAt_exp t
  refine hasDerivAt_coord fun i => ?_
  fin_cases i
  · simp [saddlePoint, saddleAxis, axisField_two, Complex.smul_re, -Complex.real_smul]
    refine (((he.mul_const q.2.re).const_add 8).div ((he.mul_const q.2.re).const_sub 8)
      h8).congr_deriv ?_
    field_simp
    ring
  · simp [saddlePoint, axisField_two, Complex.smul_re, -Complex.real_smul]
    exact (hn.mul_const q.1.re).congr_deriv (by ring)
  · simp [saddlePoint, axisField_two, Complex.smul_im, -Complex.real_smul]
    exact (hn.mul_const q.1.im).congr_deriv (by ring)
  · simp [saddlePoint, axisField_two, Complex.smul_im, -Complex.real_smul]
    exact ((he.mul_const q.2.im).div_const 8).congr_deriv (by ring)

theorem saddlePoint_zero : saddlePoint 0 = axisPoint 3 1 := by
  ext i
  fin_cases i <;> simp [saddlePoint, saddleAxis, axisPoint]

end BirthModel

namespace Cerf

open BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {Y : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}

/-- The box of the model is a box of a flow whose field reads as the model field in the chart. -/
theorem isFlowBox_saddlePoint [T2Space M] (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (ht : closedBall 0 128 ⊆ ψ.target)
    (hY : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ Y) (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 2) (ψ x)) :
    IsFlowBox φ (fun q => ψ.symm (saddlePoint q)) := by
  have hmem : ∀ q ∈ boxDomain, saddlePoint q ∈ ψ.target := fun q hq =>
    ht (mem_closedBall_zero_iff.2 ((norm_saddlePoint_le hq).trans (by norm_num)))
  refine ⟨fun q hq => ?_, fun q hq q' hq' e => ?_, fun q hq t htq => ?_⟩
  · refine IsLocalDiffeomorphAt.comp (K := 𝓡 4) (P := M) (g := ψ.symm) ?_
      (hg := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (hmem q hq))
    refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_boxDomain (fun x hx =>
      ((contDiffAt_saddlePoint hx).contMDiffAt).contMDiffWithinAt) hq ?_
    rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_saddlePoint hq
  · rw [← saddleCoord_saddlePoint hq, ← saddleCoord_saddlePoint hq',
      ψ.symm.injOn (hmem q hq) (hmem q' hq') e]
  · set J : Set ℝ := {u | boxFlow u q ∈ boxDomain}
    have hJo : IsOpen J := isOpen_boxDomain.preimage (by simp only [boxFlow_apply]; fun_prop)
    have hJc : OrdConnected J := ordConnected_iff.2 fun a ha b hb _ u hu => by
      simp only [J, mem_ofPred_eq, boxFlow_apply, boxDomain, norm_smul, Real.norm_eq_abs,
        Real.abs_exp] at ha hb ⊢
      exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hu.1))
          (norm_nonneg _)).trans_lt ha.1,
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hu.2) (norm_nonneg _)).trans_lt hb.2⟩
    have h0 : (0 : ℝ) ∈ J := by simpa [J] using hq
    obtain ⟨ε, hε, hε'⟩ := Metric.isOpen_iff.1 hJo _
      (show min 0 t ∈ J by rcases min_choice 0 t with e | e <;> rw [e]; exacts [h0, htq])
    obtain ⟨δ, hδ, hδ'⟩ := Metric.isOpen_iff.1 hJo _
      (show max 0 t ∈ J by rcases max_choice 0 t with e | e <;> rw [e]; exacts [h0, htq])
    have hsub : Ioo (min 0 t - ε / 2) (max 0 t + δ / 2) ⊆ J := fun u hu =>
      hJc.out (hε' (show min 0 t - ε / 2 ∈ ball (min 0 t) ε by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
        (hδ' (show max 0 t + δ / 2 ∈ ball (max 0 t) δ by
          rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) ⟨hu.1.le, hu.2.le⟩
    have hcurve := MorseDynamics.isMIntegralCurveOn_symm_comp hψ (X := Y)
      (W := axisField (morseSign 2)) (c := fun u => saddlePoint (boxFlow u q))
      (s := Ioo (min 0 t - ε / 2) (max 0 t + δ / 2))
      (fun u hu => hmem _ (hsub hu)) (fun u hu => by
        have hn := norm_saddlePoint_le (hsub hu)
        rw [hread _ (ψ.map_target (hmem _ (hsub hu)))
          (by rw [ψ.right_inv (hmem _ (hsub hu))]; linarith), ψ.right_inv (hmem _ (hsub hu)),
          flowField_eq_axisField (morseSign_sq 2) (by linarith)])
      (fun u hu => (hasDerivAt_saddlePoint (hsub hu)).hasDerivWithinAt)
    have h0' : (0 : ℝ) ∈ Ioo (min 0 t - ε / 2) (max 0 t + δ / 2) :=
      ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (I := 𝓡 4) h0'
      (hY.of_le (by simp)) ((hφ.isIntegralCurve _).isMIntegralCurveOn _) hcurve
      (by simp [hφ.map_zero])
      (show t ∈ Ioo (min 0 t - ε / 2) (max 0 t + δ / 2) from
        ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩)

end Cerf

end HandleCalculus

end

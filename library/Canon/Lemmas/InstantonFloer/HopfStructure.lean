/-
An orbifold almost complex structure on the cylinder over the Hopf link of two great circles.
-/
import Canon.InstantonFloer.Cobordism
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.InstantonFloer.HopfField
import Canon.Lemmas.InstantonFloer.HopfFn
import Canon.Lemmas.InstantonFloer.OrbifoldLipschitz
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# An almost complex structure on the cylinder over the Hopf link

On `ℝ × S³` with the product of the line and the cone metric of `ζ = z₁ z₂`, the structure
`SingularInstanton.hopfJ` carries `∂/∂t` to the field `e₁`, which has length one and is tangent
to the two great circles, and turns the orthogonal plane of `e₂` and `e₃` by a right angle.  In
the frame it is a rational expression in the coordinates and `√D`, where
`D = k² + k (|a|² + |b|²) + det(a, b)²` for `k = 4 |ζ|`, `a = e₂(ζ)`, `b = e₃(ζ)`, a positive
function on the sphere, and its lift to the double cover `w² = ζ`, where `k = 4 |w|²`, is smooth.

## Main definitions

* `SingularInstanton.hopfJ`: the structure.

## Main results

* `SingularInstanton.isOrbifoldLipschitz_hopfJ`, `SingularInstanton.hopfJ_mul_self`,
  `SingularInstanton.isPositive_hopfJ`, `SingularInstanton.contDiffOn_hopfJ`,
  `SingularInstanton.hopfJ_transpose_mul`, `SingularInstanton.applyMatrix_hopfJ`.
-/

open scoped Quaternion ContDiff ComplexConjugate RealInnerProductSpace
open Metric

noncomputable section

namespace SingularInstanton

/-- The derivative `z₁² - z₂²` of `z₁ z₂` along `e₂`. -/
def hopfA (x : ℍ[ℝ]) : ℂ := coordOne x ^ 2 - coordTwo x ^ 2

/-- The derivative `i (z₁² + z₂²)` of `z₁ z₂` along `e₃`. -/
def hopfB (x : ℍ[ℝ]) : ℂ := Complex.I * (coordOne x ^ 2 + coordTwo x ^ 2)

/-- The number `k = 4 |z₁ z₂|`. -/
def hopfK (x : ℍ[ℝ]) : ℝ := 4 * ‖hopfFn x‖

/-- The first entry `k + |a|²` of the quadratic form `k |u|² + |u₁ a + u₂ b|²`. -/
def hopfP (x : ℍ[ℝ]) : ℝ := hopfK x + Complex.normSq (hopfA x)

/-- The middle entry `Re(a b̄)` of the quadratic form. -/
def hopfQ (x : ℍ[ℝ]) : ℝ := (hopfA x).re * (hopfB x).re + (hopfA x).im * (hopfB x).im

/-- The last entry `k + |b|²` of the quadratic form. -/
def hopfR (x : ℍ[ℝ]) : ℝ := hopfK x + Complex.normSq (hopfB x)

/-- The determinant of the pair `a`, `b`. -/
def hopfDet (x : ℍ[ℝ]) : ℝ := (hopfA x).re * (hopfB x).im - (hopfB x).re * (hopfA x).im

/-- The square root of the determinant of the quadratic form. -/
def hopfRoot (x : ℍ[ℝ]) : ℝ :=
  Real.sqrt (hopfP x * hopfR x - hopfQ x * hopfQ x)

/-- The structure on the cylinder over the Hopf link, in the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def hopfJ : Gram4 := fun _ x =>
  Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0],
    ![0, 0, -(hopfQ x / hopfRoot x), -(hopfR x / hopfRoot x)],
    ![0, 0, hopfP x / hopfRoot x, hopfQ x / hopfRoot x]]

/-- The determinant of the quadratic form is `k² + k (|a|² + |b|²) + det(a, b)²`. -/
theorem hopfP_mul_hopfR_sub (x : ℍ[ℝ]) :
    hopfP x * hopfR x - hopfQ x * hopfQ x = hopfK x ^ 2 +
      hopfK x * (Complex.normSq (hopfA x) + Complex.normSq (hopfB x)) + hopfDet x ^ 2 := by
  simp only [hopfP, hopfQ, hopfR, hopfDet, Complex.normSq_apply]
  ring

/-- The determinant of the quadratic form is positive on the sphere. -/
theorem hopfP_mul_hopfR_sub_pos {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    0 < hopfP x * hopfR x - hopfQ x * hopfQ x := by
  rw [hopfP_mul_hopfR_sub]
  have hk : 0 ≤ hopfK x := by unfold hopfK; positivity
  have hn : 0 ≤ hopfK x * (Complex.normSq (hopfA x) + Complex.normSq (hopfB x)) :=
    mul_nonneg hk (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  by_cases h0 : hopfFn x = 0
  · have hd : hopfDet x ≠ 0 := by
      have h := im_frameDeriv_hopfFn x
      rw [frameDeriv_hopfFn_one, frameDeriv_hopfFn_two] at h
      have e : hopfDet x = -(hopfA x * conj (hopfB x)).im := by
        simp only [hopfDet, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have e' : (hopfA x * conj (hopfB x)).im =
          ‖coordTwo x‖ ^ 4 - ‖coordOne x‖ ^ 4 := h
      have hn' := norm_sq_eq_coord x
      rw [hx] at hn'
      rw [hopfFn, mul_eq_zero] at h0
      intro hd0
      rcases h0 with h1 | h1 <;> rw [h1, norm_zero] at e' hn' <;> nlinarith
    positivity
  · have : 0 < hopfK x := by unfold hopfK; positivity
    positivity

/-- The square root is positive on the sphere. -/
theorem hopfRoot_pos {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : 0 < hopfRoot x :=
  Real.sqrt_pos.2 (hopfP_mul_hopfR_sub_pos hx)

/-- The square of the square root. -/
theorem hopfRoot_sq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    hopfRoot x * hopfRoot x = hopfP x * hopfR x - hopfQ x * hopfQ x :=
  Real.mul_self_sqrt (hopfP_mul_hopfR_sub_pos hx).le

/-- The square of the structure is `-1`. -/
theorem hopfJ_mul_self (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    hopfJ t x * hopfJ t x = -1 := by
  have h0 := (hopfRoot_pos hx).ne'
  have h2 := hopfRoot_sq hx
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hopfJ, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;>
    first
    | ring1
    | linear_combination h2

/-- The structure induces the orientation of the frame. -/
theorem isPositive_hopfJ (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : IsPositive (hopfJ t x) := by
  intro w
  have h0 := hopfRoot_pos hx
  have hform : 0 ≤ hopfP x * w 2 ^ 2 + 2 * hopfQ x * w 2 * w 3 + hopfR x * w 3 ^ 2 := by
    have hk : 0 ≤ hopfK x := by unfold hopfK; positivity
    have e : hopfP x * w 2 ^ 2 + 2 * hopfQ x * w 2 * w 3 + hopfR x * w 3 ^ 2 =
        hopfK x * (w 2 ^ 2 + w 3 ^ 2) + (w 2 * (hopfA x).re + w 3 * (hopfB x).re) ^ 2 +
          (w 2 * (hopfA x).im + w 3 * (hopfB x).im) ^ 2 := by
      simp only [hopfP, hopfQ, hopfR, Complex.normSq_apply]
      ring
    rw [e]
    positivity
  have he : (Matrix.of ![Pi.single 0 1, (hopfJ t x).mulVec (Pi.single 0 1), w,
      (hopfJ t x).mulVec w]).det =
      (hopfP x * w 2 ^ 2 + 2 * hopfQ x * w 2 * w 3 + hopfR x * w 3 ^ 2) / hopfRoot x := by
    simp [hopfJ, Matrix.det_succ_row_zero, Fin.sum_univ_succ, dotProduct]
    field_simp
    ring
  rw [he]
  positivity

/-- The coordinate functions of the quadratic form are smooth off the two circles. -/
theorem contDiffOn_hopfJ {n : ℕ∞} (μ ν : Fin 4) :
    ContDiffOn ℝ n (fun p : ℝ × ℍ[ℝ] => hopfJ p.1 (‖p.2‖⁻¹ • p.2) μ ν)
      {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∉ greatHopf.linkCylinder} := by
  intro p hp
  obtain ⟨hp0, hpS⟩ := hp
  refine ContDiffAt.contDiffWithinAt ?_
  set y := ‖p.2‖⁻¹ • p.2 with hy
  have hy1 : ‖y‖ = 1 := norm_smul_inv_norm hp0
  have hF : hopfFn y ≠ 0 := fun h => hpS ((exists_eq_greatHopf_link_iff hy1).2 h)
  have hnorm : ContDiffAt ℝ n (fun q : ℝ × ℍ[ℝ] => ‖q.2‖⁻¹ • q.2) p :=
    ((contDiffAt_snd.norm ℝ hp0).inv (norm_ne_zero_iff.2 hp0)).smul contDiffAt_snd
  have h1 : ContDiff ℝ n coordOne := coordOne.contDiff
  have h2 : ContDiff ℝ n coordTwo := coordTwo.contDiff
  have hA : ContDiff ℝ n hopfA := (h1.pow 2).sub (h2.pow 2)
  have hB : ContDiff ℝ n hopfB := contDiff_const.mul ((h1.pow 2).add (h2.pow 2))
  have hre : ContDiff ℝ n Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ n Complex.im := Complex.imCLM.contDiff
  have hK : ContDiffAt ℝ n hopfK y :=
    contDiffAt_const.mul (((h1.mul h2).contDiffAt).norm ℝ hF)
  have hP : ContDiffAt ℝ n hopfP y := by
    refine hK.add ?_
    simp only [Complex.normSq_apply]
    exact (((hre.comp hA).mul (hre.comp hA)).add ((him.comp hA).mul (him.comp hA))).contDiffAt
  have hR : ContDiffAt ℝ n hopfR y := by
    refine hK.add ?_
    simp only [Complex.normSq_apply]
    exact (((hre.comp hB).mul (hre.comp hB)).add ((him.comp hB).mul (him.comp hB))).contDiffAt
  have hQ : ContDiffAt ℝ n hopfQ y :=
    (((hre.comp hA).mul (hre.comp hB)).add ((him.comp hA).mul (him.comp hB))).contDiffAt
  have hr : ContDiffAt ℝ n hopfRoot y :=
    ((hP.mul hR).sub (hQ.mul hQ)).sqrt (hopfP_mul_hopfR_sub_pos hy1).ne'
  have hr0 := (hopfRoot_pos hy1).ne'
  have key : ∀ f : ℍ[ℝ] → ℝ, ContDiffAt ℝ n f y →
      ContDiffAt ℝ n (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) p := fun f hf =>
    hf.comp p hnorm
  fin_cases μ <;> fin_cases ν <;> simp only [hopfJ] <;>
    first
    | exact contDiffAt_const
    | exact key _ ((hQ.div hr hr0).neg)
    | exact key _ ((hR.div hr hr0).neg)
    | exact key _ (hP.div hr hr0)
    | exact key _ (hQ.div hr hr0)

/-- The component of `v` along `x uₖ`. -/
def tangentComp (x : ℍ[ℝ]) (k : Fin 3) (v : ℍ[ℝ]) : ℝ := ⟪x * imUnit k, v⟫

/-- The components of a tangent vector at a unit quaternion. -/
theorem tangentComp_sum {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (c : Fin 3 → ℝ) (k : Fin 3) :
    tangentComp x k (∑ a, c a • (x * imUnit a)) = c k := by
  have hmul : ∀ p q : ℍ[ℝ], ⟪x * p, x * q⟫ = ⟪p, q⟫ := fun p q => by
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← mul_add]
    simp only [norm_mul, hx, one_mul]
  have hin : ∀ a, ⟪x * imUnit k, x * imUnit a⟫ = if a = k then 1 else 0 := by
    intro a
    rw [hmul, inner_eq_components]
    fin_cases k <;> fin_cases a <;> simp [imUnit]
  simp [tangentComp, inner_sum, inner_smul_right, hin, Finset.sum_ite_eq']

/-- The number `k = 4 |w|²` on the double cover `w² = z₁ z₂`: the pull back of `hopfK`, which
unlike it is smooth in all the coordinates. -/
def coverK (q : ℝ × ℍ[ℝ] × ℂ) : ℝ := 4 * Complex.normSq q.2.2

/-- The first entry of the quadratic form on the double cover. -/
def coverP (q : ℝ × ℍ[ℝ] × ℂ) : ℝ := coverK q + Complex.normSq (hopfA q.2.1)

/-- The last entry of the quadratic form on the double cover. -/
def coverR (q : ℝ × ℍ[ℝ] × ℂ) : ℝ := coverK q + Complex.normSq (hopfB q.2.1)

/-- The square root of the determinant of the quadratic form on the double cover. -/
def coverRoot (q : ℝ × ℍ[ℝ] × ℂ) : ℝ :=
  Real.sqrt (coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1)

/-- On the double cover `w² = z₁ z₂` the quadratic form is the pull back of that of the sphere. -/
theorem cover_eq {q : ℝ × ℍ[ℝ] × ℂ} (hw : q.2.2 ^ 2 = hopfFn q.2.1) :
    coverP q = hopfP q.2.1 ∧ coverR q = hopfR q.2.1 ∧ coverRoot q = hopfRoot q.2.1 := by
  have hk : coverK q = hopfK q.2.1 := by
    rw [coverK, hopfK, ← hw, norm_pow, Complex.normSq_eq_norm_sq]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coverRoot, hopfRoot, coverP, coverR, hopfP, hopfR, hk]

/-- The value of the lift of the structure to the double cover on a tangent vector. -/
def hopfLiftFun (q ξ : ℝ × ℍ[ℝ] × ℂ) : ℝ × ℍ[ℝ] × ℂ :=
  let x := q.2.1
  let u₁ := tangentComp x 1 ξ.2.1
  let u₂ := tangentComp x 2 ξ.2.1
  (-tangentComp x 0 ξ.2.1,
    ξ.1 • (x * imUnit 0) + (-(hopfQ x / coverRoot q) * u₁ + -(coverR q / coverRoot q) * u₂) •
        (x * imUnit 1) +
      (coverP q / coverRoot q * u₁ + hopfQ x / coverRoot q * u₂) • (x * imUnit 2),
    (coverRoot q)⁻¹ • ((hopfDet x : ℂ) * Complex.I * ξ.2.2 +
      2 * conj q.2.2 * (-(u₂ : ℂ) * hopfA x + (u₁ : ℂ) * hopfB x)))

/-- The lift of the structure to the double cover, a field of linear maps. -/
def hopfLift (q : ℝ × ℍ[ℝ] × ℂ) : (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := hopfLiftFun q
      map_add' := fun ξ η => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp only [hopfLiftFun, tangentComp, Prod.snd_add, Prod.fst_add, inner_add_right,
            Complex.ofReal_add]
        · ring
        · module
        · simp only [Complex.real_smul]
          ring
      map_smul' := fun r ξ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
          simp only [hopfLiftFun, tangentComp, Prod.smul_snd, Prod.smul_fst, inner_smul_right,
            RingHom.id_apply, smul_eq_mul, Complex.ofReal_mul]
        · ring
        · module
        · simp only [Complex.real_smul]
          ring }

/-- The lift of the structure is smooth where the determinant of the quadratic form on the
double cover is positive. -/
theorem contDiffOn_hopfLift : ContDiffOn ℝ 1 hopfLift
    {q | 0 < coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1} := by
  rw [contDiffOn_clm_apply]
  intro ξ
  show ContDiffOn ℝ 1 (fun q => hopfLiftFun q ξ) _
  have hx : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => q.2.1 := contDiff_fst.comp contDiff_snd
  have hw : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2 := contDiff_snd.comp contDiff_snd
  have h1 := coordOne.contDiff (n := 1).comp hx
  have h2 := coordTwo.contDiff (n := 1).comp hx
  have hA : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => hopfA q.2.1 := (h1.pow 2).sub (h2.pow 2)
  have hB : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => hopfB q.2.1 :=
    contDiff_const.mul ((h1.pow 2).add (h2.pow 2))
  have hre : ContDiff ℝ 1 Complex.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 Complex.im := Complex.imCLM.contDiff
  have hof : ContDiff ℝ 1 Complex.ofReal := Complex.ofRealCLM.contDiff
  have hn : ∀ {f : ℝ × ℍ[ℝ] × ℂ → ℂ}, ContDiff ℝ 1 f →
      ContDiff ℝ 1 fun q => Complex.normSq (f q) := fun hf => by
    simp only [Complex.normSq_apply]
    exact ((hre.comp hf).mul (hre.comp hf)).add ((him.comp hf).mul (him.comp hf))
  have hK : ContDiff ℝ 1 coverK := contDiff_const.mul (hn hw)
  have hP : ContDiff ℝ 1 coverP := hK.add (hn hA)
  have hR : ContDiff ℝ 1 coverR := hK.add (hn hB)
  have hQ : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => hopfQ q.2.1 :=
    ((hre.comp hA).mul (hre.comp hB)).add ((him.comp hA).mul (him.comp hB))
  have hD : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => hopfDet q.2.1 :=
    ((hre.comp hA).mul (him.comp hB)).sub ((hre.comp hB).mul (him.comp hA))
  have hr : ContDiffOn ℝ 1 coverRoot {q | 0 < coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1} :=
    ((hP.mul hR).sub (hQ.mul hQ)).contDiffOn.sqrt fun q hq => ne_of_gt hq
  have hr0 : ∀ q ∈ {q | 0 < coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1}, coverRoot q ≠ 0 :=
    fun q hq => (Real.sqrt_pos.2 hq).ne'
  have hT : ∀ k, ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => tangentComp q.2.1 k ξ.2.1 := fun k =>
    (hx.mul contDiff_const).inner ℝ contDiff_const
  have hu : ∀ k, ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => q.2.1 * imUnit k := fun k =>
    hx.mul contDiff_const
  have hc : ContDiff ℝ 1 fun q : ℝ × ℍ[ℝ] × ℂ => conj q.2.2 :=
    Complex.conjCLE.contDiff.comp hw
  simp only [hopfLiftFun]
  refine (hT 0).neg.contDiffOn.prodMk (ContDiffOn.prodMk ?_ ?_)
  · exact (((contDiffOn_const (c := ξ.1)).smul (hu 0).contDiffOn).add
      ((((hQ.contDiffOn.div hr hr0).neg.mul (hT 1).contDiffOn).add
        ((hR.contDiffOn.div hr hr0).neg.mul (hT 2).contDiffOn)).smul (hu 1).contDiffOn)).add
      ((((hP.contDiffOn.div hr hr0).mul (hT 1).contDiffOn).add
        ((hQ.contDiffOn.div hr hr0).mul (hT 2).contDiffOn)).smul (hu 2).contDiffOn)
  · exact (hr.inv hr0).smul ((((hof.comp hD).mul contDiff_const).mul contDiff_const).add
      ((contDiff_const.mul hc).mul (((hof.comp (hT 2)).neg.mul hA).add
        ((hof.comp (hT 1)).mul hB)))).contDiffOn

/-- The structure lifts to a locally Lipschitz field on the orbifold along the cylinder over the
Hopf link. -/
theorem isOrbifoldLipschitz_hopfJ : IsOrbifoldLipschitz greatHopf.linkCylinder hopfJ := by
  refine fun t₀ x₀ _ => ⟨Set.univ, fun _ => hopfFn, hopfLift, trivial,
    ArcLink.isSurfaceFunctionOn_linkCylinder isDefiningFunction_hopfFn, fun q hq => ?_, ?_⟩
  · have hpos : 0 < coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1 := by
      rw [(cover_eq hq.2.2).1, (cover_eq hq.2.2).2.1]
      exact hopfP_mul_hopfR_sub_pos hq.1
    have hopen : IsOpen {q : ℝ × ℍ[ℝ] × ℂ | 0 < coverP q * coverR q - hopfQ q.2.1 * hopfQ q.2.1} := by
      refine isOpen_lt continuous_const ?_
      simp only [coverP, coverR, coverK, hopfQ, hopfA, hopfB, Complex.normSq_apply]
      fun_prop
    obtain ⟨K, u, hu, hlip⟩ :=
      (contDiffOn_hopfLift.contDiffAt (hopen.mem_nhds hpos)).exists_lipschitzOnWith
    exact ⟨K, u, mem_nhdsWithin_of_mem_nhds hu, hlip⟩
  · rintro t x w ⟨hx, -, hw⟩ c z hz
    obtain ⟨hcP, hcR, hcS⟩ := cover_eq (q := (t, x, w)) hw
    have hA : frameDeriv 1 hopfFn x = hopfA x := frameDeriv_hopfFn_one x
    have hB : frameDeriv 2 hopfFn x = hopfB x := frameDeriv_hopfFn_two x
    have hsd : ∀ v : Fin 4 → ℝ, surfaceDeriv (fun _ : ℝ => hopfFn) (t, x) v =
        (v 2 : ℂ) * hopfA x + (v 3 : ℂ) * hopfB x := fun v => by
      simp [surfaceDeriv, Fin.sum_univ_three, frameDeriv_hopfFn_zero, hA, hB, Complex.real_smul]
    have hJ : (hopfJ t x).mulVec c = ![-c 1, c 0,
        -(hopfQ x / hopfRoot x) * c 2 + -(hopfR x / hopfRoot x) * c 3,
        hopfP x / hopfRoot x * c 2 + hopfQ x / hopfRoot x * c 3] := by
      ext μ
      fin_cases μ <;> simp [hopfJ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨(hopfLift (t, x, w) (liftVector x c z)).2.2, ?_, ?_⟩
    · show 2 * w * (hopfLiftFun (t, x, w) (liftVector x c z)).2.2 = _
      rw [hsd, hJ]
      simp only [hopfLiftFun, liftVector, tangentComp_sum hx]
      rw [hcS]
      rw [hsd] at hz
      have hk : (hopfK x : ℂ) = 4 * (w * conj w) := by
        rw [hopfK, ← (show w ^ 2 = hopfFn x from hw), Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
        push_cast
        ring
      have hr0 : (hopfRoot x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hopfRoot_pos hx).ne'
      have hIAB : (hopfDet x : ℂ) * Complex.I * ((c 2 : ℂ) * hopfA x + (c 3 : ℂ) * hopfB x) +
          (hopfK x : ℂ) * (-(c 3 : ℂ) * hopfA x + (c 2 : ℂ) * hopfB x) =
          ((-(hopfQ x * c 2) - hopfR x * c 3 : ℝ) : ℂ) * hopfA x +
            ((hopfP x * c 2 + hopfQ x * c 3 : ℝ) : ℂ) * hopfB x := by
        simp only [hopfDet, hopfP, hopfQ, hopfR, Complex.normSq_apply]
        apply Complex.ext <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
            Complex.neg_im] <;> ring
      have hone : Fin.succ (1 : Fin 3) = (2 : Fin 4) := rfl
      have htwo : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
      simp only [hone, htwo, Complex.real_smul, Complex.ofReal_inv, Matrix.cons_val]
      push_cast at hIAB ⊢
      field_simp
      linear_combination hIAB + (hopfDet x : ℂ) * Complex.I * hz -
        (-(c 3 : ℂ) * hopfA x + (c 2 : ℂ) * hopfB x) * hk
    · refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · show (hopfLiftFun (t, x, w) (liftVector x c z)).1 = _
        simp [hopfLiftFun, liftVector, tangentComp_sum hx, hJ]
      · show (hopfLiftFun (t, x, w) (liftVector x c z)).2.1 = _
        simp only [hopfLiftFun, liftVector, tangentComp_sum hx, hJ]
        rw [hcP, hcR, hcS]
        rw [Fin.sum_univ_three]
        rfl

/-- The cone metric of `z₁ z₂` away from the circles, in terms of `P`, `Q`, `R` and `k`. -/
theorem coneMetric_hopfFn_apply (x : ℍ[ℝ]) (hF : hopfFn x ≠ 0) :
    coneMetric hopfFn x = Matrix.of ![![1, 0, 0],
      ![0, hopfP x / hopfK x, hopfQ x / hopfK x], ![0, hopfQ x / hopfK x, hopfR x / hopfK x]] := by
  have hk : hopfK x ≠ 0 := by simp [hopfK, hF]
  have hA : frameDeriv 1 hopfFn x = hopfA x := frameDeriv_hopfFn_one x
  have hB : frameDeriv 2 hopfFn x = hopfB x := frameDeriv_hopfFn_two x
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [coneMetric, frameDeriv_hopfFn_zero, hA, hB, hopfP, hopfQ, hopfR,
      Complex.normSq_apply] <;>
    simp only [hopfK] at hk ⊢ <;> field_simp

/-- Off the circles the structure is an isometry of the product metric. -/
theorem hopfJ_transpose_mul (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hF : hopfFn x ≠ 0) :
    (hopfJ t x).transpose * productGram (coneMetric hopfFn x) * hopfJ t x =
      productGram (coneMetric hopfFn x) := by
  have h0 := (hopfRoot_pos hx).ne'
  have h2 := hopfRoot_sq hx
  have hk : hopfK x ≠ 0 := by simp [hopfK, hF]
  have hG : productGram (coneMetric hopfFn x) = Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, hopfP x / hopfK x, hopfQ x / hopfK x],
      ![0, 0, hopfQ x / hopfK x, hopfR x / hopfK x]] := by
    rw [coneMetric_hopfFn_apply x hF]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> rfl
  rw [hG]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [hopfJ, Matrix.mul_apply, Fin.sum_univ_four]
      <;> field_simp <;>
    first
    | ring1
    | linear_combination -hopfP x * h2
    | linear_combination -hopfQ x * h2
    | linear_combination -hopfR x * h2

/-- Off the circles the complex structure on forms of the structure is that of the field `e₁`
for the cone metric. -/
theorem applyMatrix_hopfJ (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hF : hopfFn x ≠ 0) (u : Pair) :
    (applyMatrix (fun y => -(hopfJ t y).transpose) u).1 x =
        (complexStructure (coneMetric hopfFn)
          (unitField (coneMetric hopfFn) (sphereField 0)) u).1 x ∧
      ∀ k, (applyMatrix (fun y => -(hopfJ t y).transpose) u).2 k x =
        (complexStructure (coneMetric hopfFn)
          (unitField (coneMetric hopfFn) (sphereField 0)) u).2 k x := by
  have hk : hopfK x ≠ 0 := by simp [hopfK, hF]
  have hk0 : 0 < hopfK x := lt_of_le_of_ne (by unfold hopfK; positivity) hk.symm
  have hG := coneMetric_hopfFn_apply x hF
  have hv : ∀ a, unitField (coneMetric hopfFn) (sphereField 0) a x =
      if a = 0 then 1 else 0 := fun a => by
    simp [unitField, sphereField, frameField, hx, hG]
  have hdet : Real.sqrt (coneMetric hopfFn x).det = hopfRoot x / hopfK x := by
    rw [hG, Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]
    rw [hopfRoot, show hopfK x = Real.sqrt (hopfK x ^ 2) from (Real.sqrt_sq hk0.le).symm,
      ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hk0.le]
    congr 1
    field_simp
    ring
  rw [hG] at hdet
  refine ⟨?_, fun k => ?_⟩
  · simp [applyMatrix, complexStructure, hopfJ, hv, Fin.sum_univ_three]
  · fin_cases k <;>
      simp [applyMatrix, complexStructure, starTwo, hdet, hopfJ, hv, hG, Fin.sum_univ_three,
        smul_smul]
    all_goals
      have h0 := (hopfRoot_pos hx).ne'
      match_scalars <;> field_simp

end SingularInstanton

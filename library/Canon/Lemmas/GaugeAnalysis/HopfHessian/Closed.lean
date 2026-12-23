/-
Closed 1-forms of a flat connection on star-shaped parts of the cone over the sphere.
-/
import Canon.Lemmas.GaugeAnalysis.HopfFlat.Monodromy

/-!
# Closed forms in a developing gauge

A 1-form `b` with `d_B b = 0` pulls back to a form on the cone that is closed for the pulled back
connection.  In the gauge of a developing map `W` it is the closed form `W* b W`, and a primitive
`f` of this form gives the section `W f W*` whose covariant derivative is `b`.

## Main results

* `GaugeAnalysis.HopfHessian.fderiv_pullForm_symm`: the form in the developing gauge is closed.
* `GaugeAnalysis.HopfHessian.covDeriv_developing`: its primitives give primitives of `b`.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open Metric SingularInstanton GaugeAnalysis.HopfFlat

noncomputable section

namespace GaugeAnalysis.HopfHessian

variable {B b : Form} {V O : Set ℍ[ℝ]} {W : ℍ[ℝ] → ℍ[ℝ]} {y : ℍ[ℝ]}

/-- The pullback of a form in the gauge of `W`. -/
def pullForm (b : Form) (W : ℍ[ℝ] → ℍ[ℝ]) (y : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star (W y)) (W y)).comp (radialForm b y)

/-- The value of the pullback in the gauge of `W`. -/
theorem pullForm_apply (b : Form) (W : ℍ[ℝ] → ℍ[ℝ]) (y v : ℍ[ℝ]) :
    pullForm b W y v = star (W y) * radialForm b y v * W y := by
  simp [pullForm]

/-- The length of the pullback in the gauge of a unit function. -/
theorem norm_pullForm (b : Form) (hW : ‖W y‖ = 1) (v : ℍ[ℝ]) :
    ‖pullForm b W y v‖ = ‖radialForm b y v‖ := by
  rw [pullForm_apply, norm_mul, norm_mul, norm_star, hW, one_mul, mul_one]

/-- The pullback in the gauge of a unit function is imaginary. -/
theorem re_pullForm (hre : ∀ a, ∀ x ∈ V, (b a x).re = 0) (hy : ‖y‖⁻¹ • y ∈ V) (v : ℍ[ℝ]) :
    (pullForm b W y v).re = 0 := by
  rw [pullForm_apply, re_star_mul_mul, re_radialForm hre hy, mul_zero]

/-- The pullback of a closed form is closed for the pullback of the connection. -/
theorem radialForm_closed (hb : ∀ a, SmoothOn (b a) V)
    (hclosed : ∀ a, ∀ x ∈ V, covCurl B b a x = 0) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) (hy : y ∈ O) (v w : ℍ[ℝ]) :
    fderiv ℝ (radialForm b) y v w - fderiv ℝ (radialForm b) y w v =
      radialForm b y w * radialForm B y v + radialForm B y w * radialForm b y v -
        (radialForm b y v * radialForm B y w + radialForm B y v * radialForm b y w) := by
  have hy0 := (hOV y hy).1
  obtain ⟨P, rfl⟩ : ∃ P, v = y * P := ⟨y⁻¹ * v, (mul_inv_cancel_left₀ hy0 v).symm⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, w = y * Q := ⟨y⁻¹ * w, (mul_inv_cancel_left₀ hy0 w).symm⟩
  have hc : ∀ a : Fin 3, frameDeriv (a + 1) (b (a + 2)) (‖y‖⁻¹ • y) =
      frameDeriv (a + 2) (b (a + 1)) (‖y‖⁻¹ • y) + (2 : ℝ) • b a (‖y‖⁻¹ • y) -
        ((B (a + 1) (‖y‖⁻¹ • y) * b (a + 2) (‖y‖⁻¹ • y) -
            b (a + 2) (‖y‖⁻¹ • y) * B (a + 1) (‖y‖⁻¹ • y)) -
          (B (a + 2) (‖y‖⁻¹ • y) * b (a + 1) (‖y‖⁻¹ • y) -
            b (a + 1) (‖y‖⁻¹ • y) * B (a + 2) (‖y‖⁻¹ • y))) := fun a => by
    have h := hclosed a _ (hOV y hy).2
    rw [covCurl, Ring.lie_def, Ring.lie_def] at h
    rw [← sub_eq_zero, ← h]
    abel
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.reduceAdd, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    at h0 h1 h2
  simp only [fderiv_radialForm hb hO hOV hy, radialForm_apply, coframe_mul _ hy0,
    Fin.sum_univ_three, h0, h1, h2, smul_add, smul_sub, smul_smul, add_mul, mul_add,
    smul_mul_smul_comm, inner_eq_components, re_imUnit, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, imUnit_coords]
  module

/-- The form in the gauge of a developing map is smooth. -/
theorem contDiffOn_pullForm (hb : ∀ a, SmoothOn (b a) V) (hW : IsDeveloping B O W) (hO : IsOpen O)
    (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) : ContDiffOn ℝ ∞ (pullForm b W) O := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  refine contDiffOn_clm_apply.2 fun v z hz => ?_
  simp only [pullForm_apply]
  have hw := hW.smooth.contDiffAt (hO.mem_nhds hz)
  exact ((((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp z hw).mul
    ((contDiffAt_radialForm hb hO hOV hz).clm_apply contDiffAt_const)).mul hw).contDiffWithinAt

/-- **The form in the gauge of a developing map is closed.** -/
theorem fderiv_pullForm_symm (hb : ∀ a, SmoothOn (b a) V)
    (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hclosed : ∀ a, ∀ x ∈ V, covCurl B b a x = 0)
    (hW : IsDeveloping B O W) (hO : IsOpen O) (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V)
    (hy : y ∈ O) (v w : ℍ[ℝ]) :
    fderiv ℝ (pullForm b W) y v w = fderiv ℝ (pullForm b W) y w v := by
  have hη := (((contDiffOn_pullForm hb hW hO hOV).contDiffAt (hO.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt
  have hβ := ((contDiffAt_radialForm hb hO hOV hy).differentiableAt (by simp)).hasFDerivAt
  have hWd := ((hW.smooth.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
  have hS := hW.hasFDerivAt_star hO hre hy (hOV y hy).2
  have key : ∀ p q : ℍ[ℝ], fderiv ℝ (pullForm b W) y p q =
      star (W y) * (radialForm B y p * radialForm b y q + fderiv ℝ (radialForm b) y p q -
        radialForm b y q * radialForm B y p) * W y := fun p q => by
    have h1 := (ContinuousLinearMap.apply ℝ ℍ[ℝ] q).hasFDerivAt.comp y hη
    have h2 := (hS.mul' ((ContinuousLinearMap.apply ℝ ℍ[ℝ] q).hasFDerivAt.comp y hβ)).mul' hWd
    have e : (ContinuousLinearMap.apply ℝ ℍ[ℝ] q) ∘ pullForm b W =
        fun z => star (W z) * ((ContinuousLinearMap.apply ℝ ℍ[ℝ] q) ∘ radialForm b) z * W z :=
      funext fun z => by simp [pullForm_apply]
    rw [e] at h1
    have h3 := congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L p) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at h3
    rw [h3]
    simp [hW.fderiv_apply y hy, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  rw [key, key]
  have hc := radialForm_closed (B := B) hb hclosed hO hOV hy v w
  rw [sub_eq_iff_eq_add] at hc
  rw [hc]
  congr 2
  abel

/-- A primitive of the form in the gauge of a developing map is smooth. -/
theorem contDiffOn_primitive (hb : ∀ a, SmoothOn (b a) V) (hW : IsDeveloping B O W)
    (hO : IsOpen O) (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V) {f : ℍ[ℝ] → ℍ[ℝ]}
    (hf : ∀ z ∈ O, HasFDerivAt f (pullForm b W z) z) : ContDiffOn ℝ ∞ f O :=
  (contDiffOn_infty_iff_fderiv_of_isOpen hO).2
    ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,
      (contDiffOn_pullForm hb hW hO hOV).congr fun z hz => (hf z hz).fderiv⟩

/-- **Primitives in the gauge of a developing map give primitives of the form.** -/
theorem covDeriv_developing (hre : ∀ a, ∀ x ∈ V, (B a x).re = 0) (hW : IsDeveloping B O W)
    (hO : IsOpen O) {f ξ : ℍ[ℝ] → ℍ[ℝ]} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (hxV : x ∈ V) (hxO : x ∈ O)
    (hf : HasFDerivAt f (pullForm b W x) x) (hξ : ξ =ᶠ[𝓝 x] fun z => W z * f z * star (W z))
    (a : Fin 3) : covDeriv B ξ a x = b a x := by
  have hWd := ((hW.smooth.contDiffAt (hO.mem_nhds hxO)).differentiableAt (by simp)).hasFDerivAt
  have hfix : ‖x‖⁻¹ • x = x := by rw [hx, inv_one, one_smul]
  have hS := hW.hasFDerivAt_star hO hre hxO (hfix.symm ▸ hxV)
  have h := ((hWd.mul' hf).mul' hS).congr_of_eventuallyEq hξ
  rw [covDeriv, frameDeriv_eq_of_hasFDerivAt a h, hξ.eq_of_nhds, Ring.lie_def]
  have hw := mul_star_of_norm_eq_one (hW.norm_eq x hxO)
  have hcan : ∀ q : ℍ[ℝ], W x * (star (W x) * q) = q := fun q => by
    rw [← mul_assoc, hw, one_mul]
  simp [hW.fderiv_apply x hxO, pullForm_apply, radialForm_frame _ a hx, mul_assoc, hw, hcan]
  abel

end GaugeAnalysis.HopfHessian

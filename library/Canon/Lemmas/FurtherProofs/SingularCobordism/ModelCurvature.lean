/-
The curvature of a model connection over a cobordism in coordinates.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverFrames

/-!
# The curvature of a connection over a cobordism in coordinates

A connection over an open part of `ℝ × S³`, extended along the rays of the quaternions, has the
curvature of the given one as curvature.  So the curvature of a model connection for a surface and a
sheet is, near them, the product of a smooth two-form and a field of unit quaternions.

## Main results

* `FurtherProofs.InstantonKnot.formCurvature_cylinderForm_eq_sum`: the curvature.
* `FurtherProofs.InstantonKnot.fderiv_add_lie_cylinderForm`: covariant derivatives.
* `FurtherProofs.InstantonKnot.exists_curvature_cylinderForm`: model connections.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Set Filter SingularInstanton GaugeAnalysis.HopfFlat
open FurtherProofs.PropertyP.Local (formCurvature)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The curvature of a connection over the sphere**, extended along rays. -/
theorem formCurvature_radialForm {B : Form} {V O : Set ℍ[ℝ]} {y : ℍ[ℝ]}
    (hB : ∀ a, SmoothOn (B a) V) (hO : IsOpen O) (hOV : ∀ z ∈ O, z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V)
    (hy : y ∈ O) (v w : ℍ[ℝ]) : formCurvature (radialForm B) y v w =
      ∑ a, (coframe (a + 1) y v * coframe (a + 2) y w -
        coframe (a + 2) y v * coframe (a + 1) y w) • curvatureForm B a (‖y‖⁻¹ • y) := by
  have hy0 := (hOV y hy).1
  obtain ⟨P, rfl⟩ : ∃ P, v = y * P := ⟨y⁻¹ * v, (mul_inv_cancel_left₀ hy0 v).symm⟩
  obtain ⟨Q, rfl⟩ : ∃ Q, w = y * Q := ⟨y⁻¹ * w, (mul_inv_cancel_left₀ hy0 w).symm⟩
  have hc : ∀ a : Fin 3, frameDeriv (a + 1) (B (a + 2)) (‖y‖⁻¹ • y) =
      frameDeriv (a + 2) (B (a + 1)) (‖y‖⁻¹ • y) + (2 : ℝ) • B a (‖y‖⁻¹ • y) -
        (B (a + 1) (‖y‖⁻¹ • y) * B (a + 2) (‖y‖⁻¹ • y) -
          B (a + 2) (‖y‖⁻¹ • y) * B (a + 1) (‖y‖⁻¹ • y)) + curvatureForm B a (‖y‖⁻¹ • y) :=
    fun a => by rw [curvatureForm, Ring.lie_def]; abel
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  simp only [Fin.reduceAdd, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    at h0 h1 h2
  rw [formCurvature, Ring.lie_def]
  simp only [fderiv_radialForm hB hO hOV hy, radialForm_apply, coframe_mul _ hy0,
    Fin.sum_univ_three, Fin.reduceAdd, show (0 : Fin 3) + 1 = 1 from rfl,
    show (0 : Fin 3) + 2 = 2 from rfl, h0, h1, h2, smul_add, smul_sub, smul_smul, add_mul, mul_add,
    smul_mul_smul_comm, inner_eq_components, re_imUnit, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, imUnit_coords]
  module

variable {A : PairPath} {W : ℝ → Set ℍ[ℝ]} {O : Set (ℝ × ℍ[ℝ])} {q : ℝ × ℍ[ℝ]}

section Function

variable {f : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hf : IsSmoothOver W f)
  (hOW : ∀ q ∈ O, q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ W q.1)
include hf hOW

/-- A slice of a smooth function over a part of `ℝ × S³` is smooth. -/
theorem IsSmoothOver.smoothOn_slice (t : ℝ) :
    SmoothOn (f t) {x | ∃ y, (t, y) ∈ O ∧ ‖y‖⁻¹ • y = x} := by
  rintro x ⟨y, hy, hx⟩
  refine (hf (t, x) ((congrArg (· ∈ W t) hx).mp (hOW _ hy).2)).comp x
    (contDiffWithinAt_const.prodMk contDiffWithinAt_id) ?_
  rintro z ⟨y, hy, hz⟩
  exact (congrArg (· ∈ W t) hz).mp (hOW _ hy).2

/-- A smooth function over a part of `ℝ × S³`, extended along rays, is smooth. -/
theorem IsSmoothOver.contDiffAt_radial (hO : IsOpen O) (hq : q ∈ O) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) q :=
  (hf q (hOW q hq).2).contDiffAt (mem_of_superset (hO.mem_nhds hq) fun z hz => (hOW z hz).2)

/-- The differential of a function over a part of `ℝ × S³`, extended along rays. -/
theorem IsSmoothOver.fderiv_radial (hO : IsOpen O) (hq : q ∈ O) (v : ℝ × ℍ[ℝ]) :
    fderiv ℝ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) q v =
      v.1 • deriv (fun s => f s (‖q.2‖⁻¹ • q.2)) q.1 +
        ∑ a, coframe a q.2 v.2 • frameDeriv a (f q.1) (‖q.2‖⁻¹ • q.2) := by
  obtain ⟨t, y⟩ := q
  have hy0 : y ≠ 0 := (hOW _ hq).1
  have h1 := ((hf.contDiffAt_radial hOW hO hq).differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) (t, y)
  have h2 : deriv (fun s => f s (‖y‖⁻¹ • y)) t = L (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt t (l := fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2))
      (f := fun s => (s, y)) h1 ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
  obtain ⟨P, hP⟩ : ∃ P, v.2 = y * P := ⟨y⁻¹ * v.2, (mul_inv_cancel_left₀ hy0 _).symm⟩
  have h3 : fderiv ℝ (fun z => f t (‖z‖⁻¹ • z)) y v.2 = L (0, v.2) :=
    congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L v.2)
      (HasFDerivAt.comp y (g := fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) h1
        (hasFDerivAt_prodMk_right t y)).fderiv
  have h4 := fderiv_component (B := fun _ => f t) (fun _ => hf.smoothOn_slice hOW t)
    (hO.preimage (Continuous.prodMk_right t)) (fun z hz => ⟨(hOW _ hz).1, z, hz, rfl⟩) hq 0 P
  rw [← hP, h3] at h4
  simp only [hP, coframe_mul _ hy0]
  rw [h2, ← h4, ← map_smul, ← map_add]
  simp

/-- **Covariant derivatives in coordinates.** -/
theorem fderiv_add_lie_cylinderForm (hO : IsOpen O) (hq : q ∈ O) (v : ℝ × ℍ[ℝ]) :
    fderiv ℝ (fun z : ℝ × ℍ[ℝ] => f z.1 (‖z.2‖⁻¹ • z.2)) q v +
        ⁅cylinderForm A q v, f q.1 (‖q.2‖⁻¹ • q.2)⁆ =
      v.1 • (deriv (fun s => f s (‖q.2‖⁻¹ • q.2)) q.1 +
          ⁅(A q.1).1 (‖q.2‖⁻¹ • q.2), f q.1 (‖q.2‖⁻¹ • q.2)⁆) +
        ∑ a, coframe a q.2 v.2 • covDeriv (A q.1).2 (f q.1) a (‖q.2‖⁻¹ • q.2) := by
  rw [hf.fderiv_radial hOW hO hq]
  simp only [cylinderForm_apply, covDeriv, Ring.lie_def, radialForm_apply, Fin.sum_univ_three,
    add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  module

end Function

/-- **The curvature in coordinates.** -/
theorem formCurvature_cylinderForm_eq_sum (hA : ∀ μ, IsSmoothOver W (component A μ))
    (hO : IsOpen O) (hOW : ∀ q ∈ O, q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ W q.1) (hq : q ∈ O)
    (v w : ℝ × ℍ[ℝ]) : formCurvature (cylinderForm A) q v w =
      ∑ a, ((v.1 * coframe a q.2 w.2 - w.1 * coframe a q.2 v.2) •
          curvatureElectric A q.1 a (‖q.2‖⁻¹ • q.2) +
        (coframe (a + 1) q.2 v.2 * coframe (a + 2) q.2 w.2 -
          coframe (a + 2) q.2 v.2 * coframe (a + 1) q.2 w.2) •
            curvatureForm (A q.1).2 a (‖q.2‖⁻¹ • q.2)) := by
  obtain ⟨t, y⟩ := q
  set V : Set ℍ[ℝ] := {x | ∃ y, (t, y) ∈ O ∧ ‖y‖⁻¹ • y = x}
  set O' : Set ℍ[ℝ] := Prod.mk t ⁻¹' O
  have hO' : IsOpen O' := hO.preimage (Continuous.prodMk_right t)
  have hOV : ∀ z ∈ O', z ≠ 0 ∧ ‖z‖⁻¹ • z ∈ V := fun z hz => ⟨(hOW _ hz).1, z, hz, rfl⟩
  have hB (a : Fin 3) : SmoothOn ((A t).2 a) V := (hA a.succ).smoothOn_slice hOW t
  have hF := formCurvature_radialForm hB hO' hOV hq v.2 w.2
  have hL := ((contDiffAt_cylinderForm hA hO hOW hq).differentiableAt (by simp)).hasFDerivAt
  have hR := ((contDiffAt_radialForm hB hO' hOV hq).differentiableAt (by simp)).hasFDerivAt
  have hA' (μ : Fin 4) :=
    (((hA μ).contDiffAt_radial hOW hO hq).differentiableAt (by simp)).hasFDerivAt
  have hC := (hA 0).fderiv_radial hOW hO hq
  set L := fderiv ℝ (cylinderForm A) (t, y)
  set C := fderiv ℝ (fun z : ℝ × ℍ[ℝ] => component A 0 z.1 (‖z.2‖⁻¹ • z.2)) (t, y)
  -- the derivative along the slice
  have h1 (u : ℍ[ℝ]) (w : ℝ × ℍ[ℝ]) :
      L (0, u) w = w.1 • C (0, u) + fderiv ℝ (radialForm (A t).2) y u w.2 := by
    have h2 : HasFDerivAt (fun z => cylinderForm A (t, z) w)
        ((ContinuousLinearMap.apply ℝ ℍ[ℝ] w).comp (L.comp (.inr ℝ ℝ ℍ[ℝ]))) y :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp y
        (HasFDerivAt.comp y (g := cylinderForm A) hL (hasFDerivAt_prodMk_right t y))
    exact congrArg (fun L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] => L u) (h2.unique
      (((HasFDerivAt.comp y (g := fun z : ℝ × ℍ[ℝ] => component A 0 z.1 (‖z.2‖⁻¹ • z.2)) (hA' 0)
        (hasFDerivAt_prodMk_right t y)).const_smul w.1).add
          ((ContinuousLinearMap.apply ℝ ℍ[ℝ] w.2).hasFDerivAt.comp y hR)))
  -- the derivative in the direction of the time
  have h2 (w : ℝ × ℍ[ℝ]) : L (1, 0) w = w.1 • deriv (fun s => (A s).1 (‖y‖⁻¹ • y)) t +
      ∑ a, coframe a y w.2 • deriv (fun s => (A s).2 a (‖y‖⁻¹ • y)) t := by
    have h3 : HasDerivAt (fun s : ℝ => (s, y)) ((1, 0) : ℝ × ℍ[ℝ]) t :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h4 : HasDerivAt (fun s => cylinderForm A (s, y) w) (L (1, 0) w) t :=
      (ContinuousLinearMap.apply ℝ ℍ[ℝ] w).hasFDerivAt.comp_hasDerivAt t
        (HasFDerivAt.comp_hasDerivAt t (l := cylinderForm A) hL h3)
    have h5 (μ : Fin 4) : HasDerivAt (fun s => component A μ s (‖y‖⁻¹ • y))
        (deriv (fun s => component A μ s (‖y‖⁻¹ • y)) t) t :=
      (DifferentiableAt.comp t (g := fun z : ℝ × ℍ[ℝ] => component A μ z.1 (‖z.2‖⁻¹ • z.2))
        (hA' μ).differentiableAt h3.differentiableAt).hasDerivAt
    refine h4.unique (((h5 0).const_smul w.1).add (HasDerivAt.fun_sum (u := Finset.univ)
      fun a _ => (h5 (Fin.succ a)).const_smul (coframe a y w.2)) |>.congr_of_eventuallyEq
        (.of_forall fun s => (cylinderForm_apply A (s, y) w).trans
          (congrArg (_ + ·) (radialForm_apply _ _ _))))
  have h3 (v : ℝ × ℍ[ℝ]) : L v = v.1 • L (1, 0) + L (0, v.2) := by
    rw [← map_smul, ← map_add]
    simp
  have h4 (u : ℍ[ℝ]) : C (0, u) = ∑ a, coframe a y u • frameDeriv a (A t).1 (‖y‖⁻¹ • y) := by
    rw [hC, zero_smul, zero_add]
    rfl
  rw [formCurvature, Ring.lie_def] at hF
  rw [Finset.sum_add_distrib, ← hF, formCurvature, h3 v, h3 w]
  simp only [add_apply, smul_apply, h1, h2, h4, cylinderForm_apply, curvatureElectric, covDeriv,
    Ring.lie_def, radialForm_apply, Fin.sum_univ_three, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm]
  module

set_option maxSynthPendingDepth 3 in
/-- **The curvature of a model connection** near the surface and the sheet is the product of a
two-form that is smooth across them and of a field of unit quaternions, which is parallel where the
curvature does not vanish. -/
theorem exists_curvature_cylinderForm {S P : Set (ℝ × ℍ[ℝ])} (hA : IsSingularModelAlong S P A)
    (hW : IsOpen {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1}) {q₀ : ℝ × ℍ[ℝ]}
    (h₀ : q₀ ∈ S ∪ P) (h1 : ‖q₀.2‖ = 1) :
    ∃ (O : Set (ℝ × ℍ[ℝ])) (Ω : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] →L[ℝ] ℝ × ℍ[ℝ] →L[ℝ] ℝ)
      (n : ℝ × ℍ[ℝ] → ℍ[ℝ]), IsOpen O ∧ q₀ ∈ O ∧ ContDiffOn ℝ ∞ Ω O ∧ ∀ q ∈ O, q.2 ≠ 0 ∧
        (‖q.2‖⁻¹ • q.2 ∈ sliceComplement S P q.1 → ContDiffAt ℝ ∞ n q ∧ ‖n q‖ = 1 ∧
          (∀ v w, formCurvature (cylinderForm A) q v w = Ω q v w • n q) ∧
          (Ω q ≠ 0 → ∀ v, fderiv ℝ n q v + ⁅cylinderForm A q v, n q⁆ = 0)) := by
  obtain ⟨U, n, E, β, hU, hU₀, hn, hEβ, h⟩ := hA.2.1 q₀ h₀
  set W := sliceComplement S P
  set dt : ℝ × ℍ[ℝ] →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]
  set θ : Fin 3 → ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] →L[ℝ] ℝ :=
    fun a q => (coframe a q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])
  set O : Set (ℝ × ℍ[ℝ]) := {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}
  have hO : IsOpen O := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2))
      (s := {q : ℝ × ℍ[ℝ] | q.2 ≠ 0}) ?_ (isOpen_ne_fun continuous_snd continuous_const) hU
    exact continuousOn_fst.prodMk
      ((continuousOn_snd.norm.inv₀ fun q hq => norm_ne_zero_iff.2 hq).smul continuousOn_snd)
  have hθ (a : Fin 3) : ContDiffOn ℝ ∞ (θ a) O := fun q hq => by
    have h2 : ContDiffAt ℝ ∞ (coframe a) q.2 :=
      ContDiffAt.smul (f := fun y : ℍ[ℝ] => (‖y‖ ^ 2)⁻¹) (g := fun y => innerSL ℝ (y * imUnit a))
        ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero _ (norm_ne_zero_iff.2 hq.1)))
        ((innerSL ℝ (E := ℍ[ℝ])).contDiff.contDiffAt.comp q.2 (contDiffAt_id.mul contDiffAt_const))
    exact ((h2.comp q contDiffAt_snd).clm_comp contDiffAt_const).contDiffWithinAt
  refine ⟨O, fun q => ∑ a,
      (E a q.1 (‖q.2‖⁻¹ • q.2) • (dt.smulRight (θ a q) - (θ a q).smulRight dt) +
        β a q.1 (‖q.2‖⁻¹ • q.2) • ((θ (a + 1) q).smulRight (θ (a + 2) q) -
          (θ (a + 2) q).smulRight (θ (a + 1) q))),
    fun q => n q.1 (‖q.2‖⁻¹ • q.2), hO, ⟨fun h => by simp [h] at h1, by simpa [h1] using hU₀⟩,
    ContDiffOn.sum fun a _ => ((hEβ a).1.smul ((contDiffOn_const.smulRight (hθ a)).sub
      ((hθ a).smulRight contDiffOn_const))).add ((hEβ a).2.smul
        (((hθ _).smulRight (hθ _)).sub ((hθ _).smulRight (hθ _)))),
    fun q hq => ⟨hq.1, fun hqW => ?_⟩⟩
  -- the part of the complement near the point
  set O' : Set (ℝ × ℍ[ℝ]) := O ∩ {q | ‖q.2‖⁻¹ • q.2 ∈ W q.1}
  have hO' : IsOpen O' := hO.inter hW
  have hn' : IsSmoothOver (fun t => {x | (t, x) ∈ U ∧ x ∈ W t}) n := hn
  have hOW' : ∀ z ∈ O', z.2 ≠ 0 ∧ ‖z.2‖⁻¹ • z.2 ∈ {x | (z.1, x) ∈ U ∧ x ∈ W z.1} :=
    fun z hz => ⟨hz.1.1, hz.1.2, hz.2⟩
  obtain ⟨-, hn1, hF, hpar⟩ := h _ _ hqW hq.2
  refine ⟨hn'.contDiffAt_radial hOW' hO' ⟨hq, hqW⟩, hn1, fun v w => ?_, fun hne v => ?_⟩
  · rw [formCurvature_cylinderForm_eq_sum (Orbifold.isSmoothOver_component hA.1) hO'
      (fun z hz => ⟨hz.1.1, hz.2⟩) ⟨hq, hqW⟩, sum_apply, sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [(hF a).1, (hF a).2, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp [dt, θ]
    ring
  · obtain ⟨hp1, hp2⟩ := hpar (by
      by_contra! h0
      exact hne (Finset.sum_eq_zero fun a _ => by rw [(h0 a).1, (h0 a).2, zero_smul, zero_smul,
        add_zero]))
    rw [fderiv_add_lie_cylinderForm hn' hOW' hO' ⟨hq, hqW⟩, hp1, smul_zero, zero_add]
    exact Finset.sum_eq_zero fun a _ => by rw [hp2, smul_zero]

end FurtherProofs.InstantonKnot

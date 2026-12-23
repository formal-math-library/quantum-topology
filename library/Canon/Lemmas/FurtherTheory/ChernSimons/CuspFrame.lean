/-
A map to SL(3, ℂ) with given cosets at the cusps and the integral of a gauge.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.ExtendedBloch.CuspVectors
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.Collar
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.SymCoset

/-!
# The corrected frame at the cusps

Given vectors up to sign over the parabolic fixed points, equivariant under the lift of the group,
and a gauge, there is an equivariant map to `SL(3, ℂ)` whose cosets deep in the cusps are those of
the vectors and whose cubic density integrates to four times the integral of the gauge.

## Main results

* `FurtherTheory.ChernSimons.exists_frame_with_cosets`.
-/

noncomputable section

open Matrix Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure
  MeasureTheory DecoratedSimplex FiniteTypeFoundations
open scoped MatrixGroups ContDiff

namespace FurtherTheory.ChernSimons

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {g : Fin k → SL(2, ℂ)}
  {m l : Fin k → S.Γ} {a b : Fin k → ℂ} {f : UpperHalfSpace → SL(2, ℂ)} {v : S.Cusp → SignedVec}
  {T₀ : ℝ}

/-- The first coordinate of a vector in the frame. -/
def frameScale (f : UpperHalfSpace → SL(2, ℂ)) (w : ℂ × ℂ) (x : ℂ × ℝ) : ℂ :=
  matrixEntries (fun p => (f p)⁻¹) x 0 0 * w.1 + matrixEntries (fun p => (f p)⁻¹) x 0 1 * w.2

/-- The coordinate at a point. -/
theorem frameScale_coords (f : UpperHalfSpace → SL(2, ℂ)) (w : ℂ × ℂ) (p : UpperHalfSpace) :
    frameScale f w (coords p) = (act (f p)⁻¹ w).1 := by
  simp only [frameScale, matrixEntries_coords, act]

/-- A vector over the centre of a coordinate lies on the first axis in it. -/
theorem act_inv_snd_eq_zero {u : SignedVec} {B : SL(2, ℂ)}
    (hu : u.point = moebiusAtInfinity B OnePoint.infty) : (act B⁻¹ u.rep).2 = 0 := by
  have e : SignedVec.point (B⁻¹ • u) = OnePoint.infty := by
    rw [SignedVec.point_smul, hu, moebiusAtInfinity, map_inv, inv_smul_smul]
  rw [← u.mk_rep, smul_mk, SignedVec.point_mk, pointOf] at e
  by_contra h0
  rw [if_neg h0] at e
  exact OnePoint.coe_ne_infty _ e

/-- Deep at a point a vector over it is on the first axis of the gauge. -/
theorem act_frame_snd_eq_zero (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hlow : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ((A * g i)⁻¹ * f ((A * g i) • q)) 1 0 = 0)
    (hv : ∀ p, (v p).point = p.1) {p : S.Cusp} {x : UpperHalfSpace}
    (hx : x ∈ h.above hΓ T₀ p) :
    (act (f x)⁻¹ (v p).rep).2 = 0 ∧ (act (f x)⁻¹ (v p).rep).1 ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨hA, hAp⟩ := (h.exists_coord hΓ p).choose_spec
  have h0 : (((h.coord hΓ p)⁻¹ * f (h.coord hΓ p • q))⁻¹ : SL(2, ℂ)) 1 0 = 0 :=
    inv_lower_left_eq_zero _ (hlow (h.exists_coord hΓ p).choose.2
      (h.exists_coord hΓ p).choose.1 q hA hq)
  have hB : (act (h.coord hΓ p)⁻¹ (v p).rep).2 = 0 :=
    act_inv_snd_eq_zero ((hv p).trans (h.coord_infty hΓ p).symm)
  set C := (h.coord hΓ p)⁻¹ * f (h.coord hΓ p • q)
  have e : (f (h.coord hΓ p • q))⁻¹ = C⁻¹ * (h.coord hΓ p)⁻¹ := by
    simp [C, _root_.mul_inv_rev]
  have hsnd : (act (f (h.coord hΓ p • q))⁻¹ (v p).rep).2 = 0 := by
    rw [e, act_mul]
    simp only [act] at hB ⊢
    rw [hB]
    simp [show (C⁻¹ : SL(2, ℂ)) 1 0 = 0 from h0]
  exact ⟨hsnd, fun h1 => act_ne_zero _ (v p).rep_ne_zero (Prod.ext h1 hsnd)⟩

open Classical in
/-- The parameter of the correction: the inverse square of the coordinate of the vector. -/
def cuspParam (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (f : UpperHalfSpace → SL(2, ℂ)) (v : S.Cusp → SignedVec) (T₀ : ℝ) (x : ℂ × ℝ) : ℂ :=
  if hp : ∃ p : S.Cusp, x ∈ coords '' h.above hΓ T₀ p ∧ frameScale f (v p).rep x ≠ 0 then
    ((frameScale f (v hp.choose).rep x) ^ 2)⁻¹
  else 1

/-- The parameter is not zero. -/
theorem cuspParam_ne_zero (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (f : UpperHalfSpace → SL(2, ℂ)) (v : S.Cusp → SignedVec) (T₀ : ℝ) (x : ℂ × ℝ) :
    cuspParam hΓ h f v T₀ x ≠ 0 := by
  unfold cuspParam
  split_ifs with hp
  exacts [inv_ne_zero (pow_ne_zero _ hp.choose_spec.2), one_ne_zero]

/-- The parameter deep at a point. -/
theorem cuspParam_coords (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hT₀ : 1 ≤ T₀)
    (hlow : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ((A * g i)⁻¹ * f ((A * g i) • q)) 1 0 = 0)
    (hv : ∀ p, (v p).point = p.1) {p : S.Cusp} {x : UpperHalfSpace}
    (hx : x ∈ h.above hΓ T₀ p) :
    cuspParam hΓ h f v T₀ (coords x) = ((frameScale f (v p).rep (coords x)) ^ 2)⁻¹ := by
  have he : ∃ p : S.Cusp, coords x ∈ coords '' h.above hΓ T₀ p ∧
      frameScale f (v p).rep (coords x) ≠ 0 :=
    ⟨p, ⟨x, hx, rfl⟩, by
      rw [frameScale_coords]
      exact (act_frame_snd_eq_zero hΓ h hlow hv hx).2⟩
  rw [cuspParam, dif_pos he]
  obtain ⟨y, hy, hyx⟩ := he.choose_spec.1
  obtain rfl := coords_injective hyx
  rw [show he.choose = p from h.eq_of_mem_above hΓ hT₀ hT₀ hy hx]

/-- The parameter outside the horoballs. -/
theorem cuspParam_eq_one (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {x : UpperHalfSpace} (hx : ¬∃ p, x ∈ h.above hΓ T₀ p) :
    cuspParam hΓ h f v T₀ (coords x) = 1 :=
  dif_neg fun ⟨p, ⟨_, hz, e⟩, _⟩ => hx ⟨p, coords_injective e ▸ hz⟩

/-- The parameter is invariant. -/
theorem cuspParam_apply (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hT₀ : 1 ≤ T₀)
    (hlow : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ((A * g i)⁻¹ * f ((A * g i) • q)) 1 0 = 0)
    (hf : ∀ γ ∈ S.Γ, ∀ p, moebius (f (γ p)) = γ * moebius (f p))
    (hv : ∀ (γ : S.Γ) p, v (letI := cuspAction hΓ; γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) (γ : S.Γ) (x : UpperHalfSpace) :
    cuspParam hΓ h f v T₀ (coords (γ • x)) = cuspParam hΓ h f v T₀ (coords x) := by
  let _ := cuspAction hΓ
  by_cases hx : ∃ p, x ∈ h.above hΓ T₀ p
  · obtain ⟨p, hp⟩ := hx
    have hp' := (h.smul_mem_above hΓ T₀ γ p x).2 hp
    set A := (lift hΓ).toFun γ
    rw [cuspParam_coords hΓ h hT₀ hlow hvp hp', cuspParam_coords hΓ h hT₀ hlow hvp hp,
      frameScale_coords, frameScale_coords, hv]
    obtain ⟨r, hr, e⟩ := SignedVec.rep_mk (act A (v p).rep) (act_ne_zero A (v p).rep_ne_zero)
    rw [← smul_mk A (v p).rep (v p).rep_ne_zero, (v p).mk_rep] at e
    rw [e, act_smul]
    have hr2 : r ^ 2 = 1 := by rcases hr with rfl | rfl <;> norm_num
    have hfa : f (γ • x) = A * f x ∨ f (γ • x) = -(A * f x) :=
      eq_or_eq_neg_of_moebius_eq (by rw [map_mul, moebius_lift]; exact hf γ γ.2 x)
    rcases hfa with e' | e' <;> rw [e']
    · rw [← act_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
      simp [mul_pow, hr2]
    · rw [← act_mul, show (-(A * f x))⁻¹ * A = -1 * (f x)⁻¹ by
        refine inv_mul_eq_iff_eq_mul.2 ?_
        simp [mul_assoc], act_mul, act_neg_one]
      simp [mul_pow, hr2]
  · rw [cuspParam_eq_one hΓ h hx, cuspParam_eq_one]
    rintro ⟨p, hp⟩
    refine hx ⟨γ⁻¹ • p, ?_⟩
    have := (h.smul_mem_above hΓ T₀ γ⁻¹ p (γ • x)).2 hp
    rwa [inv_smul_smul] at this

/-- **The differential of the parameter.** -/
theorem contDiffAt_and_gradient_cuspParam (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) (hT₀ : 1 ≤ T₀)
    (hlow : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ →
      T₀ < q.t → ((A * g i)⁻¹ * f ((A * g i) • q)) 1 0 = 0)
    (hf : ContDiffOn ℝ ∞ (matrixEntries f) {x | 0 < x.2}) (hvp : ∀ p, (v p).point = p.1)
    {p : S.Cusp} {x : UpperHalfSpace} (hx : x ∈ h.above hΓ T₀ p) :
    ContDiffAt ℝ ∞ (cuspParam hΓ h f v T₀) (coords x) ∧
      gradient (cuspParam hΓ h f v T₀) (coords x) =
        (2 * cuspParam hΓ h f v T₀ (coords x)) • mcForm f 0 0 (coords x) := by
  set w := (v p).rep
  have hev : cuspParam hΓ h f v T₀ =ᶠ[𝓝 (coords x)] fun y => ((frameScale f w y) ^ 2)⁻¹ :=
    eventually_nhds_coords (((h.isOpen_above hΓ T₀ p).eventually_mem hx).mono fun y hy =>
      cuspParam_coords hΓ h hT₀ hlow hvp hy)
  have hU := isOpen_halfSpace.mem_nhds x.t_pos
  have hn : ContDiffAt ℝ ∞ (frameScale f w) (coords x) := by
    have h0 := fun j => contDiffAt_pi.1 (contDiffAt_pi.1
      ((contDiffOn_matrixEntries_inv hf).contDiffAt hU) 0) j
    exact ((h0 0).mul contDiffAt_const).add ((h0 1).mul contDiffAt_const)
  obtain ⟨h2, h1⟩ := act_frame_snd_eq_zero hΓ h hlow hvp hx
  rw [← frameScale_coords] at h1
  refine ⟨((hn.pow 2).inv (pow_ne_zero _ h1)).congr_of_eventuallyEq hev, ?_⟩
  have hd : DifferentiableAt ℝ (matrixEntries f) (coords x) :=
    (hf.differentiableOn (by simp)).differentiableAt hU
  have hdn : DifferentiableAt ℝ (frameScale f w) (coords x) := hn.differentiableAt (by simp)
  have hgn : gradient (frameScale f w) (coords x) =
      -frameScale f w (coords x) • mcForm f 0 0 (coords x) := by
    have d := fun j => differentiableAt_matrixEntries_inv (x := coords x) x.t_pos hd 0 j
    show gradient (fun y => matrixEntries (fun p => (f p)⁻¹) y 0 0 * w.1 +
      matrixEntries (fun p => (f p)⁻¹) y 0 1 * w.2) _ = _
    rw [gradient_add ((d 0).fun_mul (differentiableAt_const _))
        ((d 1).fun_mul (differentiableAt_const _)),
      gradient_mul (d 0) (differentiableAt_const _), gradient_mul (d 1) (differentiableAt_const _),
      gradient_const, gradient_const, gradient_matrixEntries_inv (x := coords x) x.t_pos hd,
      gradient_matrixEntries_inv (x := coords x) x.t_pos hd]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.mul_apply, Fin.sum_univ_two,
      frameScale, matrixEntries_coords, smul_eq_mul, Pi.zero_apply]
    simp only [act] at h2
    linear_combination -(mcForm f 0 1 (coords x) j) * h2
  rw [gradient_congr hev, gradient_inv (hdn.fun_pow 2) (pow_ne_zero _ h1), gradient_sq hdn, hgn,
    hev.self_of_nhds, smul_smul]
  funext j
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  field_simp

/-- **A frame with given cosets at the cusps, and the integral of the gauge.** -/
theorem exists_frame_with_cosets (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hvol : S.volume ≠ ⊤) (hf : S.IsGauge f)
    (hv : ∀ (γ : S.Γ) p, v (letI := cuspAction hΓ; γ • p) = (lift hΓ).toFun γ • v p)
    (hvp : ∀ p, (v p).point = p.1) :
    ∃ T : ℝ, 2 ≤ T ∧ ∃ F : UpperHalfSpace → SL(3, ℂ),
      ContDiffOn ℝ ∞ (matrixEntries F) {x | 0 < x.2} ∧
        (∀ (γ : S.Γ) x, F (γ • x) = Ptolemy.symPowerRep 3 ((lift hΓ).toFun γ) * F x) ∧
        (∀ p, ∀ x ∈ h.above hΓ T p, (F x : Ptolemy.Coset 3) = symCoset (v p)) ∧
        ∀ F₀, IsFundamentalDomain S.Γ F₀ →
          IntegrableOn (cubicDensity F) (coords '' F₀) ∧
            ∫ x in coords '' F₀, cubicDensity F x = 4 * chernSimonsIntegral f F₀ := by
  obtain ⟨T₁, hT₁, hlow⟩ := exists_forall_lt_t_lower_left_eq_zero hΓ h hf
  set T := T₁ + 1
  set c := cuspParam hΓ h f v T₁
  have hc := cuspParam_ne_zero hΓ h f v T₁
  have hci : ∀ γ ∈ S.Γ, ∀ x, c (coords (γ x)) = c (coords x) := fun γ hγ x =>
    cuspParam_apply hΓ h hT₁ hlow hf.2.1 hv hvp ⟨γ, hγ⟩ x
  have hdeep : ∀ (i : Fin k) (A : SL(2, ℂ)) (q : UpperHalfSpace), moebius A ∈ S.Γ → T₁ < q.t →
      ContDiffAt ℝ ∞ c (coords ((A * g i) • q)) ∧ gradient c (coords ((A * g i) • q)) =
        (2 * c (coords ((A * g i) • q))) • mcForm f 0 0 (coords ((A * g i) • q)) := by
    intro i A q hA hq
    refine contDiffAt_and_gradient_cuspParam hΓ h hT₁ hlow hf.1 hvp
      (p := ⟨_, h.isParabolicFixedPoint_centre hΓ hA i⟩) ?_
    rw [h.above_eq hΓ T₁ hA rfl]
    exact ⟨q, hq, rfl⟩
  have hT2 : 2 ≤ T := by simp only [T]; linarith
  refine ⟨2 * T, by linarith, collarFrame S g f c hc T,
    contDiffOn_collarFrame h hf hT2 (lt_add_one T₁) hc fun i A q hA hq => (hdeep i A q hA hq).1,
    fun γ x => ?_, fun p x hx => ?_, fun F₀ hF₀ =>
      setIntegral_cubicDensity_collarFrame hΓ h hf hvol hT2 (lt_add_one T₁) hc hci hdeep hF₀⟩
  · rw [← collarFrame_smul hΓ h hf hc hci (moebius_lift_mem hΓ γ)]
    exact congrArg _ (moebius_lift_apply hΓ γ x).symm
  · obtain ⟨q, hq, rfl⟩ := hx
    replace hq : 2 * T < q.t := hq
    obtain ⟨hA, -⟩ := (h.exists_coord hΓ p).choose_spec
    have hs : cuspCutoff S g T (coords (h.coord hΓ p • q)) = 1 := by
      rw [cuspCutoff_coords, IsCuspCoordinates.coord, cuspHeight_eq h hA _ (by linarith),
        Real.smoothTransition.one_of_one_le, Complex.ofReal_one]
      rw [le_sub_iff_add_le, le_div_iff₀ (two_pos.trans_le hT2)]
      linarith
    have hx : h.coord hΓ p • q ∈ h.above hΓ T₁ p :=
      ⟨q, show T₁ < q.t by simp only [T] at hq; linarith, rfl⟩
    obtain ⟨h2, h1⟩ := act_frame_snd_eq_zero hΓ h hlow hvp hx
    set x := h.coord hΓ p • q
    set n := (act (f x)⁻¹ (v p).rep).1 with hn
    set D : SL(2, ℂ) := ⟨!![n, 0; 0, n⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ h1]⟩
    have hDi : ((D⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![n⁻¹, 0; 0, n] := by
      rw [Matrix.SpecialLinearGroup.coe_inv]
      simp [D, adjugate_fin_two]
    have hV : collarMap c (cuspCutoff S g T) hc x = (Ptolemy.symPowerRep 3 D)⁻¹ := by
      rw [← map_inv]
      refine Subtype.ext ?_
      rw [coe_symPowerRep_three]
      show collarEntries (c (coords x)) (cuspCutoff S g T (coords x)) = _
      rw [hs, show c (coords x) = _ from cuspParam_coords hΓ h hT₁ hlow hvp hx,
        frameScale_coords, ← hn]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [collarEntries, hDi, h1]
    rw [collarFrame, hV, inv_inv, ← map_mul]
    have hcol : ((f x * D) 0 0, (f x * D) 1 0) = (v p).rep := by
      have e : act (f x) (n, 0) = (v p).rep := by
        rw [show ((n, 0) : ℂ × ℂ) = act (f x)⁻¹ (v p).rep from Prod.ext rfl h2.symm, ← act_mul,
          mul_inv_cancel, act_one]
      rw [← e]
      have e0 := fun i => specialLinearGroup_two_mul_apply (f x) D i 0
      rw [e0, e0]
      simp [act, D]
    rw [← symCoset_mk (f x * D) (hcol ▸ (v p).rep_ne_zero)]
    simp only [hcol, SignedVec.mk_rep]

end FurtherTheory.ChernSimons

end

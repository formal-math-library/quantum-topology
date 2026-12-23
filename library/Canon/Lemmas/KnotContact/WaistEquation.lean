/-
The equation at a negative end over the waist of an oval.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.LongAxisCapping
import Canon.KnotContact.LinkChord

/-!
# The equation at a negative end over the waist

At a negative end the beginning of the chord is on the side of the negative reals.  For
`flowStructure` and the waist of `waistKnot`, of degree zero, the three lines turn between the two
ends by `turnWaist π`, by `0` and by `-π / 2`.  The three scalar equations are onto with kernels of
the dimensions `0`, `1` and `1`, framed by values at any point of `[-1, 1]`.

## Main statements

* `KnotContact.WaistCocapping.isFraming`.
-/

noncomputable section

namespace KnotContact.WaistCocapping

open Set Filter
open LongAxisCapping
open scoped RealInnerProductSpace ContDiff Topology ComplexConjugate
open Complex (I)

/-- Along a cylinder turned about the term of order zero vanishes as well. -/
theorem linearPotential_flowStructure_turned {K : SpaceKnot} (c : ReebChord K) {w : ℂ}
    (hw : w ∈ endStrip) :
    linearPotential flowStructure (fun v => chordCylinder c (Real.pi * I - v)) endStrip w = 0 := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hud := uniqueDiffOn_endStrip w hw
  have hφ : HasFDerivAt (fun v : ℂ => Real.pi * I - v) (-ContinuousLinearMap.id ℝ ℂ) w :=
    (hasFDerivAt_id w).const_sub _
  have h1 := ((hasFDerivAt_frame_chordCylinder c _).comp w hφ).hasFDerivWithinAt (s := endStrip)
  have h2 := ((hasFDerivAt_chordCylinder c _).comp w hφ).hasFDerivWithinAt (s := endStrip)
  simp only [Function.comp_def] at h1 h2
  rw [linearPotential, h1.fderivWithin hud, h2.fderivWithin hud]
  set v := Real.pi * I - w
  obtain ⟨e, -⟩ := frame_equations c v ζ
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.smulRight_apply, sub_apply, neg_apply, smul_apply, Complex.imCLM_apply,
    Complex.reCLM_apply, ContinuousLinearMap.coe_id', id_eq, map_neg, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, zero_apply]
  set k := c.length / Real.pi
  set A := -(k • heightPart c.start.2 ζ) with hA
  set B := -((Real.exp (k * v.re) * k) • lengthPart ζ) with hB
  set DJ := fderiv ℝ flowStructure (chordCylinder c v)
    (complexFrame flowStructure (chordCylinder c v) ζ)
  refine (congrArg _ ?_).trans (inverse_complexFrame_flowStructure
    (smul_ne_zero (Real.exp_pos _).ne' (chord_covector_ne_zero c)) (map_zero _))
  calc _ = -(B + flowStructure (chordCylinder c v) A + DJ (k • c.start.2, 0)) := by
        simp [hA, hB]
        abel
    _ = 0 := by rw [e, neg_zero]

/-! ### The data -/

/-- The turning of the coordinate across the knot. -/
def turnWaist : ℝ := 1 - Real.arctan (4 / 3) / Real.pi

theorem turnWaist_mem : 1 / 2 < turnWaist ∧ turnWaist < 1 := by
  have h1 := Real.arctan_pos.2 (show (0 : ℝ) < 4 / 3 by norm_num)
  have h2 : Real.arctan (4 / 3) / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ Real.pi_pos]
    linarith [Real.arctan_lt_pi_div_two (4 / 3)]
  constructor <;> simp only [turnWaist] <;> linarith [div_pos h1 Real.pi_pos]

/-- The turnings of the three coordinates. -/
def turn : Fin 3 → ℝ := ![turnWaist, 0, -(1 / 2)]

/-- The lines of the three coordinates on the side of the positive reals, at the end of the
chord. -/
def line : Fin 3 → ℂ := ![-2 - I, -I, 1 + I]

theorem line_ne_zero (i : Fin 3) : line i ≠ 0 := by
  fin_cases i <;> simp [line, Complex.ext_iff]

/-- The frame vector that spans the line of each coordinate. -/
def index : Fin 3 → Fin 3 := ![0, 2, 1]

/-- The boundary condition. -/
def frame (s : ℝ) : (Fin 3 → ℝ) →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (index i)).smulRight
      (line i * lineDir (turn i) s)

/-- The term of order zero. -/
def potential (z : ℂ) : Vec →L[ℝ] Vec :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.mul ℝ ℂ (windingPotential (turn i) z)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)

theorem frame_apply (s : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) :
    frame s v i = (v (index i) : ℂ) * (line i * lineDir (turn i) s) := by
  simp [frame]

theorem potential_apply (z : ℂ) (v : Vec) (i : Fin 3) :
    potential z v i = windingPotential (turn i) z * v i := rfl

/-- At the beginning of the chord the lines are turned to these. -/
theorem lineDir_neg {s : ℝ} (hs : s ≤ -2) :
    line 0 * lineDir (turn 0) s = 2 - I ∧ line 1 * lineDir (turn 1) s = -I ∧
      line 2 * lineDir (turn 2) s = 1 - I := by
  have e0 : lineDir turnWaist s = -((3 / 5 : ℝ) - (4 / 5 : ℝ) * I) := by
    have h5 : √(1 + (4 / 3 : ℝ) ^ 2) = 5 / 3 := by
      rw [show 1 + (4 / 3 : ℝ) ^ 2 = (5 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [lineDir, cutLog_im_neg hs, show turnWaist * Real.pi = Real.pi - Real.arctan (4 / 3) by
      rw [turnWaist]; field_simp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_arctan, Real.sin_arctan, h5]
    push_cast
    ring
  have e2 : lineDir (-(1 / 2)) s = -I := by
    rw [lineDir, cutLog_im_neg hs, show -(1 / 2) * Real.pi = -(Real.pi / 2) by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  refine ⟨?_, by simp [line, turn, lineDir], ?_⟩
  · simp only [line, turn, Matrix.cons_val_zero, e0]
    apply Complex.ext <;> simp <;> norm_num
  · simp only [line, turn, Matrix.cons_val, e2]
    apply Complex.ext <;> simp

theorem parameter_waist {y : ℝ} (hy : y = 1 ∨ y = -1) :
    Real.cos (parameter waistKnot !₂[0, y, 0]) = 0 ∧
      Real.sin (parameter waistKnot !₂[0, y, 0]) = y := by
  have h : waistKnot 0 (parameter waistKnot !₂[0, y, 0]) = !₂[0, y, 0] := by
    rcases hy with rfl | rfl
    · exact Function.invFun_eq ⟨Real.pi / 2, by simp [ovalKnot_apply, ovalCurve]⟩
    · exact Function.invFun_eq ⟨-(Real.pi / 2), by simp [ovalKnot_apply, ovalCurve]⟩
  rw [ovalKnot_apply] at h
  have a := congrArg (fun v : Space => v 0) h
  have b := congrArg (fun v : Space => v 1) h
  simp [ovalCurve] at a b
  exact ⟨a, by simpa [a] using b⟩

theorem waistChord_finish : waistChord.finish = (!₂[0, 1, 0], !₂[0, 1, 0]) := by
  refine Prod.ext ?_ rfl
  ext i
  fin_cases i <;> (simp [ReebChord.finish, waistChord, reebFlow]; try norm_num)

theorem frame_eq_finish {s : ℝ} (hs : 2 ≤ s) :
    frame s = coneCondition waistKnot flowStructure waistChord.finish := by
  obtain ⟨c2, s2⟩ := parameter_waist (y := 1) (Or.inl rfl)
  have hp : ‖(!₂[0, 1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hT : ‖(!₂[-1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hd : ∀ i, lineDir (turn i) s = 1 := fun i => by simp [lineDir, cutLog_im_pos hs]
  refine ContinuousLinearMap.ext fun v => ?_
  rw [coneCondition, ContinuousLinearMap.comp_apply,
    FurtherNotions.ConormalCone.coneFrame_eq (FurtherNotions.ConormalCone.finish_mem waistChord),
    waistChord_finish]
  refine (inverse_complexFrame_flowStructure (norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero))
    ?_).symm
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [frame_apply, index, line, hd, horizontalRe, horizontalIm, ovalKnot_apply,
      Fin.sum_univ_three, c2, s2, hp, hT, cross, crossProduct,
      (hasDerivAt_ovalCurve 1 1 _).deriv, deriv_deriv_ovalCurve, PiLp.inner_apply] <;> ring

theorem frame_eq_start {s : ℝ} (hs : s ≤ -2) :
    frame s = coneCondition waistKnot flowStructure waistChord.start := by
  obtain ⟨c2, s2⟩ := parameter_waist (y := -1) (Or.inr rfl)
  have hp : ‖(!₂[0, 1, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  have hT : ‖(!₂[1, 0, 0] : Space)‖ = 1 := norm_vec_eq_one (by ring)
  obtain ⟨d0, d1, d2⟩ := lineDir_neg hs
  refine ContinuousLinearMap.ext fun v => ?_
  have hF : frame s v = fun i => (v (index i) : ℂ) * ![2 - I, -I, 1 - I] i := by
    funext i
    rw [frame_apply]
    fin_cases i <;> simp [d0, d1, d2]
  rw [coneCondition, ContinuousLinearMap.comp_apply,
    FurtherNotions.ConormalCone.coneFrame_eq (FurtherNotions.ConormalCone.start_mem waistChord),
    show waistChord.start = (!₂[0, -1, 0], !₂[0, 1, 0]) from rfl]
  refine (inverse_complexFrame_flowStructure (norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero))
    ?_).symm
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [hF, index, horizontalRe, horizontalIm, ovalKnot_apply,
      Fin.sum_univ_three, c2, s2, hp, hT, cross, crossProduct,
      (hasDerivAt_ovalCurve 1 1 _).deriv, deriv_deriv_ovalCurve, PiLp.inner_apply] <;> ring

theorem radialVector_waist : radialVector flowStructure waistChord = ![0, -I, 0] := by
  refine inverse_complexFrame_flowStructure
    (norm_ne_zero_iff.1 (by rw [norm_chord_covector]; exact one_ne_zero)) ?_
  rw [complexFrame_flowStructure, flowStructure_horizontal]
  refine Prod.ext ?_ ?_ <;> ext i <;> fin_cases i <;>
    simp [horizontalRe, horizontalIm, waistChord, PiLp.inner_apply, Fin.sum_univ_three,
      norm_vec_eq_one (show (0 : ℝ) * 0 + 1 * 1 + 0 * 0 = 1 by norm_num)]

/-! ### The framing -/

theorem dbarOperator_apply {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf) {z : ℂ}
    (hz : z ∈ upperHalf) (i : Fin 3) :
    dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u z i =
      lineOperator (turn i) (fun v => u v i) z := by
  have hd := ((hu z hz).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hi := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).hasFDerivAt
    (x := u z)).comp_hasFDerivWithinAt z hd
  have e : fderivWithin ℝ (fun v => u v i) upperHalf z =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).comp
        (fderivWithin ℝ u upperHalf z) :=
    hi.fderivWithin (uniqueDiffOn_upperHalf z hz)
  rw [dbarOperator, if_pos (by rwa [puncturedHalf_none]), lineOperator, e]
  simp [potential_apply]

/-- The coordinate read by each form. -/
def formIndex : Fin 2 → Fin 3 := ![1, 2]

/-- The two forms that read the values at the boundary point `b`. -/
def form (b : ℝ) (j : Fin 2) (u : ℂ → Vec) : ℝ :=
  (u b (formIndex j)).im

/-- They avoid the other points. -/
theorem form_mem {k : ℕ} {x : Fin k → ℝ} {b : ℝ} (hx : ∀ i, x i ≠ b) (j : Fin 2) :
    (fun u => form b j u) ∈ discForms x :=
  Submodule.subset_span ⟨b, ⟨by simp, fun i e => hx i (by exact_mod_cast e.symm)⟩,
    Complex.imCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) (formIndex j)),
    rfl⟩

/-- The growth allowed in the quotient of each coordinate by its turning factor. -/
theorem exists_growth {u : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u upperHalf) {a : ℝ}
    (hd : IsExpDecaying 1 fun w => u (Complex.exp w) - a • (![0, -I, 0] : Vec)) :
    ∃ γ : Fin 3 → ℝ, γ 0 < 0 ∧ γ 1 < 1 ∧ γ 2 < 1 ∧
      ∀ i, IsExpBound 0 (γ i) fun w =>
        u (Complex.exp w) i * (winding (turn i) (Complex.exp w))⁻¹ := by
  have hsm : ContDiffOn ℝ ∞ (fun w => u (Complex.exp w) - a • (![0, -I, 0] : Vec)) endStrip :=
    (hu.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf).sub contDiffOn_const
  have h0 := isExpBelow_zero_iff.2 ⟨hsm, hd⟩
  have hi : ∀ i, ∃ δ : ℝ, 0 < δ ∧ IsExpBound 0 (-turn i - δ) fun w =>
      (u (Complex.exp w) - a • (![0, -I, 0] : Vec)) i *
        (winding (turn i) (Complex.exp w))⁻¹ := fun i => by
    obtain ⟨δ, hδ, hb⟩ := h0 0
    refine ⟨δ, hδ, ?_⟩
    have := (hb.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)).mul
      (isExpBound_winding (-turn i) 0)
    refine (this.congr fun w _ => ?_).mono le_rfl (le_of_eq (by ring))
    rw [winding_neg]
    rfl
  choose δ hδ hb using hi
  refine ⟨fun i => max (-turn i - δ i) (if i = 1 then 0 else -turn i - δ i), ?_, ?_, ?_,
    fun i => ?_⟩
  · simp [turn]
    linarith [hδ 0, turnWaist_mem.1]
  · simp [turn]
    linarith [hδ 1]
  · simp [turn]
    linarith [hδ 2]
  · have h1 := (hb i).mono le_rfl (le_max_left (-turn i - δ i)
      (if i = 1 then 0 else -turn i - δ i))
    fin_cases i
    · exact h1.congr fun w _ => by simp
    · have hc : IsExpBound 0 0 fun _ : ℂ => ((a : ℂ) * -I) := isExpBound_const 0 _
      have := h1.add (hc.mono le_rfl (le_max_right (-turn 1 - δ 1) 0))
      refine this.congr fun w _ => ?_
      simp [turn, winding]
    · exact h1.congr fun w _ => by simp

/-- Only zero is killed by the operator and the forms at a point of `[-1, 1]`. -/
theorem eq_of_equation {b : ℝ} (hb : ‖(b : ℂ)‖ ≤ 1) {u u' : ℂ → Vec}
    (hu : u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![0, -I, 0])
    (hu' : u' ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![0, -I, 0])
    (hD : ∀ z, dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u z =
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u' z)
    (hQ : ∀ j, form b j u = form b j u') : u = u' := by
  obtain ⟨hz, hs, hbd, -, a, ha⟩ := hu
  obtain ⟨hz', hs', hbd', -, a', ha'⟩ := hu'
  rw [puncturedHalf_none] at hs hs' hz hz'
  obtain ⟨γ, g0, g1, g2, hγ⟩ := exists_growth hs ha
  obtain ⟨γ', g0', g1', g2', hγ'⟩ := exists_growth hs' ha'
  have hre : ∀ i (s : ℝ), ∃ t : ℝ, u s i - u' s i = t * (line i * lineDir (turn i) s) :=
    fun i s => by
      obtain ⟨v, hv⟩ := hbd s (fun j => j.elim0)
      obtain ⟨v', hv'⟩ := hbd' s (fun j => j.elim0)
      refine ⟨v (index i) - v' (index i), ?_⟩
      rw [← hv, ← hv', frame_apply, frame_apply]
      push_cast
      ring
  have hg : ∀ i, IsExpBound 0 (max (γ i) (γ' i)) fun w =>
      (u (Complex.exp w) i - u' (Complex.exp w) i) * (winding (turn i) (Complex.exp w))⁻¹ :=
    fun i => (((hγ i).mono le_rfl (le_max_left (γ i) (γ' i))).add
      (((hγ' i).mono le_rfl (le_max_right (γ i) (γ' i))).const_mul (-1))).congr fun w _ => by
        simp only [Pi.add_apply]
        ring
  have hker : ∀ i, max (γ i) (γ' i) < 1 → ∃ c : ℂ,
      ∀ z ∈ upperHalf, u z i - u' z i = line i * winding (turn i) z * c := by
    intro i hlt
    have c1 : ContDiffOn ℝ ∞ (fun v => u v i) upperHalf := contDiffOn_pi.1 hs i
    have c2 : ContDiffOn ℝ ∞ (fun v => u' v i) upperHalf := contDiffOn_pi.1 hs' i
    obtain ⟨η, hη, hc, -⟩ := exists_eq_kernel (turn i) _ (line_ne_zero i) (c1.sub c2)
      (fun z hz => by
        have h := congrFun (hD z) i
        rw [dbarOperator_apply hs hz, dbarOperator_apply hs' hz] at h
        have := fderivWithin_fun_sub (uniqueDiffOn_upperHalf z hz)
          ((c1 z hz).differentiableWithinAt (by simp)) ((c2 z hz).differentiableWithinAt (by simp))
        simp only [lineOperator] at h ⊢
        rw [this]
        simp only [sub_apply]
        linear_combination h) (hre i) (hg i)
    exact ⟨η 0, fun z hz => (hη hz).trans (by simp [hc hlt z hz])⟩
  have hcoord : ∀ i, ∀ z ∈ upperHalf, u z i - u' z i = 0 := by
    have h1 : (b : ℂ) ∈ upperHalf := by simp [upperHalf]
    have hform : ∀ i, max (γ i) (γ' i) < 1 → (line i).im ≠ 0 → (u b i).im = (u' b i).im →
        ∀ z ∈ upperHalf, u z i - u' z i = 0 := by
      intro i hlt hi he z hz
      obtain ⟨c, hc⟩ := hker i hlt
      obtain ⟨t, ht⟩ := hre i b
      have e1 : lineDir (turn i) b = 1 := by simp [lineDir, cutLog_of_le_one hb]
      rw [e1, mul_one] at ht
      have him : t * (line i).im = 0 := by
        have := congrArg Complex.im ht
        simpa [he] using this.symm
      have h0 := (hc b h1).symm.trans ht
      rw [(mul_eq_zero.1 him).resolve_right hi, winding_of_le_one _ hb, mul_one,
        Complex.ofReal_zero, zero_mul] at h0
      rw [hc z hz, (mul_eq_zero.1 h0).resolve_left (line_ne_zero i), mul_zero]
    intro i
    fin_cases i
    · obtain ⟨c, hc⟩ := hker 0 (max_lt (g0.trans one_pos) (g0'.trans one_pos))
      obtain ⟨C, R, hC⟩ := (hg 0).norm_le
      have hc0 : c = 0 := by
        refine norm_le_zero_iff.1 (le_of_tendsto_of_tendsto (tendsto_const_nhds (f := atTop (α := ℝ)))
          (g := fun r => C / ‖line 0‖ * Real.exp (max (γ 0) (γ' 0) * r)) ?_ ?_)
        · simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (max_lt g0 g0'))).const_mul (C / ‖line 0‖)
        · filter_upwards [eventually_ge_atTop R] with r hr
          have hmem : (r : ℂ) ∈ endStrip := by simp [endStrip, Real.pi_pos.le]
          have := hC r hmem (by simpa using hr)
          rw [hc _ (mapsTo_exp_upperHalf hmem), mul_right_comm, mul_assoc (line 0),
            mul_inv_cancel₀ (winding_ne_zero _ _), mul_one, norm_mul, Complex.ofReal_re] at this
          rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 (line_ne_zero 0)), mul_comm]
          exact this
      intro z hz
      show u z 0 - u' z 0 = 0
      rw [hc z hz, hc0, mul_zero]
    · exact hform 1 (max_lt g1 g1') (by simp [line]) (by simpa [form, formIndex] using hQ 0)
    · exact hform 2 (max_lt g2 g2') (by simp [line]) (by simpa [form, formIndex] using hQ 1)
  funext z i
  by_cases hzU : z ∈ upperHalf
  · exact sub_eq_zero.1 (hcoord i z hzU)
  · rw [hz z hzU, hz' z hzU]

theorem exists_solution {b : ℝ} (hb : ‖(b : ℂ)‖ ≤ 1) {f : ℂ → Vec} (hf : f ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (y : Fin 2 → ℝ) :
    ∃ u ∈ discSections (Fin.elim0 : Fin 0 → ℝ) frame ![0, -I, 0],
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential u = f ∧ ∀ j, form b j u = y j := by
  classical
  obtain ⟨hz, hs, -, hd⟩ := hf
  rw [puncturedHalf_none] at hs hz
  have hsm : ContDiffOn ℝ ∞ (fun w => conj (Complex.exp w) • f (Complex.exp w)) endStrip :=
    (Complex.conjCLE.contDiff.comp_contDiffOn (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn).smul
      (hs.comp (Complex.contDiff_exp (𝕜 := ℝ)).contDiffOn mapsTo_exp_upperHalf)
  have hE := isExpBelow_zero_iff.2 ⟨hsm, hd⟩
  have hbi : ∀ i, IsExpBelow 0 fun w => conj (Complex.exp w) * f (Complex.exp w) i := fun i => by
    simpa using hE.clm_comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i)
  let m : Fin 3 → ℕ := ![0, 0, 1]
  have hm : ∀ i, 0 ≤ turn i + m i ∧ turn i + m i < 1 := by
    intro i
    have := turnWaist_mem
    fin_cases i <;> constructor <;> simp [turn, m] <;> linarith
  choose η hη hre hbη hsol using fun i => exists_line_solution (turn i) (m i) (hm i).1 (hm i).2
    (line_ne_zero i) (contDiffOn_pi.1 hs i) (hbi i)
  -- the real constants that give the forms their values
  let A : Fin 3 → ℝ := ![0, -(y 0) - (η 1 b).re, y 1 - (η 2 b).re]
  set u : ℂ → Vec := fun z => if z ∈ upperHalf then
    fun i => line i * winding (turn i) z * (η i z + A i) else 0 with hu
  have hue : ∀ i, EqOn (fun v => u v i)
      (fun v => line i * winding (turn i) v * (η i v + A i)) upperHalf := fun i v hv => by
    simp [u, hv]
  have hus : ContDiffOn ℝ ∞ u upperHalf := contDiffOn_pi.2 fun i =>
    ((contDiffOn_const.mul (contDiffOn_winding _)).mul ((hη i).add contDiffOn_const)).congr
      (hue i)
  refine ⟨u, ⟨fun z hz => ?_, by rwa [puncturedHalf_none], fun s _ => ?_, fun i => i.elim0,
    A 1, ?_⟩, ?_, fun j => ?_⟩
  · rw [puncturedHalf_none] at hz
    simp [u, hz]
  · have hsU : (s : ℂ) ∈ upperHalf := by simp [upperHalf]
    have key : ∀ i, u s i = ((Real.exp (turn i * (cutLog s).re) *
        ((η i s).re + A i) : ℝ) : ℂ) * (line i * lineDir (turn i) s) := fun i => by
      have hr : η i s = ((η i s).re : ℂ) := Complex.ext (by simp) (by simp [hre i s])
      rw [show u s i = _ from hue i hsU]
      simp only [winding_eq_mul_lineDir]
      rw [hr]
      simp only [Complex.ofReal_re]
      push_cast
      ring
    let t : Fin 3 → ℝ := fun i => Real.exp (turn i * (cutLog s).re) * ((η i s).re + A i)
    refine ⟨![t 0, t 2, t 1], funext fun i => ?_⟩
    rw [frame_apply, key i]
    fin_cases i <;> simp [index, t]
  · refine (isExpBelow_zero_iff.1 (isExpBelow_pi fun i => ?_)).2
    have h1 : IsExpBelow 0 fun w =>
        η i (Complex.exp w) * winding (turn i) (Complex.exp w) * line i := by
      have := (((hbη i).mul fun n => isExpBound_winding (turn i) n).mul
        fun n => isExpBound_const n (line i))
      exact this.mono (by linarith)
    fin_cases i
    · refine h1.congr fun w hw => ?_
      have := hue 0 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this, A]
      ring
    · refine h1.congr fun w hw => ?_
      have := hue 1 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this, turn, winding, line, A]
      ring
    · have hk : IsExpBelow 0 fun w => (A 2 : ℂ) * winding (turn 2) (Complex.exp w) * line 2 := by
        refine isExpBelow_of_bound (γ' := turn 2) (fun n => ?_)
          (show turn 2 < 0 by simp [turn])
        simpa using ((isExpBound_const n (A 2 : ℂ)).mul (isExpBound_winding (turn 2) n)).mul
          (isExpBound_const n (line 2))
      refine (h1.add hk).congr fun w hw => ?_
      have := hue 2 (mapsTo_exp_upperHalf hw)
      simp only at this
      simp [this]
      ring
  · funext z i
    by_cases hzU : z ∈ upperHalf
    · rw [dbarOperator_apply hus hzU]
      refine hsol i (fun v => u v i) (fun _ => (A i : ℂ)) contDiffOn_const (hue i) (fun v hv => ?_)
        z hzU
      simp [fderivWithin_const_apply]
    · rw [dbarOperator, if_neg (by rwa [puncturedHalf_none]), hz z hzU]
  · have h1 : (b : ℂ) ∈ upperHalf := by simp [upperHalf]
    have r1 := hre 1 b
    have r2 := hre 2 b
    fin_cases j <;>
      simp [form, formIndex, u, h1, winding_of_le_one _ hb, A, line, r1, r2]

/-- The values at a point of `[-1, 1]` frame the equation. -/
theorem isFraming {b : ℝ} (hb : ‖(b : ℂ)‖ ≤ 1) :
    SingularInstanton.Border.IsFraming
      (⟨0, 2, Fin.elim0, fun ξ j => form b j ξ, 0⟩ :
        SingularInstanton.Border (ℂ → Vec) (ℂ → Vec))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential)
      (discSections (Fin.elim0 : Fin 0 → ℝ) frame ![0, -I, 0])
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ)) := by
  refine ⟨fun j => j.elim0, fun i => form_mem (fun j => j.elim0) i, ?_, ?_, fun f hf y => ?_⟩
  · intro u _ v _
    funext l
    show form b l (u + v) = form b l u + form b l v
    simp [form]
  · intro r u _
    funext l
    show form b l (r • u) = r • form b l u
    simp [form]
  · obtain ⟨u, hu, hDu, hQu⟩ := exists_solution hb hf y
    refine ⟨(u, Fin.elim0), ⟨hu, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · simpa [SingularInstanton.Border.extend, SingularInstanton.Border.ψ] using hDu
      · funext l
        show form b l u + 0 = y l
        rw [add_zero, hQu l]
    · rintro ⟨u', q⟩ ⟨hu', heq⟩
      have e1 := congrArg Prod.fst heq
      have e2 := congrArg Prod.snd heq
      simp [SingularInstanton.Border.extend, SingularInstanton.Border.ψ] at e1
      refine Prod.ext (eq_of_equation hb hu' hu (fun z => ?_) fun j => ?_)
        (funext fun j => j.elim0)
      · rw [hDu, e1]
      · have h2 : form b j u' + 0 = y j := congrFun e2 j
        rw [add_zero] at h2
        exact h2.trans (hQu j).symm

/-! ### The end -/

variable {p : Space}

/-- The waist as a chord of the link with a fibre. -/
def chord (p : Space) : LinkChord waistKnot p :=
  ⟨waistChord.start, waistChord.length, waistChord.length_pos, Or.inl waistChord.start_mem,
    Or.inl waistChord.finish_mem⟩

theorem degree_chord : (chord p).degree = 0 := by
  rw [LinkChord.degree, dif_pos ⟨waistChord.start_mem, waistChord.finish_mem⟩]
  exact degree_waistChord

/-- For a fibre off the knot the boundary condition is, far out, that of the link. -/
theorem frame_eq (hp : ∀ s, waistKnot 0 s ≠ p) (s : ℝ) :
    (2 ≤ s → frame s = linkCondition waistKnot p flowStructure (chord p).finish) ∧
      (s ≤ -2 → frame s = linkCondition waistKnot p flowStructure (chord p).start) := by
  have hcond : ∀ x ∈ unitConormal waistKnot,
      linkCondition waistKnot p flowStructure x = coneCondition waistKnot flowStructure x := by
    rintro x ⟨t, ht, hx⟩
    have hne : x.1 ≠ p := fun e => hp t (ht.trans e)
    simp [linkCondition, coneCondition, linkFrame, hne]
  exact ⟨fun hs => (frame_eq_finish hs).trans (hcond _ waistChord.finish_mem).symm,
    fun hs => (frame_eq_start hs).trans (hcond _ waistChord.start_mem).symm⟩

/-- Far out the term of order zero is that of the cylinder over the chord. -/
theorem potential_eq {z : ℂ} (hz : z ∈ upperHalf) (hr : 3 ≤ ‖z‖) (v : Vec) :
    potential z v = ((starRingEnd ℂ) z)⁻¹ •
      linearPotential flowStructure ((chord p).cylinder true) endStrip (z.arg * I) v := by
  have hw : (z.arg : ℂ) * I ∈ endStrip := by
    simp [endStrip, Complex.arg_nonneg_iff.2 (show 0 ≤ z.im from hz), Complex.arg_le_pi]
  rw [show (chord p).cylinder true = fun w => chordCylinder waistChord (Real.pi * I - w) from rfl,
    linearPotential_flowStructure_turned waistChord hw]
  funext i
  simp [potential_apply, windingPotential_far _ hz hr]

theorem contDiff_frame : ContDiff ℝ ∞ frame := by
  refine contDiff_clm_apply_iff.2 fun v => contDiff_pi.2 fun i => ?_
  simp only [frame_apply]
  exact contDiff_const.mul (contDiff_const.mul (contDiff_lineDir _))

theorem linearIndependent_frame (s : ℝ) :
    LinearIndependent ℂ fun i => frame s (Pi.single i 1) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hne : ∀ i, line i * lineDir (turn i) s ≠ 0 := fun i =>
    mul_ne_zero (line_ne_zero i) (Complex.exp_ne_zero _)
  have g0 := congrFun hg 0
  have g1 := congrFun hg 2
  have g2 := congrFun hg 1
  simp [Fin.sum_univ_three, frame_apply, index, hne] at g0 g1 g2
  intro i
  fin_cases i <;> assumption

theorem contDiffOn_potential : ContDiffOn ℝ ∞ potential upperHalf := by
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_pi.2 fun i => ?_
  exact (contDiffOn_windingPotential _).mul contDiffOn_const

end KnotContact.WaistCocapping

end


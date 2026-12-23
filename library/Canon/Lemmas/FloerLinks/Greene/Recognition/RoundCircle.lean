/-
Linking numbers with a small circle of the sphere from windings.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.LinkingCircle

/-!
# Linking with a small circle

The sphere of `ℝ⁴` meets the plane `y₃ = 0`, `12 y₁ + 5 y₂ = 5` in the circle
`(12/13 cos t, 60/169 (1 + sin t), (25 - 144 sin t)/169, 0)`.  A boost of the sphere carries the
great circle `z = 0` to it, and its tube with it, on which `(12 y₁ + 5 y₂ - 5)/13 + i y₃` turns
once along the meridian.  So the phase of this function reads the linking with the circle.

## Main results

* `FloerLinks.Greene.roundCircle`, `FloerLinks.Greene.roundCircle_apply`: the circle.
* `FloerLinks.Greene.roundAngle`: the phase.
* `FloerLinks.Greene.hasLinking_roundCircle`: linking with it from the winding of the phase.
-/

open Metric Set Manifold3 Manifold3.TunnelFilling Manifold3.TunnelOne
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerLinks.Greene

open Knot.SphereTunnel (S3)

/-- The denominator of the boosted tube. -/
def roundScale (p : ℝ × ℂ) : ℝ := √(p.2.re ^ 2 + p.2.im ^ 2 + 1) + 5 / 13 * p.2.re

/-- The tube of the circle, in the ambient space. -/
def roundPoint (p : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (roundScale p)⁻¹ • !₂[12 / 13 * Real.cos p.1,
    12 / 13 * (p.2.re + 5 / 13 * √(p.2.re ^ 2 + p.2.im ^ 2 + 1) + 5 / 13 * Real.sin p.1),
    5 / 13 * (p.2.re + 5 / 13 * √(p.2.re ^ 2 + p.2.im ^ 2 + 1)) - 144 / 169 * Real.sin p.1,
    12 / 13 * p.2.im]

/-- The coordinate that vanishes on the circle. -/
def roundCoord (y : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.equivRealProdCLM.symm ((12 * y 1 + 5 * y 2 - 5) / 13, y 3)

/-- The opposite boost. -/
def ofRound (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  (1 - 5 / 13 * (12 / 13 * y 1 + 5 / 13 * y 2))⁻¹ • !₂[12 / 13 * y 1 + 5 / 13 * y 2 - 5 / 13,
    12 / 13 * y 3, 12 / 13 * y 0, 12 / 13 * (5 / 13 * y 1 - 12 / 13 * y 2)]

/-- The denominator is positive. -/
theorem roundScale_pos (p : ℝ × ℂ) : 0 < roundScale p := by
  have h : |p.2.re| < √(p.2.re ^ 2 + p.2.im ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_nonneg p.2.im])
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  unfold roundScale
  linarith

/-- The tube is smooth. -/
theorem contDiff_roundPoint : ContDiff ℝ ∞ roundPoint := by
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.cos p.1 := Real.contDiff_cos.comp contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.sin p.1 := Real.contDiff_sin.comp contDiff_fst
  have hM : ContDiff ℝ ∞ fun p : ℝ × ℂ => √(p.2.re ^ 2 + p.2.im ^ 2 + 1) :=
    (((ha.pow 2).add (hb.pow 2)).add contDiff_const).sqrt fun p => by positivity
  refine (((hM.add (contDiff_const.mul ha)).inv fun p => (roundScale_pos p).ne')).smul
    (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The tube lies on the sphere. -/
theorem roundPoint_mem (p : ℝ × ℂ) :
    roundPoint p ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  have hD := roundScale_pos p
  rw [mem_sphere_zero_iff_norm, roundPoint, norm_smul, norm_inv, Real.norm_of_nonneg hD.le,
    inv_mul_eq_one₀ hD.ne', eq_comm]
  refine (sq_eq_sq₀ (norm_nonneg _) hD.le).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, roundScale]
  simp
  linear_combination (144 / 169) * Real.sin_sq_add_cos_sq p.1 -
    (144 / 169) * Real.sq_sqrt (show 0 ≤ p.2.re ^ 2 + p.2.im ^ 2 + 1 by positivity)

/-- The denominator of the opposite boost along the tube. -/
theorem ofRound_denom (p : ℝ × ℂ) :
    1 - 5 / 13 * (12 / 13 * roundPoint p 1 + 5 / 13 * roundPoint p 2) =
      144 / 169 * √(p.2.re ^ 2 + p.2.im ^ 2 + 1) / roundScale p := by
  have hD := (roundScale_pos p).ne'
  simp [roundPoint]
  field_simp
  rw [roundScale]
  ring

/-- The opposite boost carries the tube to that of the great circle `z = 0`. -/
theorem ofRound_roundPoint (p : ℝ × ℂ) : ofRound (roundPoint p) = linePoint 0 p := by
  have hD := (roundScale_pos p).ne'
  have hM : √(p.2.re ^ 2 + p.2.im ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [ofRound, ofRound_denom]
  ext i
  fin_cases i <;>
    simp [roundPoint, linePoint, lineVec, windingPoint, doubledPoint, doubledVec,
      show (2 : ℝ) * (p.1 / 2) = p.1 by ring] <;>
    field_simp <;> (try rw [roundScale]) <;> ring

/-- The tube is injective up to the period. -/
theorem roundPoint_injective {p q : ℝ × ℂ} (h : roundPoint p = roundPoint q) :
    p.2 = q.2 ∧ ∃ m : ℤ, p.1 - q.1 = m * (2 * π) :=
  linePoint_injective 0 (by rw [← ofRound_roundPoint, h, ofRound_roundPoint])

/-- The tube has period `2π`. -/
theorem periodic_roundPoint (t : ℝ) (v : ℂ) : roundPoint (t + 2 * π, v) = roundPoint (t, v) := by
  simp [roundPoint, roundScale]

/-- The tube is an immersion. -/
theorem fderiv_roundPoint_injective (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ roundPoint p) := by
  have hden : 1 - 5 / 13 * (12 / 13 * roundPoint p 1 + 5 / 13 * roundPoint p 2) ≠ 0 := by
    have hD := roundScale_pos p
    rw [ofRound_denom]
    positivity
  have hd : DifferentiableAt ℝ ofRound (roundPoint p) := by
    have h : ∀ i, DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 4) => y i) (roundPoint p) :=
      fun i => Knot.SphereTube.differentiable_coord i _
    refine ((((h 1).const_mul _).add ((h 2).const_mul _)).const_mul _ |>.const_sub _ |>.inv
      hden).smul (differentiableAt_euclidean.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hchain := fderiv_comp p hd (contDiff_roundPoint.differentiable (by simp) p)
  rw [show ofRound ∘ roundPoint = linePoint 0 from funext ofRound_roundPoint] at hchain
  have hi := fderiv_linePoint_injective 0 p
  rw [hchain, ContinuousLinearMap.coe_comp] at hi
  exact hi.of_comp

/-- The tube in the sphere. -/
def roundMap : ℝ × ℂ → S3 :=
  Set.codRestrict roundPoint _ roundPoint_mem

/-- The tube is smooth as a map to the sphere. -/
theorem contMDiff_roundMap :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ roundMap :=
  Knot.SphereTube.contMDiff_codRestrict contDiff_roundPoint _

/-- The circle, run once. -/
def roundCircle : Knot.Link (𝓡 3) S3 1 where
  toFun _ t := roundMap (t, 0)
  contMDiff' _ := Knot.Tube.contMDiff_comp_curve contMDiff_roundMap contDiff_id contDiff_const
  periodic' _ t := Subtype.ext (periodic_roundPoint t 0)
  mfderiv_ne_zero' _ t :=
    Knot.Tube.mfderiv_comp_ne_zero contMDiff_roundMap (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero)
      (Knot.SphereTube.mfderiv_codRestrict_injective contDiff_roundPoint _ _
        (fderiv_roundPoint_injective _))
  injective' _ _ _ _ h :=
    ⟨Subsingleton.elim _ _, (roundPoint_injective (congrArg Subtype.val h)).2⟩

/-- The points of the circle. -/
theorem roundCircle_apply (t : ℝ) :
    (roundCircle 0 t).1 = !₂[12 / 13 * Real.cos t, 60 / 169 * (1 + Real.sin t),
      (25 - 144 * Real.sin t) / 169, 0] := by
  show roundPoint (t, 0) = _
  ext i
  fin_cases i <;> simp [roundPoint, roundScale] <;> ring

/-- Its tube. -/
def roundTube : Knot.Tube roundCircle where
  toFun _ p := roundMap p
  contMDiff' _ := contMDiff_roundMap
  periodic' _ t v := Subtype.ext (periodic_roundPoint t v)
  mfderiv_injective' _ p :=
    Knot.SphereTube.mfderiv_codRestrict_injective contDiff_roundPoint _ _
      (fderiv_roundPoint_injective p)
  injective' i j _ _ _ _ h :=
    ⟨Subsingleton.elim i j, roundPoint_injective (congrArg Subtype.val h)⟩
  core' _ _ := rfl

/-- The coordinate on the tube. -/
theorem roundCoord_roundPoint (p : ℝ × ℂ) : roundCoord (roundPoint p) =
    (12 / 13 / roundScale p) • Complex.equivRealProdCLM.symm (12 / 13 * p.2.re, p.2.im) := by
  have hD := (roundScale_pos p).ne'
  rw [roundCoord, ← map_smul]
  congr 1
  refine Prod.ext ?_ ?_
  · simp [roundPoint]
    field_simp
    rw [roundScale]
    ring
  · simp [roundPoint]
    field_simp

/-- A point is on the circle exactly where the coordinate vanishes. -/
theorem mem_carrier_roundCircle_iff (y : S3) :
    y ∈ roundCircle.carrier ↔ roundCoord y.1 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    show roundCoord (roundPoint (t, 0)) = 0
    rw [roundCoord_roundPoint]
    simp
  · intro h
    rw [roundCoord, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective,
      Prod.mk_eq_zero] at h
    obtain ⟨h1, h3⟩ := h
    have hs := EuclideanSpace.real_norm_sq_eq y.1
    rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, h3] at hs
    set w : ℂ := ⟨13 / 12 * y.1 0, 13 / 12 * (5 / 13 * y.1 1 - 12 / 13 * y.1 2)⟩ with hw
    have hn : ‖w‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) one_pos.le, Complex.sq_norm, Complex.normSq_apply, hw]
      linear_combination (-169 / 144) * hs -
        (169 / 144) * ((12 * y.1 1 + 5 * y.1 2 + 5) / 13) * h1
    have he : Complex.exp (Complex.arg w * Complex.I) = w := by
      simpa [hn] using Complex.norm_mul_exp_arg_mul_I w
    have hc := congrArg Complex.re he
    have hsn := congrArg Complex.im he
    rw [Complex.exp_ofReal_mul_I_re] at hc
    rw [Complex.exp_ofReal_mul_I_im] at hsn
    simp only [hw] at hc hsn
    refine mem_iUnion.2 ⟨0, Complex.arg w, Subtype.ext ?_⟩
    rw [roundCircle_apply]
    ext i
    fin_cases i <;> simp [h3] <;> linarith

/-- The phase of the coordinate off the circle. -/
def roundAngle : C(roundCircle.complement, Circle) where
  toFun y := ⟨(‖roundCoord y.1.1‖ : ℂ)⁻¹ * roundCoord y.1.1, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 fun h => y.2 ((mem_carrier_roundCircle_iff _).2 h)⟩
  continuous_toFun := by
    have h : ∀ i, Continuous fun y : roundCircle.complement => y.1.1 i := fun i =>
      (Knot.SphereTube.differentiable_coord i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hc : Continuous fun y : roundCircle.complement => roundCoord y.1.1 :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (((((h 1).const_mul 12).add ((h 2).const_mul 5)).sub continuous_const).div_const 13
          |>.prodMk (h 3))
    exact Continuous.subtype_mk (((Complex.continuous_ofReal.comp hc.norm).inv₀ fun y =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun h =>
        y.2 ((mem_carrier_roundCircle_iff _).2 h))).mul hc) _

/-- The tube is positive. -/
theorem preservesOrientation_roundTube :
    roundTube.PreservesOrientation (Manifold.sphereOrientation 3) := by
  refine (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨(0, 0), ?_⟩
  show 0 < (Matrix.of fun (a b : Fin 4) => (![roundPoint (0, 0),
    fderiv ℝ roundPoint (0, 0) (1, 0), fderiv ℝ roundPoint (0, 0) (0, 1),
    fderiv ℝ roundPoint (0, 0) (0, Complex.I)] a) b).det
  have hline : ∀ (v : ℝ × ℂ) (i : Fin 4) (g : ℝ),
      HasDerivAt (fun s : ℝ => roundPoint (s • v) i) g 0 →
        fderiv ℝ roundPoint (0, 0) v i = g := by
    intro v i g hg
    have h := Knot.SphereTube.hasDerivAt_line
      (contDiff_roundPoint.differentiable (by simp) ((0 : ℝ), (0 : ℂ))) v i
    simp only [show ((0 : ℝ), (0 : ℂ)) = (0 : ℝ × ℂ) from rfl, zero_add] at h
    exact h.unique hg
  have hM : HasDerivAt (fun s : ℝ => √(s ^ 2 + 1)) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).add_const (1 : ℝ)).sqrt (by norm_num)
  have cv : ∀ {f g : ℝ → ℝ} {a b : ℝ}, HasDerivAt f a 0 → (∀ s, g s = f s) → a = b →
      HasDerivAt g b 0 := fun h e e' => e' ▸ funext e ▸ h
  have h₁ : ∀ i, fderiv ℝ roundPoint (0, 0) (1, 0) i = ![0, 60 / 169, -144 / 169, 0] i := by
    refine fun i => hline _ i _ ?_
    fin_cases i
    · simpa [roundPoint, roundScale] using (hasDerivAt_id (0 : ℝ)).cos.const_mul (12 / 13)
    · exact cv ((((hasDerivAt_id (0 : ℝ)).sin.const_mul (5 / 13)).const_add (5 / 13)).const_mul
        (12 / 13 : ℝ))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv
        (((hasDerivAt_id (0 : ℝ)).sin.const_mul (144 / 169)).const_sub (5 / 13 * (5 / 13) : ℝ))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · simpa [roundPoint, roundScale] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hN : HasDerivAt (fun s : ℝ => (√(s ^ 2 + 1) + 5 / 13 * s)⁻¹) (-(5 / 13)) 0 := by
    exact cv ((hM.add ((hasDerivAt_id (0 : ℝ)).const_mul (5 / 13))).inv (by simp))
      (fun s => by simp) (by simp)
  have h₂ : ∀ i, fderiv ℝ roundPoint (0, 0) (0, 1) i =
      ![-60 / 169, 12 / 13 * (144 / 169), 5 / 13 * (144 / 169), 0] i := by
    refine fun i => hline _ i _ ?_
    fin_cases i
    · exact cv (hN.mul_const (12 / 13 : ℝ))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv (hN.mul (((hasDerivAt_id (0 : ℝ)).add (hM.const_mul (5 / 13))).const_mul (12 / 13)))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv (hN.mul (((hasDerivAt_id (0 : ℝ)).add (hM.const_mul (5 / 13))).const_mul (5 / 13)))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · simpa [roundPoint, roundScale] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hI : HasDerivAt (fun s : ℝ => (√(s ^ 2 + 1))⁻¹) 0 0 := by
    exact cv (hM.inv (by norm_num)) (fun s => rfl) (by norm_num)
  have h₃ : ∀ i, fderiv ℝ roundPoint (0, 0) (0, Complex.I) i = ![0, 0, 0, 12 / 13] i := by
    refine fun i => hline _ i _ ?_
    fin_cases i
    · exact cv (hI.mul_const (12 / 13 : ℝ))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv (hI.mul ((hM.const_mul (5 / 13)).const_mul (12 / 13)))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv (hI.mul ((hM.const_mul (5 / 13)).const_mul (5 / 13)))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
    · exact cv (hI.mul ((hasDerivAt_id (0 : ℝ)).const_mul (12 / 13 : ℝ)))
        (fun s => by simp [roundPoint, roundScale]) (by norm_num)
  rw [Knot.Tube.det_rows]
  simp [h₁, h₂, h₃, roundPoint, roundScale]
  norm_num

/-- The phase winds once on the meridian. -/
theorem roundAngle_meridian (μ : ℝ → roundCircle.complement)
    (hμ : ∀ t, (μ t : S3) = roundTube 0 (0, Complex.exp ((t : ℂ) * Complex.I))) :
    HasWinding (fun t => roundAngle (μ t)) 1 := by
  let q : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm
    (12 / 13 * Real.cos t ^ 2 + Real.sin t ^ 2, Real.cos t * Real.sin t / 13)
  have hre : ∀ t, 0 < (q t).re := fun t => by
    simp [q]
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  refine ⟨fun t => t + Complex.arg (q t), continuous_id.add (continuous_iff_continuousAt.2
    fun t => (Complex.continuousAt_arg (Or.inl (hre t))).comp
      (by fun_prop)), fun t => Subtype.ext ?_, by simp [q]; ring⟩
  obtain ⟨c, hc, h⟩ : ∃ c : ℝ, 0 < c ∧
      roundCoord (μ t).1.1 = c • (Complex.exp (t * Complex.I) * q t) := by
    refine ⟨12 / 13 / roundScale (0, Complex.exp (t * Complex.I)),
      div_pos (by norm_num) (roundScale_pos _), ?_⟩
    rw [hμ t]
    show roundCoord (roundPoint _) = _
    rw [roundCoord_roundPoint]
    congr 1
    refine Complex.ext ?_ ?_ <;>
      simp [q, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      [linear_combination -(12 / 13 * Real.cos t) * Real.sin_sq_add_cos_sq t;
        linear_combination -Real.sin t * Real.sin_sq_add_cos_sq t]
  have hq : q t ≠ 0 := fun h => (hre t).ne' (by rw [h]; rfl)
  show (Circle.exp (t + Complex.arg (q t)) : ℂ) = (‖roundCoord (μ t).1.1‖ : ℂ)⁻¹ * _
  rw [h, norm_smul, Real.norm_of_nonneg hc.le, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.real_smul, Circle.coe_exp]
  conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (q t)]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, norm_mul, Complex.norm_real, norm_norm,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.2 hc.ne', Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq)]

/-- The circle misses the pole. -/
theorem roundCircle_ne_spherePole (t : ℝ) : roundCircle 0 t ≠ Knot.spherePole := fun h => by
  have := congrArg (fun y : S3 => y.1 3) h
  simp [roundCircle_apply, Knot.spherePole] at this

/-- **Linking with the circle**: the winding of the phase along the knot. -/
theorem hasLinking_roundCircle {k : Knot.Link (𝓡 3) S3 1}
    (hk : ∀ t, k 0 t ≠ Knot.spherePole) (hoff : ∀ s, k 0 s ∉ roundCircle.carrier) {d : ℤ}
    (hd : HasWinding (fun s => roundAngle ⟨k 0 s, hoff s⟩) d) :
    HasLinking k (roundCircle 0) d :=
  hasLinking_of_hasWinding hk roundCircle_ne_spherePole hoff preservesOrientation_roundTube
    roundAngle_meridian hd

end FloerLinks.Greene

end

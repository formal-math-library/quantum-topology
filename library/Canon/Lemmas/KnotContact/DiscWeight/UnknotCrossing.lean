/-
The intersections of the discs of the round circle with the rays over the skew lines.
-/
import Canon.Lemmas.KnotContact.DiscWeight.LineField
import Canon.Lemmas.KnotContact.DiscWeight.UnknotDisc
import Canon.Lemmas.KnotContact.DualField.RaySign

/-!
# Boundaries and intersections of the discs of the round circle

Of the four discs over a diameter one meets the rays over the directions of the skew lines, in one
point and with the sign `1`.

## Main results

* `KnotContact.tendsto_discLift`: the ends of the boundary in coordinates of the lift.
* `KnotContact.transverse_discInterior`, `KnotContact.intersectionNumber_discInterior`: the
  intersections.
-/

open Set Filter
open scoped RealInnerProductSpace ContDiff Manifold Topology
open Complex (I)

noncomputable section

namespace KnotContact

variable {δ σ : ℝ}

/-! ### The boundary -/

theorem tendsto_liftedNorm : Tendsto (fun x : ℝ => x / liftedNorm x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => turningCos x) atTop (𝓝 1) := by
  have h1 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 1) :
      Tendsto (fun x : ℝ => (f x⁻¹)⁻¹) atTop (𝓝 1) := by
    have := ((hf.tendsto 0).comp tendsto_inv_atTop_zero).inv₀ (by rw [h0]; exact one_ne_zero)
    simpa [h0] using this
  constructor
  · refine (h1 (f := fun y => √(1 + y ^ 2)) (by fun_prop) (by simp)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [liftedNorm_eq (by exact_mod_cast hx.ne'), Complex.norm_real, Real.norm_of_nonneg hx.le]
    field_simp
  · refine (h1 contDiff_turningRoot.continuous (by simp [turningRoot])).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [turningCos_eq (by exact_mod_cast hx.ne'), Complex.norm_real, Real.norm_of_nonneg hx.le,
      Complex.ofReal_re, div_self hx.ne', one_div]

theorem tendsto_liftedNorm_atBot : Tendsto (fun x : ℝ => x / liftedNorm x) atBot (𝓝 (-1)) ∧
    Tendsto (fun x : ℝ => turningCos x) atBot (𝓝 (-1)) := by
  have h {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 1)) (h1 : ∀ x, f (-x) = -f x) :
      Tendsto f atBot (𝓝 (-1)) := by
    refine (hf.comp tendsto_neg_atBot_atTop).neg.congr fun x => ?_
    simp [h1]
  exact ⟨h tendsto_liftedNorm.1 fun x => by simp [liftedNorm, neg_div],
    h tendsto_liftedNorm.2 fun x => by simp [turningCos, liftedNorm, neg_div]⟩

/-- The boundary of the disc in coordinates of the lift. -/
def discLift (δ σ x : ℝ) : Fin 2 → ℝ :=
  ![discParameter δ x, discTurn σ x]

theorem continuous_discLift (δ σ : ℝ) : Continuous (discLift δ σ) := by
  have hc : Continuous fun x : ℝ => liftedNorm x :=
    (continuous_const.add (continuous_norm.comp Complex.continuous_ofReal |>.pow 2)).sqrt
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.mul (Real.continuous_arccos.comp
      (continuous_id.div hc fun x => (liftedNorm_pos x).ne'))
  · exact continuous_const.sub (continuous_const.mul (Real.continuous_arcsin.comp
      (contDiff_turningCos.continuous.comp Complex.continuous_ofReal)))

/-- The ends of the boundary. -/
theorem tendsto_discLift (δ σ : ℝ) :
    Tendsto (discLift δ σ) atTop (𝓝 ![0, (1 / 2 - σ) * Real.pi]) ∧
      Tendsto (discLift δ σ) atBot (𝓝 ![δ * Real.pi, Real.pi / 2]) := by
  have ht {l : Filter ℝ} {s t : ℝ} (hs : Tendsto (fun x : ℝ => x / liftedNorm x) l (𝓝 s))
      (ht : Tendsto (fun x : ℝ => turningCos x) l (𝓝 t)) :
      Tendsto (discLift δ σ) l
        (𝓝 ![δ * Real.arccos s, (1 - σ) / 2 * Real.pi - σ * Real.arcsin t]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · exact ((Real.continuous_arccos.tendsto s).comp hs).const_mul δ
    · exact (((Real.continuous_arcsin.tendsto t).comp ht).const_mul σ).const_sub _
  constructor
  · convert ht tendsto_liftedNorm.1 tendsto_liftedNorm.2 using 3 <;> simp
    ring
  · convert ht tendsto_liftedNorm_atBot.1 tendsto_liftedNorm_atBot.2 using 3 <;> simp
    ring

/-! ### The intersection with the skew lines -/

theorem lineBase_add (q : Space) : lineBase q + q 2 • lineField q = q := by
  have h : 1 + q 2 ^ 2 ≠ 0 := by positivity
  ext i
  fin_cases i
  · simp [lineField, lineBase]
    field_simp
    ring
  · simp [lineField, lineBase]
    field_simp
    ring
  · simp [lineField, lineBase]

theorem inner_lineBase (q : Space) : ⟪lineBase q, lineField q⟫ = 0 := by
  have h : lineBase q = !₂[lineBase q 0, lineBase q 1, 0] := by
    ext i
    fin_cases i <;> simp [lineBase]
  rw [h, lineField, inner_vec]
  ring

theorem norm_lineField_sq (q : Space) : ‖lineField q‖ ^ 2 = 1 + ‖lineBase q‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [lineField, lineBase]
  ring

/-- The rays over the directions of the skew lines. -/
def lineRay (b : ℝ × Space) : Phase :=
  (b.2, Real.exp b.1 • lineField b.2)

theorem lineField_ne_zero (q : Space) : lineField q ≠ 0 := fun h => by
  simpa [lineField] using congrArg (fun v : Space => v 2) h

/-- The rays over the skew lines in the coordinates of the quadric. -/
theorem quadricPoint_lineRay (b : ℝ × Space) (i : Fin 3) : quadricPoint (lineRay b) i =
    (lineField b.2 i : ℝ) + (lineBase b.2 i : ℝ) * I := by
  have h0 : lineField b.2 ≠ 0 := lineField_ne_zero b.2
  have h1 := norm_ne_zero_iff.2 h0
  have hd : direction (lineRay b) = ‖lineField b.2‖⁻¹ • lineField b.2 := by
    rw [direction, lineRay, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, smul_smul]
    congr 1
    field_simp
  have hl : ⟪b.2, lineField b.2⟫ = b.2 2 * ‖lineField b.2‖ ^ 2 := by
    nth_rw 1 [← lineBase_add b.2]
    rw [inner_add_left, inner_lineBase, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_add]
  have hf : foot (lineRay b) = lineBase b.2 := by
    rw [foot, level, hd, real_inner_smul_right, show (lineRay b).1 = b.2 from rfl, hl,
      smul_smul]
    nth_rw 1 [← lineBase_add b.2]
    rw [add_sub_assoc, add_eq_left, ← sub_smul]
    field_simp
    simp
  rw [quadricPoint, hf, hd, ← norm_lineField_sq, Real.sqrt_sq (norm_nonneg _), PiLp.smul_apply,
    smul_eq_mul, mul_inv_cancel_left₀ h1]

theorem mem_upperHalf_exp (a : ℝ × ℝ) : (⟨a.1, Real.exp a.2⟩ : ℂ) ∈ upperHalf :=
  (Real.exp_pos a.2).le

theorem discRoot_I : discRoot I = 1 := by
  refine discRoot_eq (by simp [upperHalf]) (by simp) ?_
  rw [← two_mul, div_self (by simp), one_pow]

/-- The disc on the open half plane. -/
def discInterior (δ σ : ℝ) (a : ℝ × ℝ) : Phase :=
  discMap δ σ ⟨a.1, Real.exp a.2⟩

/-- Only the disc with the two positive signs meets the rays, and only at `i`. -/
theorem eq_of_discInterior_eq_lineRay (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) {a : ℝ × ℝ}
    {b : ℝ × Space} (h : discInterior δ σ a = lineRay b) : δ = 1 ∧ σ = 1 ∧ a = 0 := by
  have hz := mem_upperHalf_exp a
  set z : ℂ := ⟨a.1, Real.exp a.2⟩ with hzdef
  have h1 : quadricPoint (lineRay b) = discPoint δ σ z := by
    rw [← h]
    exact (quadricCovector_coordinates (sum_discPoint_sq hδ hσ hz) _).2.1
  have h2 (i : Fin 3) := (congrFun h1 i).symm.trans (quadricPoint_lineRay b i)
  have e0 := h2 0
  have e1 := h2 1
  have e2 := h2 2
  have hi := add_I_ne_zero hz
  simp only [discPoint, lineField, Matrix.cons_val, PiLp.toLp_apply] at e0 e1 e2
  have e3 : z = δ * I := by
    have e4 : -z / (z + I) = I * (-δ / (z + I)) := by
      rw [e0, e1]
      push_cast
      linear_combination -(lineBase b.2 1 : ℂ) * Complex.I_sq
    field_simp at e4
    linear_combination -e4
  have h3 : Real.exp a.2 = δ := by simpa [hzdef] using congrArg Complex.im e3
  have h4 : δ = 1 := (sq_eq_one_iff.1 hδ).resolve_right fun h => by
    linarith [Real.exp_pos a.2]
  have h5 : a.1 = 0 := by simpa [hzdef] using congrArg Complex.re e3
  have h6 : a.2 = 0 := by rwa [h4, Real.exp_eq_one_iff] at h3
  rw [e3, h4, Complex.ofReal_one, one_mul, discRoot_I] at e2
  refine ⟨h4, ?_, Prod.ext h5 h6⟩
  have := congrArg Complex.re e2
  simpa [lineBase] using this

/-- The derivative of the field of directions, given by linear equations. -/
theorem fderiv_lineField (q p : Space) :
    fderiv ℝ lineField q p 1 + fderiv ℝ lineField q p 0 * q 2 + lineField q 0 * p 2 = p 0 ∧
      -fderiv ℝ lineField q p 0 + fderiv ℝ lineField q p 1 * q 2 + lineField q 1 * p 2 = p 1 ∧
      fderiv ℝ lineField q p 2 = 0 := by
  have hl := (contDiff_lineField.differentiable (by simp) q).hasFDerivAt
  have hγ : HasDerivAt (fun s : ℝ => q + s • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add q
  have hi {f : ℝ → Space} {f' : Space} (hf : HasDerivAt f f' 0) (i : Fin 3) :
      HasDerivAt (fun s => f s i) (f' i) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hf
  have hw := hl.comp_hasDerivAt_of_eq 0 hγ (by simp)
  have e (x : Space) : lineField x 1 + lineField x 0 * x 2 = x 0 ∧
      -lineField x 0 + lineField x 1 * x 2 = x 1 := by
    have h0 := congrArg (fun v : Space => v 0) (lineBase_add x)
    have h1 := congrArg (fun v : Space => v 1) (lineBase_add x)
    simp [lineField] at h0 h1 ⊢
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hi hw 1).add ((hi hw 0).mul (hi hγ 2))).unique
      ((hi hγ 0).congr_of_eventuallyEq (.of_forall fun s => (e (q + s • p)).1))
    simpa [add_assoc] using h
  · have h := ((hi hw 0).neg.add ((hi hw 1).mul (hi hγ 2))).unique
      ((hi hγ 1).congr_of_eventuallyEq (.of_forall fun s => (e (q + s • p)).2))
    simpa [add_assoc] using h
  · exact (hi hw 2).unique ((hasDerivAt_const 0 (1 : ℝ)).congr_of_eventuallyEq
      (.of_forall fun s => rfl))

theorem I_mem_upperHalf : I ∈ upperHalf := by simp [upperHalf]

theorem upperHalf_mem_nhds_I : upperHalf ∈ 𝓝 I := upperHalf_mem_nhds (by simp)

theorem hasDerivAt_discPoint_I :
    HasDerivAt (discPoint 1 1) ![I / 4, -1 / 4, I / 4] I := by
  have hi : I + I ≠ 0 := by simp [← two_mul]
  have hI : (I + I) ^ 2 = -4 := by linear_combination 4 * Complex.I_sq
  have h1 : HasDerivAt (fun z : ℂ => z + I) 1 I := (hasDerivAt_id I).add_const I
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine ((hasDerivAt_id I).neg.div h1 hi).congr_deriv ?_
    rw [hI]
    simp
  · refine ((hasDerivAt_const I (-((1 : ℝ) : ℂ))).div h1 hi).congr_deriv ?_
    rw [hI]
    simp
    ring
  · have h2 : HasDerivAt (fun z : ℂ => 2 * I / (z + I)) (I / 2) I := by
      refine ((hasDerivAt_const I (2 * I)).div h1 hi).congr_deriv ?_
      rw [hI]
      ring
    have h3 : 2 * I / (I + I) = 1 := by rw [← two_mul, div_self (by simp)]
    refine (((h2.clog (by simp [h3])).div_const 2).cexp.const_mul ((1 : ℝ) : ℂ)).congr_deriv ?_
    simp [h3]
    ring

theorem realPart_discPoint_I : realPart (discPoint 1 1 I) = !₂[-1 / 2, 0, 1] ∧
    imaginaryPart (discPoint 1 1 I) = !₂[0, 1 / 2, 0] := by
  have h (c : ℂ) : c / (I + I) = -(c * I) / 2 := by
    rw [← two_mul, div_eq_div_iff (by simp) two_ne_zero]
    linear_combination 2 * c * Complex.I_sq
  have h0 : discPoint 1 1 I = ![((-1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ) * I, (1 : ℝ)] := by
    rw [discPoint, h, h, discRoot_I]
    funext i
    fin_cases i
    · simp
    · simp
      ring
    · simp
  constructor <;> ext i <;> rw [h0] <;> fin_cases i <;> simp [realPart, imaginaryPart]

/-- The direction at which the disc meets the rays. -/
def meetVector : Space :=
  !₂[-1 / 2, 0, 1]

/-- The position along its line of the point at which the disc meets the rays. -/
def meetHeight : ℝ :=
  (discHeight I).im * ‖meetVector‖⁻¹

/-- The length of the covector at which the disc meets the rays, in units of the direction. -/
def meetScale : ℝ :=
  Real.exp ((discHeight I).re + ‖meetVector‖) * ‖meetVector‖⁻¹

theorem norm_meetVector_pos : 0 < ‖meetVector‖ :=
  norm_pos_iff.2 fun h => by simpa [meetVector] using congrArg (fun v : Space => v 2) h

theorem meetScale_pos : 0 < meetScale :=
  mul_pos (Real.exp_pos _) (inv_pos.2 norm_meetVector_pos)

theorem discMap_I : discMap 1 1 I =
    (meetHeight • meetVector + !₂[0, 1 / 2, 0], meetScale • meetVector) := by
  rw [discMap, quadricCovector, realPart_discPoint_I.1, realPart_discPoint_I.2, smul_smul,
    smul_smul]
  rfl

/-- The velocity of a curve in the disc through the point at which it meets the rays. -/
theorem exists_hasDerivAt_discMap {z : ℝ → ℂ} {c : ℂ} (hz : HasDerivAt z c 0) (h0 : z 0 = I) :
    ∃ l r : ℝ, HasDerivAt (fun s => discMap 1 1 (z s))
      (l • meetVector + meetHeight • !₂[-c.im / 4, -c.re / 4, -c.im / 4] +
          !₂[c.re / 4, -c.im / 4, c.re / 4],
        r • meetVector + meetScale • !₂[-c.im / 4, -c.re / 4, -c.im / 4]) 0 := by
  have hW : HasDerivAt (fun s => discPoint 1 1 (z s)) (c • ![I / 4, -1 / 4, I / 4]) 0 :=
    hasDerivAt_discPoint_I.scomp_of_eq 0 hz h0.symm
  have hre (i : Fin 3) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.1 hW i)
  have him (i : Fin 3) := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.1 hW i)
  have hR : HasDerivAt (fun s => realPart (discPoint 1 1 (z s)))
      !₂[-c.im / 4, -c.re / 4, -c.im / 4] 0 := by
    have e : (fun s => realPart (discPoint 1 1 (z s))) = fun s => !₂[(discPoint 1 1 (z s) 0).re,
        (discPoint 1 1 (z s) 1).re, (discPoint 1 1 (z s) 2).re] := by
      funext s
      ext i
      fin_cases i <;> rfl
    rw [e]
    refine (hasDerivAt_vec (hre 0) (hre 1) (hre 2)).congr_deriv ?_
    ext i
    fin_cases i <;> simp <;> ring
  have hJ : HasDerivAt (fun s => imaginaryPart (discPoint 1 1 (z s)))
      !₂[c.re / 4, -c.im / 4, c.re / 4] 0 := by
    have e : (fun s => imaginaryPart (discPoint 1 1 (z s))) = fun s =>
        !₂[(discPoint 1 1 (z s) 0).im, (discPoint 1 1 (z s) 1).im, (discPoint 1 1 (z s) 2).im] := by
      funext s
      ext i
      fin_cases i <;> rfl
    rw [e]
    refine (hasDerivAt_vec (him 0) (him 1) (him 2)).congr_deriv ?_
    ext i
    fin_cases i <;> simp <;> ring
  have hH : DifferentiableAt ℝ (fun s => discHeight (z s)) 0 := by
    refine DifferentiableAt.comp (g := discHeight) 0 ?_ hz.differentiableAt
    rw [h0]
    exact (exists_unknotHeight.choose_spec.1.contDiffAt upperHalf_mem_nhds_I).differentiableAt
      (by simp)
  have hn : DifferentiableAt ℝ (fun s => ‖realPart (discPoint 1 1 (z s))‖) 0 := by
    refine hR.differentiableAt.norm ℝ ?_
    rw [h0, realPart_discPoint_I.1]
    exact norm_pos_iff.1 norm_meetVector_pos
  have hn0 : ‖realPart (discPoint 1 1 (z 0))‖ ≠ 0 := by
    rw [h0, realPart_discPoint_I.1]
    exact norm_meetVector_pos.ne'
  obtain ⟨l, hl⟩ : ∃ l, HasDerivAt (fun s => (discHeight (z s)).im *
      ‖realPart (discPoint 1 1 (z s))‖⁻¹) l 0 :=
    ⟨_, ((Complex.imCLM.differentiableAt.comp 0 hH).mul (hn.inv hn0)).hasDerivAt⟩
  obtain ⟨r, hr⟩ : ∃ r, HasDerivAt (fun s => Real.exp ((discHeight (z s)).re +
      ‖realPart (discPoint 1 1 (z s))‖) * ‖realPart (discPoint 1 1 (z s))‖⁻¹) r 0 :=
    ⟨_, (((Complex.reCLM.differentiableAt.comp 0 hH).add hn).exp.mul (hn.inv hn0)).hasDerivAt⟩
  refine ⟨l, r, ?_⟩
  have key := ((hl.smul hR).add hJ).prodMk (hr.smul hR)
  simp only [h0, realPart_discPoint_I.1] at key
  refine (key.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv ?_
  · simp [discMap, quadricCovector, smul_smul]
  · rw [add_comm (l • _), add_comm (r • _)]
    rfl

/-- The point of the 4-cycle at which the disc meets it. -/
def meetPoint : ℝ × Space :=
  (Real.log meetScale, meetHeight • meetVector + !₂[0, 1 / 2, 0])

theorem meetPoint_apply : meetPoint.2 2 = meetHeight ∧ lineField meetPoint.2 = meetVector := by
  have h : 1 + meetHeight ^ 2 ≠ 0 := by positivity
  refine ⟨by simp [meetPoint, meetVector], ?_⟩
  ext i
  fin_cases i
  · simp [lineField, lineBase, meetPoint, meetVector]
    field_simp
    ring
  · simp [lineField, lineBase, meetPoint, meetVector]
    left
    ring
  · simp [lineField, meetVector]

theorem discInterior_zero : discInterior 1 1 0 = lineRay meetPoint := by
  have hI : (⟨0, Real.exp 0⟩ : ℂ) = I := by simp [Complex.ext_iff]
  rw [discInterior, Prod.fst_zero, Prod.snd_zero, hI, discMap_I, lineRay, meetPoint_apply.2,
    meetPoint, Real.exp_log meetScale_pos]

theorem eq_vec {v : Space} {a b c : ℝ} (h0 : v 0 = a) (h1 : v 1 = b) (h2 : v 2 = c) :
    v = !₂[a, b, c] := by
  ext i
  fin_cases i
  exacts [h0, h1, h2]

/-- The sign with which the disc with the two positive signs meets the rays of a field `w` that is
`meetVector` at their common point.  The derivative of `w` there is that of the skew lines, stretched
by `t` in the first coordinate. -/
theorem intersectionSign_discInterior_of_hasFDerivAt
    {o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space))}
    (ho : o = (Manifold.Orientation.euclidean 3).toFun 0) {w : Space → Space}
    {w' : Space →L[ℝ] Space} {t : ℝ} (hw : HasFDerivAt w w' meetPoint.2)
    (h0 : w meetPoint.2 = meetVector)
    (hw' : ∀ p, w' p = !₂[t * fderiv ℝ lineField meetPoint.2 p 0,
      fderiv ℝ lineField meetPoint.2 p 1, 0]) :
    Manifold.intersectionSign
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod o))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (o.prod o))
      (discInterior 1 1) (fun b => (b.2, Real.exp b.1 • w b.2)) 0 meetPoint =
        SignType.sign (2 * t + 3) := by
  have hI : (⟨0, Real.exp 0⟩ : ℂ) = I := by simp [Complex.ext_iff]
  have hc (a : ℝ × ℝ) : (⟨a.1, Real.exp a.2⟩ : ℂ) = a.1 + Real.exp a.2 * I := by
    apply Complex.ext <;> simp [Complex.exp_ofReal_re]
  have hZ : ContDiff ℝ ∞ fun a : ℝ × ℝ => (⟨a.1, Real.exp a.2⟩ : ℂ) := by
    simp only [hc]
    exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.exp).mul contDiff_const)
  have hf : DifferentiableAt ℝ (discInterior 1 1) 0 := by
    refine DifferentiableAt.comp (g := discMap 1 1) 0 ?_ (hZ.differentiable (by simp) 0)
    rw [Prod.fst_zero, Prod.snd_zero, hI]
    exact ((holomorphic_discMap (one_pow 2) (one_pow 2)).1.contDiffAt
      upperHalf_mem_nhds_I).differentiableAt (by simp)
  have h1 : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (1, 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)
  have h2 : HasDerivAt (fun s : ℝ => ((0, s) : ℝ × ℝ)) (0, 1) 0 :=
    (hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)
  obtain ⟨l₁, r₁, e₁⟩ := exists_hasDerivAt_discMap (z := fun s => ⟨s, Real.exp 0⟩) (c := 1) (by
    have := (Complex.ofRealCLM.hasDerivAt (x := 0)).add_const I
    refine (this.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by simp)
    apply Complex.ext <;> simp) hI
  obtain ⟨l₂, r₂, e₂⟩ := exists_hasDerivAt_discMap (z := fun s => ⟨0, Real.exp s⟩) (c := I) (by
    have := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (Real.hasDerivAt_exp 0)).mul_const I
    refine (this.congr_of_eventuallyEq (.of_forall fun s => ?_)).congr_deriv (by simp)
    apply Complex.ext <;> simp [Complex.exp_ofReal_re]) hI
  have d₁ := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 rfl).unique e₁
  have d₂ := (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 rfl).unique e₂
  refine (intersectionSign_rays hf.hasFDerivAt hw
    (discInterior_zero.trans (by rw [lineRay, meetPoint_apply.2, h0])) ho).trans ?_
  rw [d₁, d₂, hw', hw', h0]
  obtain ⟨x1, x2, -⟩ := fderiv_lineField meetPoint.2 (l₁ • meetVector +
    meetHeight • !₂[-(1 : ℂ).im / 4, -(1 : ℂ).re / 4, -(1 : ℂ).im / 4] +
        !₂[(1 : ℂ).re / 4, -(1 : ℂ).im / 4, (1 : ℂ).re / 4])
  obtain ⟨y1, y2, -⟩ := fderiv_lineField meetPoint.2 (l₂ • meetVector +
    meetHeight • !₂[-I.im / 4, -I.re / 4, -I.im / 4] + !₂[I.re / 4, -I.im / 4, I.re / 4])
  set X := fderiv ℝ lineField meetPoint.2 (l₁ • meetVector +
    meetHeight • !₂[-(1 : ℂ).im / 4, -(1 : ℂ).re / 4, -(1 : ℂ).im / 4] +
        !₂[(1 : ℂ).re / 4, -(1 : ℂ).im / 4, (1 : ℂ).re / 4])
  set Y := fderiv ℝ lineField meetPoint.2 (l₂ • meetVector +
    meetHeight • !₂[-I.im / 4, -I.re / 4, -I.im / 4] + !₂[I.re / 4, -I.im / 4, I.re / 4])
  simp [meetPoint_apply, meetVector] at x1 x2 y1 y2
  have hs : Real.exp meetPoint.1 = meetScale := Real.exp_log meetScale_pos
  have hl : 1 + meetHeight ^ 2 ≠ 0 := by positivity
  have hX0 : X 0 = 5 * meetHeight / 8 / (1 + meetHeight ^ 2) :=
    (eq_div_iff hl).2 (by linear_combination meetHeight * x1 - x2)
  have hX1 : X 1 = (3 / 8 - meetHeight ^ 2 / 4) / (1 + meetHeight ^ 2) :=
    (eq_div_iff hl).2 (by linear_combination x1 + meetHeight * x2)
  have hY0 : Y 0 = (1 / 4 - 3 * meetHeight ^ 2 / 8) / (1 + meetHeight ^ 2) :=
    (eq_div_iff hl).2 (by linear_combination meetHeight * y1 - y2)
  have hY1 : Y 1 = -5 * meetHeight / 8 / (1 + meetHeight ^ 2) :=
    (eq_div_iff hl).2 (by linear_combination y1 + meetHeight * y2)
  have hr : 0 < 5 / 64 * meetScale ^ 2 / (1 + meetHeight ^ 2) := by
    have := meetScale_pos
    positivity
  rw [← SignType.coe_neg, ← Left.sign_neg, ← one_mul (SignType.sign (2 * t + 3)), ← sign_pos hr,
    ← sign_mul, hs, hX0, hX1, hY0, hY1]
  congr 2
  simp [Matrix.det_fin_three, meetVector]
  field_simp
  ring

/-- The disc with the two positive signs meets the rays positively. -/
theorem intersectionSign_discInterior
    {o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space))}
    (ho : o = (Manifold.Orientation.euclidean 3).toFun 0) :
    Manifold.intersectionSign
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod o))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (o.prod o))
      (discInterior 1 1) lineRay 0 meetPoint = 1 := by
  refine (intersectionSign_discInterior_of_hasFDerivAt ho (t := 1)
    (contDiff_lineField.differentiable (by simp) _).hasFDerivAt meetPoint_apply.2
    fun p => eq_vec (one_mul _).symm rfl (fderiv_lineField _ p).2.2).trans ?_
  rw [sign_pos (by norm_num), SignType.coe_one]

theorem injective_lineRay : Function.Injective lineRay := by
  rintro ⟨t, q⟩ ⟨t', q'⟩ h
  obtain ⟨rfl, h2⟩ : q = q' ∧ Real.exp t • lineField q = Real.exp t' • lineField q' :=
    Prod.ext_iff.1 h
  rw [Real.exp_injective (smul_left_injective ℝ (lineField_ne_zero q) h2)]

theorem eq_meetPoint {a : ℝ × ℝ} {b : ℝ × Space} (h : discInterior 1 1 a = lineRay b) :
    a = 0 ∧ b = meetPoint := by
  obtain ⟨-, -, rfl⟩ := eq_of_discInterior_eq_lineRay (one_pow 2) (one_pow 2) h
  exact ⟨rfl, injective_lineRay (h.symm.trans discInterior_zero)⟩

/-- The four discs are transverse to the rays. -/
theorem transverse_discInterior (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    Manifold.Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) (discInterior δ σ) lineRay := by
  intro a b h
  obtain ⟨rfl, rfl, -⟩ := eq_of_discInterior_eq_lineRay hδ hσ h
  obtain ⟨rfl, rfl⟩ := eq_meetPoint h
  exact (Manifold.intersectionSign_ne_zero_iff.1
    ((intersectionSign_discInterior rfl).trans_ne one_ne_zero)).2.2

/-- **The intersection numbers of the four discs with the rays.** -/
theorem intersectionNumber_discInterior (hδ : δ ^ 2 = 1) (hσ : σ ^ 2 = 1)
    {o : _root_.Orientation ℝ Space (Fin (Module.finrank ℝ Space))}
    (ho : o = (Manifold.Orientation.euclidean 3).toFun 0) :
    Manifold.intersectionNumber
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod o))
      (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (o.prod o)) (discInterior δ σ) lineRay =
        if δ = 1 ∧ σ = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    exact (Manifold.intersectionNumber_eq_single _ _ _ 0 meetPoint fun _ _ => eq_meetPoint).trans
      (intersectionSign_discInterior ho)
  · exact Manifold.intersectionNumber_eq_zero_of_forall_ne _ _ _ fun x y hxy =>
      h ((eq_of_discInterior_eq_lineRay hδ hσ hxy).imp_right And.left)

end KnotContact

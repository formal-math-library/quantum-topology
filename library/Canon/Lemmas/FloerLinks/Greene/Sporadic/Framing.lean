/-
The surface framing and the inner loop of the knots twisted along a one bridge braid.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.SurfaceTube
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Framing
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Reading

/-!
# The framing of the sporadic knots

On the second side the phases of the two inner circles wind as the phases of the outer value
around the two missing points, so all four windings of a loop of the surface are exponent sums of
its two readings.  A knot in the class of a line and `j` times the braid has the windings of the
line plus `j` times those of the braid.  This gives its framing, and the braid pushed into the
first side gives the loop `δ`.

## Main results

* `hasWinding_puncturePhase_reading`: windings from the exponent sums of a reading.
* `hasWinding_lineAngle_of_outer`, `hasWinding_roundAngle_of_outer`: the two phases outside.
* `framing_core_of_twist`: the framing and the loop `δ` of a twisted knot.
* `framing_core_sporadicIX`, `framing_core_sporadicX`: their values for types IX and X.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped Manifold unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open Knot.SphereTunnel (S3)
open SolidTorusBraid

/-- Two closed curves on the circle which, turned by a constant, never agree wind alike. -/
theorem hasWinding_of_ne {f g : ℝ → Circle} (hg : Continuous g) (hper : g (2 * Real.pi) = g 0)
    (c : Circle) (hne : ∀ t, g t ≠ c * f t) {d : ℤ} (h : HasWinding f d) : HasWinding g d := by
  obtain ⟨l, hlc, hle, hl2⟩ := h
  obtain ⟨γ, rfl⟩ := Circle.exp_surjective c
  have hmem : ∀ t, -((g t / (Circle.exp (γ + l t)) : Circle) : ℂ) ∈ Complex.slitPlane := by
    intro t
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun harg => hne t ?_, by simp⟩
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.1 harg
    have hn := (g t / Circle.exp (γ + l t)).normSq_coe
    rw [Complex.normSq_apply] at hn
    simp only [Complex.neg_re, Complex.neg_im, neg_eq_zero, neg_lt_zero] at hre him
    rw [him, mul_zero, add_zero] at hn
    have h1 : g t / Circle.exp (γ + l t) = 1 :=
      Circle.ext (Complex.ext ((show _ = (1 : ℝ) by nlinarith).trans Complex.one_re.symm)
        (him.trans Complex.one_im.symm))
    rw [← div_eq_one, ← hle t, ← Circle.exp_add]
    exact h1
  refine hasWinding_of_Icc hg hper
    (l := fun t => γ + l t + Real.pi + Complex.arg (-((g t / Circle.exp (γ + l t) : Circle) : ℂ)))
    ?_ (fun t _ => ?_) ?_
  · refine ((continuous_const.add hlc).add continuous_const).add
      (continuous_iff_continuousAt.2 fun t => ?_)
    refine ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (hmem t)) ?_
    exact (continuous_subtype_val.comp
      (hg.div' (Circle.exp.continuous.comp (continuous_const.add hlc)))).neg.continuousAt
  · apply Circle.ext
    have hz := Complex.norm_mul_exp_arg_mul_I (-((g t / Circle.exp (γ + l t) : Circle) : ℂ))
    rw [norm_neg, Circle.norm_coe, Complex.ofReal_one, one_mul] at hz
    rw [Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul, Circle.coe_exp Real.pi,
      Circle.coe_exp (Complex.arg _), hz, Complex.exp_pi_mul_I, Circle.coe_div, mul_assoc,
      neg_one_mul, neg_neg, mul_div_cancel₀ _ (Circle.coe_ne_zero _)]
  · have e : Circle.exp (γ + l (2 * Real.pi)) = Circle.exp (γ + l 0) := by
      rw [hl2, ← add_assoc, Circle.exp_add (γ + l 0), Circle.exp_int_mul_two_pi, mul_one]
    rw [e, hper, hl2]
    ring

/-! ### The phases outside the inner circles -/

/-- Two phases agree only for coordinates that are positive multiples. -/
theorem exists_pos_of_phase_eq {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (‖u‖ : ℂ)⁻¹ * u = (‖v‖ : ℂ)⁻¹ * v) : ∃ c : ℝ, 0 < c ∧ u = (c : ℂ) * v := by
  refine ⟨‖u‖ / ‖v‖, div_pos (norm_pos_iff.2 hu) (norm_pos_iff.2 hv), ?_⟩
  have hu' : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  rw [Complex.ofReal_div, div_eq_mul_inv, mul_assoc, ← h, ← mul_assoc, mul_inv_cancel₀ hu', one_mul]

/-- The outer value is a positive multiple of `y₂ + i y₃`. -/
theorem outerValue_factor_pos {y : S3} (hy : y ∈ sideTwo) :
    0 < (1 + y.1 1 * side) / √(y.1 2 ^ 2 + y.1 3 ^ 2) := by
  obtain ⟨hR, -⟩ := sideTwo_bounds hy
  obtain ⟨h2, hl, hu⟩ := side_spec
  have hsum := EuclideanSpace.real_norm_sq_eq y.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
  have hy1 : -1 ≤ y.1 1 ∧ y.1 1 ≤ 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  exact div_pos (by nlinarith) (Real.sqrt_pos.2 (by linarith))

/-- The phase of `z - 2 w` never agrees with that of the outer value. -/
theorem lineAngle_ne_outer (y : ↥sideTwo) :
    lineAngle 2 ⟨y.1, notMem_lineCircle_two y.2⟩ ≠ puncturePhase 0 (outerMap y) := by
  intro h
  have hk := outerValue_factor_pos y.2
  have hu : lineCoord 2 y.1.1 ≠ 0 := fun e =>
    notMem_lineCircle_two y.2 ((mem_carrier_lineCircle_iff 2 y.1).2 e)
  obtain ⟨c, hc, he⟩ := exists_pos_of_phase_eq hu (sub_puncture_ne_zero 0 (outerMap y))
    (congrArg Subtype.val h)
  set K := (1 + y.1.1 1 * side) / √(y.1.1 2 ^ 2 + y.1.1 3 ^ 2)
  have hv : ((outerMap y : ↥twicePuncturedPlane) : ℂ) - puncture 0 =
      (K : ℂ) * ((y.1.1 2 : ℂ) + (y.1.1 3 : ℂ) * Complex.I) := by
    show outerValue y.1 - _ = _
    simp [puncture, K, outerValue]
  rw [hv] at he
  have h0 := congrArg Complex.re he
  have h1 := congrArg Complex.im he
  simp [lineCoord, Knot.SphereTube.zCoord, Knot.SphereTube.wCoord] at h0 h1
  obtain ⟨hR, -⟩ := sideTwo_bounds y.2
  have hsum := EuclideanSpace.real_norm_sq_eq y.1.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
  have hm : 2 < c * K + 2 := by nlinarith [mul_pos hc hk]
  have e0 : y.1.1 0 = (c * K + 2) * y.1.1 2 := by linarith
  have e1 : y.1.1 1 = (c * K + 2) * y.1.1 3 := by linarith
  rw [e0, e1] at hsum
  nlinarith [mul_lt_mul'' hm hm zero_le_two zero_le_two]

/-- The phase of the circle through the tunnel is never opposite to that of the outer value
less one. -/
theorem roundAngle_ne_outer (y : ↥sideTwo) :
    roundAngle ⟨y.1, notMem_roundCircle y.2⟩ ≠
      Circle.exp Real.pi * puncturePhase 1 (outerMap y) := by
  intro h
  have hk := outerValue_factor_pos y.2
  have hu : roundCoord y.1.1 ≠ 0 := fun e =>
    notMem_roundCircle y.2 ((mem_carrier_roundCircle_iff y.1).2 e)
  have hv0 := sub_puncture_ne_zero 1 (outerMap y)
  obtain ⟨c, hc, he⟩ := exists_pos_of_phase_eq hu (neg_ne_zero.2 hv0) (by
    rw [norm_neg, mul_neg]
    have h' := congrArg Subtype.val h
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul] at h'
    exact h')
  set K := (1 + y.1.1 1 * side) / √(y.1.1 2 ^ 2 + y.1.1 3 ^ 2) with hK
  have hv : ((outerMap y : ↥twicePuncturedPlane) : ℂ) - puncture 1 =
      (K : ℂ) * ((y.1.1 2 : ℂ) + (y.1.1 3 : ℂ) * Complex.I) - 1 := by
    show outerValue y.1 - _ = _
    simp [puncture, K, outerValue]
  rw [hv] at he
  have h0 := congrArg Complex.re he
  have h1 := congrArg Complex.im he
  simp [roundCoord, Complex.equivRealProdCLM_symm_apply] at h0 h1
  have h3 : y.1.1 3 = 0 := by nlinarith [mul_pos hc hk]
  obtain ⟨hR, -⟩ := sideTwo_bounds y.2
  obtain ⟨s2, sl, su⟩ := side_spec
  have hsum := EuclideanSpace.real_norm_sq_eq y.1.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, h3] at hsum
  rw [h3] at hR
  rcases lt_trichotomy (y.1.1 2) 0 with h2 | h2 | h2
  · have hy2 : y.1.1 2 ≤ -(707 / 1000) := by nlinarith
    have hy1 : y.1.1 1 ≤ 708 / 1000 := by nlinarith [sq_nonneg (y.1.1 0)]
    nlinarith [mul_pos hc (show (0 : ℝ) < 1 - K * y.1.1 2 by nlinarith)]
  · rw [h2] at hR
    norm_num at hR
  · have hy2 : 707 / 1000 ≤ y.1.1 2 := by nlinarith
    have hR' : √(y.1.1 2 ^ 2 + y.1.1 3 ^ 2) = y.1.1 2 := by
      rw [h3]; simp [Real.sqrt_sq h2.le]
    have hKy : K * y.1.1 2 = 1 + y.1.1 1 * side := by
      rw [hK, hR', div_mul_cancel₀ _ h2.ne']
    have hy2' : y.1.1 2 ≤ 1 := by nlinarith [sq_nonneg (y.1.1 0), sq_nonneg (y.1.1 1)]
    have hband : y.1.1 1 * 25 ≤ -(y.1.1 2) ∨ 19 * y.1.1 2 ≤ 100 * y.1.1 1 := by
      by_contra hn
      push Not at hn
      exact notMem_sideTwo_of_interior (mem_interior_sideOne_of_band h2
        (by rw [h3]; nlinarith) (by linarith [hn.1]) hn.2) y.2
    have hh : (12 * y.1.1 1 + 5 * y.1.1 2 - 5) / 13 = -(c * side) * y.1.1 1 := by
      linear_combination h0 - c * hKy
    have hs0 : 0 < c * side := mul_pos hc (by linarith)
    rcases hband with hb | hb <;> nlinarith

variable {κ : C(ℝ, ↥sideTwo)} {d : ℤ}

/-- The phase of `z - 2 w` winds as the outer value does around `0`. -/
theorem hasWinding_lineAngle_of_outer (hper : κ (2 * Real.pi) = κ 0)
    (h : HasWinding (fun t => puncturePhase 0 (outerMap (κ t))) d) :
    HasWinding (fun t => lineAngle 2 ⟨κ t, notMem_lineCircle_two (κ t).2⟩) d :=
  hasWinding_of_ne (by fun_prop)
    (congrArg (lineAngle 2) (Subtype.ext (congrArg (fun z : ↥sideTwo => z.1) hper))) 1
    (fun t => by rw [one_mul]; exact lineAngle_ne_outer (κ t)) h

/-- The phase of the circle through the tunnel winds as the outer value does around `1`. -/
theorem hasWinding_roundAngle_of_outer (hper : κ (2 * Real.pi) = κ 0)
    (h : HasWinding (fun t => puncturePhase 1 (outerMap (κ t))) d) :
    HasWinding (fun t => roundAngle ⟨κ t, notMem_roundCircle (κ t).2⟩) d :=
  hasWinding_of_ne (by fun_prop)
    (congrArg roundAngle (Subtype.ext (congrArg (fun z : ↥sideTwo => z.1) hper))) _
    (fun t => roundAngle_ne_outer (κ t)) h

/-! ### Windings from readings -/

/-- The letters' windings around a missing point: `0` is the loop around `0` alone and `1` the
loop around both. -/
def phaseWeight (i : Fin 2) : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun l => Multiplicative.ofAdd (if i = 1 ∧ l = 0 then 0 else 1)

/-- **The winding of a loop around a missing point is an exponent sum of its reading.** -/
theorem hasWinding_puncturePhase_reading (i : Fin 2) {z₀ : ↥twicePuncturedPlane}
    (γ : Path z₀ z₀) {z : C(ℝ, ↥twicePuncturedPlane)}
    (hz : ∀ s : I, z (2 * Real.pi * s) = γ s) :
    HasWinding (fun t => puncturePhase i (z t)) (phaseWeight i (reading γ)).toAdd := by
  let A := windingHom (puncturePhase i) pantsBase
  have hA : ∀ g, A g = phaseWeight i (MulOpposite.unop (pantsWord g)) := by
    obtain ⟨E, hE0, hE1⟩ := exists_mulEquiv_freeGroup_pantsLoop
    let B : FundamentalGroup ↥twicePuncturedPlane pantsBase →* Multiplicative ℤ :=
      { toFun := fun g => phaseWeight i (MulOpposite.unop (pantsWord g))
        map_one' := by simp only [map_one, MulOpposite.unop_one]
        map_mul' := fun g g' => by
          simp only [map_mul, MulOpposite.unop_mul]
          exact mul_comm _ _ }
    suffices A.comp E.symm.toMonoidHom = B.comp E.symm.toMonoidHom from fun g => by
      simpa [B] using DFunLike.congr_fun this (E g)
    refine FreeGroup.ext_hom _ _ fun l => ?_
    obtain ⟨w0, w1⟩ := windingHom_puncturePhase i
    obtain ⟨p0, p1⟩ := pantsWord_spec
    obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hE0,
        MulEquiv.symm_apply_apply]
      show windingHom _ _ _ = phaseWeight i (MulOpposite.unop (pantsWord _))
      rw [w0, p0]
      fin_cases i <;> simp [phaseWeight]
    · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← hE1,
        MulEquiv.symm_apply_apply]
      show windingHom _ _ _ = phaseWeight i (MulOpposite.unop (pantsWord _))
      rw [w1, p1]
      fin_cases i <;> simp [phaseWeight]
  refine (hasWinding_iff_fundamentalGroupEquiv ((puncturePhase i).continuous.comp z.continuous)
    (γ.map (puncturePhase i).continuous) (fun s => congrArg (puncturePhase i) (hz s).symm) _).2 ?_
  show windingHom (puncturePhase i) z₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
    _
  rw [← windingHom_mulEquivOfPath (puncturePhase i) (spine z₀).symm]
  rw [ofAdd_toAdd, reading, ← hA]
  congr 1
  simp [FundamentalGroup.fundamentalGroupMulEquivOfPath, CategoryTheory.Iso.conj_apply,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← CategoryTheory.Groupoid.inv_eq_inv]
  show (Path.Homotopic.Quotient.mk (spine z₀)).symm.symm.trans _ = _
  simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  rfl

/-! ### Knots twisted along the braid -/

/-- A phase of the first side on the surface. -/
def onFirst (f : C(↥sideOne, Circle)) : C(↥(sideOne ∩ sideTwo), Circle) :=
  f.comp ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩

/-- A phase of the complement of an inner circle on the surface. -/
def onOuter (j : Knot.Link (𝓡 3) S3 1) (hj : ∀ y ∈ sideTwo, y ∉ j.carrier)
    (f : C(j.complement, Circle)) : C(↥(sideOne ∩ sideTwo), Circle) :=
  f.comp ⟨fun y => ⟨y.1, hj _ y.2.2⟩, by fun_prop⟩

/-- A knot of the surface pushed into the first side. -/
theorem exists_pushed {b : Knot.Link (𝓡 3) S3 1} (hb : ∀ t, b 0 t ∈ sideOne ∧ b 0 t ∈ sideTwo) :
    ∃ e : Knot.Link (𝓡 3) S3 1, ∃ he : ∀ t, e 0 t ∈ sideOne, (∀ t, e 0 t ∉ sideTwo) ∧
      ∀ (f : C(↥sideOne, Circle)) (N : ℤ), HasWinding (fun t => f ⟨b 0 t, (hb t).1⟩) N →
        HasWinding (fun t => f ⟨e 0 t, he t⟩) N := by
  obtain ⟨U, hUs, -, -⟩ := exists_isSurfaceTube (M := ⟨S3, Manifold.sphereOrientation 3⟩)
    isSmoothHeegaardSplitting_sides b (fun t => (hb t).1) (fun t => (hb t).2) isOpen_univ
    fun t => mem_univ _
  let e : Knot.Link (𝓡 3) S3 1 :=
    { toFun := fun _ t => U 0 (t, -Complex.I)
      contMDiff' := fun _ => Knot.Tube.contMDiff_comp_curve (U.contMDiff 0) contDiff_id
        contDiff_const
      periodic' := fun _ t => U.periodic 0 t _
      mfderiv_ne_zero' := fun _ t => Knot.Tube.mfderiv_comp_ne_zero (U.contMDiff 0)
        (hasDerivAt_id t) (hasDerivAt_const t _) (Or.inl one_ne_zero) (U.mfderiv_injective 0 _)
      injective' := fun _ _ _ _ h =>
        ⟨Subsingleton.elim _ _, U.exists_int_of_apply_eq h⟩ }
  have hmem : ∀ (s : I) t, U 0 (t, -((s : ℝ) : ℂ) * Complex.I) ∈ sideOne := fun s t =>
    (hUs t _).1.2 (by simpa using s.2.1)
  refine ⟨e, fun t => (hUs t _).1.2 (by simp), fun t h => ?_, fun f N hN => ?_⟩
  · have := (hUs t _).2.1 h
    simp at this
    linarith
  · have hcont : Continuous fun p : I × ℝ =>
        f ⟨U 0 (p.2, -((p.1 : ℝ) : ℂ) * Complex.I), hmem p.1 p.2⟩ :=
      f.continuous.comp (((U.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _)
    have h := HasWinding.of_homotopy ⟨_, hcont⟩
      (fun s => congrArg f (Subtype.ext (by
        simpa using U.periodic 0 0 (-((s : ℝ) : ℂ) * Complex.I)))) (d := N) (by
          simpa [U.core] using hN)
    simpa [e] using h

/-- **The framing and the loop `δ` of a knot in the class of a line and `j` times a braid.** -/
theorem framing_core_of_twist {w n : ℕ} {a : ℤ} (hw : 0 < w) (hn : 0 < n) (j : ℤ)
    {k : Knot.Link (𝓡 3) S3 1} (hk : ∀ t, k 0 t ∈ sideOne ∧ k 0 t ∈ sideTwo)
    {c : C(ℝ, ↥(sideOne ∩ sideTwo))}
    (hclass : ∀ (f : C(↥(sideOne ∩ sideTwo), Circle)) (d e : ℤ), HasWinding (fun t => f (c t)) d →
      HasWinding (fun t => f ⟨braidKnot hw hn a 0 t, braidKnot_mem hw hn t⟩) e →
        HasWinding (fun t => f ⟨k 0 t, hk t⟩) (d + j * e))
    {C₀ C₁ L₀ R₀ : ℤ}
    (hc₀ : HasWinding (fun t => sidePhase 0 ⟨c t, (c t).2.1⟩) C₀)
    (hc₁ : HasWinding (fun t => sidePhase 1 ⟨c t, (c t).2.1⟩) C₁)
    (hcL : HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩) L₀)
    (hcR : HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩) R₀)
    (hunit : (C₁ + j * (longitudeTurns w a n + 1)) * longitudeTurns w a n -
        (longitudeTurns w a n + 1) * (C₀ + j * longitudeTurns w a n) = 1 ∨
      (C₁ + j * (longitudeTurns w a n + 1)) * longitudeTurns w a n -
        (longitudeTurns w a n + 1) * (C₀ + j * longitudeTurns w a n) = -1) :
    (∀ U : Knot.Tube k, U.PreservesOrientation (Manifold.sphereOrientation 3) →
      IsSurfaceTube sideOne sideTwo U →
      HasLinking k (fun t => U 0 (t, -Complex.I))
        (-(C₀ + j * longitudeTurns w a n) * (L₀ + j * w) +
          ((C₀ + j * longitudeTurns w a n) - (C₁ + j * (longitudeTurns w a n + 1))) *
            (R₀ + j * outerCrossings w a n))) ∧
    ∃ δ : C(ℝ, S3), δ (2 * Real.pi) = δ 0 ∧ (∀ t, δ t ∈ sideOne ∧ δ t ∉ k.carrier) ∧
      (∃ (φ₁ φ₂ : C(↥sideOne, Circle)) (p b q d : ℤ), (p * d - b * q = 1 ∨ p * d - b * q = -1) ∧
        (∀ κ : ℝ → ↥sideOne, (∀ t, (κ t : S3) = k 0 t) →
          HasWinding (fun t => φ₁ (κ t)) p ∧ HasWinding (fun t => φ₂ (κ t)) q) ∧
        ∀ δ' : ℝ → ↥sideOne, (∀ t, (δ' t : S3) = δ t) →
          HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
      HasLinking k δ (-longitudeTurns w a n * (L₀ + j * w) - (R₀ + j * outerCrossings w a n)) := by
  set m := longitudeTurns w a n
  have hb0 := hasWinding_sidePhase_braidKnot (a := a) hw hn 0
  have hb1 := hasWinding_sidePhase_braidKnot (a := a) hw hn 1
  simp only [↓reduceIte, one_ne_zero] at hb0 hb1
  have h₀ : HasWinding (fun t => sidePhase 0 ⟨k 0 t, (hk t).1⟩) (C₀ + j * m) :=
    hclass (onFirst (sidePhase 0)) _ _ hc₀ hb0
  have h₁ : HasWinding (fun t => sidePhase 1 ⟨k 0 t, (hk t).1⟩) (C₁ + j * (m + 1)) :=
    hclass (onFirst (sidePhase 1)) _ _ hc₁ hb1
  have hL : HasWinding (fun t => lineAngle 2 ⟨k 0 t, notMem_lineCircle_two (hk t).2⟩)
      (L₀ + j * w) :=
    hclass (onOuter _ (fun _ hy => notMem_lineCircle_two hy) (lineAngle 2)) _ _ hcL
      (hasWinding_lineAngle_braidKnot hw hn fun s =>
        notMem_lineCircle_two (braidKnot_mem hw hn s).2)
  have hR : HasWinding (fun t => roundAngle ⟨k 0 t, notMem_roundCircle (hk t).2⟩)
      (R₀ + j * outerCrossings w a n) :=
    hclass (onOuter _ (fun _ hy => notMem_roundCircle hy) roundAngle) _ _ hcR
      (hasWinding_roundAngle_braidKnot hw hn fun s =>
        notMem_roundCircle (braidKnot_mem hw hn s).2)
  refine ⟨fun U hU hUs => hasLinking_pushOff_of_windings hk h₀ h₁ hL hR hU hUs, ?_⟩
  obtain ⟨e, he₁, he₂, hew⟩ := exists_pushed (braidKnot_mem (a := a) hw hn)
  obtain ⟨U, hUs, hU, -⟩ := exists_isSurfaceTube (M := ⟨S3, Manifold.sphereOrientation 3⟩)
    isSmoothHeegaardSplitting_sides k (fun t => (hk t).1) (fun t => (hk t).2) isOpen_univ
    fun t => mem_univ _
  have he0 := hew _ _ hb0
  have he1 := hew _ _ hb1
  have hpole : ∀ t, k 0 t ≠ Knot.spherePole := fun t => ne_spherePole_of_mem_sides (hk t).1
  refine ⟨⟨e 0, (e.contMDiff 0).continuous⟩, by simpa using e.periodic 0 0,
    fun t => ⟨he₁ t, fun h => ?_⟩,
    ⟨sidePhase 1, sidePhase 0, C₁ + j * (m + 1), m + 1, C₀ + j * m, m, hunit,
      fun κ hκ => ?_, fun δ' hδ => ?_⟩, ?_⟩
  · obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [Subsingleton.elim i 0] at hs
    exact he₂ t (Eq.subst (motive := (· ∈ sideTwo)) hs (hk s).2)
  · rw [show κ = fun t => ⟨k 0 t, (hk t).1⟩ from funext fun t => Subtype.ext (hκ t)]
    exact ⟨h₁, h₀⟩
  · rw [show δ' = fun t => ⟨e 0 t, he₁ t⟩ from funext fun t => Subtype.ext (hδ t)]
    exact ⟨he1, he0⟩
  · have h := hasLinking_of_mem_fst isSmoothHeegaardSplitting_sides hpole hU hUs dualPhase
      innerCircle (fun i t => interior_subset (innerCircle_mem i t))
      (fun i t => notMem_sideTwo_of_interior (innerCircle_mem i t))
      (fun i t => ne_spherePole_of_mem_sides (interior_subset (innerCircle_mem i t)))
      (fun i l => ?_) (b := ![L₀ + j * w, R₀ + j * outerCrossings w a n]) (fun i => ?_) e he₁ he₂
      (fun t => ne_spherePole_of_mem_sides (he₁ t)) (n := ![-m, -1]) (fun i => ?_)
    · simpa [sub_eq_add_neg] using h
    · have h := (hasWinding_sidePhase_innerCircle 0 l).zpow_mul_zpow
        (hasWinding_sidePhase_innerCircle 1 l) (dualExponent i).1 (dualExponent i).2
      fin_cases i <;> fin_cases l <;> simpa [dualPhase, dualExponent] using h
    · fin_cases i
      · simpa [innerCircle] using hasLinking_lineCircle (by norm_num) hpole
          (fun t => notMem_lineCircle_two (hk t).2) hL
      · simpa [innerCircle] using hasLinking_roundCircle hpole
          (fun t => notMem_roundCircle (hk t).2) hR
    · have h := he0.zpow_mul_zpow he1 (dualExponent i).1 (dualExponent i).2
      fin_cases i <;> simpa [dualPhase, dualExponent, sub_eq_add_neg] using h

variable {k : Knot.Link (𝓡 3) S3 1} (hk : ∀ t, k 0 t ∈ sideOne ∧ k 0 t ∈ sideTwo)
  {c : C(ℝ, ↥(sideOne ∩ sideTwo))} (j : ℤ)

include hk

/-- **Type IX.** -/
theorem framing_core_sporadicIX
    (hclass : ∀ (f : C(↥(sideOne ∩ sideTwo), Circle)) (d e : ℤ), HasWinding (fun t => f (c t)) d →
      HasWinding (fun t => f ⟨braidKnot (w := 4) (n := 5) (by norm_num) (by norm_num) 7 0 t,
        braidKnot_mem _ _ t⟩) e →
        HasWinding (fun t => f ⟨k 0 t, hk t⟩) (d + j * e))
    (hc₀ : HasWinding (fun t => sidePhase 0 ⟨c t, (c t).2.1⟩) 1)
    (hc₁ : HasWinding (fun t => sidePhase 1 ⟨c t, (c t).2.1⟩) 1)
    (hcL : HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩) 1)
    (hcR : HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩) 0) :
    (∀ U : Knot.Tube k, U.PreservesOrientation (Manifold.sphereOrientation 3) →
      IsSurfaceTube sideOne sideTwo U →
      HasLinking k (fun t => U 0 (t, -Complex.I))
        (-((1 + 5 * j) * (1 + 4 * j) + j * (2 * j)))) ∧
    ∃ δ : C(ℝ, S3), δ (2 * Real.pi) = δ 0 ∧ (∀ t, δ t ∈ sideOne ∧ δ t ∉ k.carrier) ∧
      (∃ (φ₁ φ₂ : C(↥sideOne, Circle)) (p b q d : ℤ), (p * d - b * q = 1 ∨ p * d - b * q = -1) ∧
        (∀ κ : ℝ → ↥sideOne, (∀ t, (κ t : S3) = k 0 t) →
          HasWinding (fun t => φ₁ (κ t)) p ∧ HasWinding (fun t => φ₂ (κ t)) q) ∧
        ∀ δ' : ℝ → ↥sideOne, (∀ t, (δ' t : S3) = δ t) →
          HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
      HasLinking k δ (-(5 * (1 + 4 * j) + 2 * j)) := by
  have hm : longitudeTurns 4 7 5 = 5 := by decide
  have ho : outerCrossings 4 7 5 = 2 := by decide
  have h := framing_core_of_twist (a := 7) _ _ j hk hclass hc₀ hc₁ hcL hcR
    (Or.inr (by rw [hm]; ring))
  rw [hm, ho] at h
  ring_nf at h ⊢
  exact h

/-- **Type X.** -/
theorem framing_core_sporadicX
    (hclass : ∀ (f : C(↥(sideOne ∩ sideTwo), Circle)) (d e : ℤ), HasWinding (fun t => f (c t)) d →
      HasWinding (fun t => f ⟨braidKnot (w := 6) (n := 8) (by norm_num) (by norm_num) 5 0 t,
        braidKnot_mem _ _ t⟩) e →
        HasWinding (fun t => f ⟨k 0 t, hk t⟩) (d + j * e))
    (hc₀ : HasWinding (fun t => sidePhase 0 ⟨c t, (c t).2.1⟩) 1)
    (hc₁ : HasWinding (fun t => sidePhase 1 ⟨c t, (c t).2.1⟩) 1)
    (hcL : HasWinding (fun t => lineAngle 2 ⟨c t, notMem_lineCircle_two (c t).2.2⟩) 2)
    (hcR : HasWinding (fun t => roundAngle ⟨c t, notMem_roundCircle (c t).2.2⟩) 1) :
    (∀ U : Knot.Tube k, U.PreservesOrientation (Manifold.sphereOrientation 3) →
      IsSurfaceTube sideOne sideTwo U →
      HasLinking k (fun t => U 0 (t, -Complex.I))
        (-((1 + 3 * j) * (2 + 6 * j) + j * (1 + 4 * j)))) ∧
    ∃ δ : C(ℝ, S3), δ (2 * Real.pi) = δ 0 ∧ (∀ t, δ t ∈ sideOne ∧ δ t ∉ k.carrier) ∧
      (∃ (φ₁ φ₂ : C(↥sideOne, Circle)) (p b q d : ℤ), (p * d - b * q = 1 ∨ p * d - b * q = -1) ∧
        (∀ κ : ℝ → ↥sideOne, (∀ t, (κ t : S3) = k 0 t) →
          HasWinding (fun t => φ₁ (κ t)) p ∧ HasWinding (fun t => φ₂ (κ t)) q) ∧
        ∀ δ' : ℝ → ↥sideOne, (∀ t, (δ' t : S3) = δ t) →
          HasWinding (fun t => φ₁ (δ' t)) b ∧ HasWinding (fun t => φ₂ (δ' t)) d) ∧
      HasLinking k δ (-(3 * (2 + 6 * j) + (1 + 4 * j))) := by
  have hm : longitudeTurns 6 5 8 = 3 := by decide
  have ho : outerCrossings 6 5 8 = 4 := by decide
  have h := framing_core_of_twist (a := 5) _ _ j hk hclass hc₀ hc₁ hcL hcR
    (Or.inr (by rw [hm]; ring))
  rw [hm, ho] at h
  ring_nf at h ⊢
  exact h

end FloerLinks.Greene.Sporadic

end

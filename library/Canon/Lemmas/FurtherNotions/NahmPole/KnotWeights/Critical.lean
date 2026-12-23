/-
The bounds at the weights `(μ, 1)` from the gap of the angular operator.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.Basic

/-!
# The bounds from the gap

Let `T` be the angular operator on the slices along the knot.  In the weight `R⁻¹` the product of
`R cᵀ L u`, with the unit symbol `c` of the radius, and `T u` is that of `T u` with itself: `T`
anticommutes with the part along the knot and is orthogonal to the radial part.  So the field is
bounded in `R ^ μ s L²` as long as the distance of `μ` from `1/2` is below the gap of `T`.

## Main definitions

* `KapustinWitten.KnotEstimate.System.angularSpace`: the angular operator on the slices.

## Main results

* `KapustinWitten.KnotEstimate.System.integral_radialAdj_op`: the product.
* `KapustinWitten.KnotEstimate.System.hasBound_one_of_gap`: the bound.
-/

open MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

/-- The distance to the knot is smooth where `y > 0`. -/
theorem contDiffAt_axisDist {z : Coord} (hz : 0 < z 3) : ContDiffAt ℝ ∞ axisDist z := by
  simp only [← funext radius_tail]
  exact (contDiffAt_radius (tail_mem_upperThree hz)).comp (g := radius) z
    tailMap.contDiff.contDiffAt

/-- The weighted norm of a field with compact support where `y > 0`. -/
theorem weightMass_eq {F : Type*} [NormedAddCommGroup F] (μ ν : ℝ) {u f : Coord → F}
    (hu : HasCompactSupport u) (hus : tsupport u ⊆ upperFour) (hf : ContinuousOn f upperFour)
    (h0 : ∀ z ∉ tsupport u, f z = 0) :
    weightMass μ ν f = ENNReal.ofReal (∫ z, (axisWeight (ν - μ) (-ν) z * ‖f z‖) ^ 2) := by
  obtain ⟨h1, h2⟩ := continuous_of_zero_off hu hus
    (((contDiffOn_axisWeight (ν - μ) (-ν)).continuousOn.mul hf.norm).pow 2)
    fun z hz => by simp [h0 z hz]
  have hi : Integrable fun z => (axisWeight (ν - μ) (-ν) z * ‖f z‖) ^ 2 :=
    h1.integrable_of_hasCompactSupport h2
  rw [weightMass, ← ofReal_integral_eq_lintegral_ofReal hi.restrict
    (ae_of_all _ fun z => sq_nonneg _)]
  exact congrArg _ (setIntegral_upperFour fun z hz => by simp [h0 z fun h => hz (hus h)])

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The unit symbol of the radius after a field. -/
def turn (u : Coord → F) (z : Coord) : F :=
  (axisDist z)⁻¹ • S.radialSymbol (Fin.tail z) (u z)

/-- The angular operator along `x¹, x², y` on functions of the four coordinates. -/
def angularSpace (u : Coord → F) (z : Coord) : F :=
  (∑ b : Fin 3, S.angularSymbol b (Fin.tail z) (fderiv ℝ u z (Pi.single b.succ 1))) +
    S.radialAdj (Fin.tail z) (S.zero (Fin.tail z) (u z)) - u z

/-- The restrictions to a slice. -/
theorem slice_eq {u : Coord → F} (hu : IsTestFour u) (c : ℝ) (x : Fin 3 → ℝ) :
    S.opSpace u (Fin.cons c x) = S.opThree (fun y => u (Fin.cons c y)) x ∧
      S.angularSpace u (Fin.cons c x) = S.angular (fun y => u (Fin.cons c y)) x := by
  constructor <;> simp [opSpace, opThree, angularSpace, angular, (hu.slice c).2 x]

/-- The turned field is a test field. -/
theorem isTestFour_turn {u : Coord → F} (hu : IsTestFour u) : IsTestFour (S.turn u) := by
  refine hu.of_support (fun z hz => ?_) fun z hz => by simp [turn, hz]
  exact ((contDiffAt_axisDist hz).inv (axisDist_pos hz).1.ne').smul (((ContDiff.sum fun b _ =>
    (contDiff_apply ℝ ℝ b).smul contDiff_const).comp tailMap.contDiff).contDiffAt.clm_apply
      hu.1.contDiffAt)

/-- The turn does not depend on the coordinate along the knot. -/
theorem fderiv_turn {u : Coord → F} (hu : IsTestFour u) (z : Coord) :
    fderiv ℝ (S.turn u) z (Pi.single 0 1) =
      S.turn (fun w => fderiv ℝ u w (Pi.single 0 1)) z := by
  have hd : ∀ {v : Coord → F}, IsTestFour v →
      HasDerivAt (fun t : ℝ => v (z + t • Pi.single 0 1)) (fderiv ℝ v z (Pi.single 0 1)) 0 :=
    fun hv => by
      have h := (hv.1.differentiable (by simp) z).hasFDerivAt
      refine HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h ?_ (by simp)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 0 1 : Coord)).const_add z
  have ht : ∀ t : ℝ, Fin.tail (z + t • Pi.single 0 1 : Coord) = Fin.tail z := fun t => by
    ext b
    simp [Fin.tail, Fin.succ_ne_zero]
  refine (hd (S.isTestFour_turn hu)).unique ?_
  simp only [turn, ← radius_tail, ht]
  exact ((S.radialSymbol (Fin.tail z)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd hu)).const_smul _

/-- The angular operator from the system of the field and the adjoint system of the turned one. -/
theorem two_smul_angularSpace {u : Coord → F} (hu : IsTestFour u) {z : Coord} (hz : 0 < z 3) :
    (2 : ℝ) • S.angularSpace u z = S.radialAdj (Fin.tail z) (S.opSpace u z) -
      axisDist z • S.adjointSystem.opSpace (S.turn u) z := by
  set x : Fin 3 → ℝ := Fin.tail z
  set f : (Fin 3 → ℝ) → F := fun y => u (Fin.cons (z 0) y)
  set v : (Fin 3 → ℝ) → F := fun y => S.turn u (Fin.cons (z 0) y)
  have hx : x ∈ upperThree := hz
  have hzx : (Fin.cons (z 0) x : Coord) = z := Fin.cons_self_tail z
  have e : (fun y => (radius y)⁻¹ • S.radialAdj y (v y)) = f := by
    funext y
    by_cases hy : y ∈ upperThree
    · have hR := (radius_pos hy).ne'
      simp only [v, turn, ← radius_tail, Fin.tail_cons, map_smul, S.radialAdj_radialSymbol,
        ← radius_sq, smul_smul]
      field_simp
      simp [f]
    · have h0 : u (Fin.cons (z 0) y) = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hu.2.2 h)
      simp [v, turn, f, h0]
  have h1 := S.radialAdj_opThree f x
  have h2 := S.radius_smul_opThreeAdj hx
    (((S.isTestFour_turn hu).slice (z 0)).1.1.differentiable (by simp) x)
  rw [e] at h2
  have h3 : S.opThreeAdj v x = -S.adjointSystem.opSpace (S.turn u) z := by
    rw [← hzx, (S.adjointSystem.slice_eq (S.isTestFour_turn hu) (z 0) x).1]
    simp [opThreeAdj, opThree, adjointSystem, spatial, spatialAdj, Fin.sum_univ_three, v]
    abel
  rw [← hzx, (S.slice_eq hu (z 0) x).1, (S.slice_eq hu (z 0) x).2, hzx, h1, ← radius_tail]
  change radius x • S.opThreeAdj v x = _ at h2
  rw [h3, euler] at h2
  linear_combination (norm := module) -h2

/-- It keeps supports. -/
theorem angularSpace_eq_zero {u : Coord → F} {z : Coord} (hz : z ∉ tsupport u) :
    S.angularSpace u z = 0 := by
  simp [angularSpace, fderiv_of_notMem_tsupport ℝ hz, image_eq_zero_of_notMem_tsupport hz]

/-- The symbols of the radius are continuous. -/
theorem continuous_radial_tail : (Continuous fun z : Coord => S.radialAdj (Fin.tail z)) ∧
    Continuous fun z : Coord => S.radialSymbol (Fin.tail z) :=
  ⟨(continuous_finsetSum _ fun b _ => (continuous_apply b).smul continuous_const).comp
      tailMap.continuous,
    (continuous_finsetSum _ fun b _ => (continuous_apply b).smul continuous_const).comp
      tailMap.continuous⟩

/-- It is continuous where `y > 0`. -/
theorem continuousAt_angularSpace {u : Coord → F} (hu : IsTestFour u) {z : Coord} (hz : 0 < z 3) :
    ContinuousAt (S.angularSpace u) z := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hr := S.continuous_radial_tail.1
  have hB : ContinuousAt (fun z : Coord => S.zero (Fin.tail z)) z :=
    (S.contDiffOn_zero.continuousOn.continuousAt
      (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).comp (f := tailMap)
        tailMap.continuous.continuousAt
  exact ((continuous_finsetSum _ fun b _ => ((hr.clm_comp continuous_const).sub
    ((continuous_apply b.succ).smul continuous_const)).clm_apply
      ((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousAt.add
    (hr.continuousAt.clm_apply (hB.clm_apply hu1.continuous.continuousAt))).sub
      hu1.continuous.continuousAt

/-- The symbol along the knot passes through the radial symbols. -/
theorem radialAdj_symbol (x : Fin 3 → ℝ) (p : F) :
    S.radialAdj x (S.symbol 0 p) = S.symbol 0 (S.radialSymbol x p) := by
  simp [radialAdj, radialSymbol, sum_apply, S.spatialAdj_symbol]

/-- **The product with the angular operator.** -/
theorem integral_radialAdj_op [FiniteDimensional ℝ F] {u : Coord → F} (hu : IsTestFour u) :
    ∫ z, (axisDist z)⁻¹ * ⟪S.radialAdj (Fin.tail z) (S.op u z), S.angularSpace u z⟫ =
      ∫ z, (axisDist z)⁻¹ * ‖S.angularSpace u z‖ ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hv := S.isTestFour_turn hu
  set v := S.turn u
  set p : Coord → F := fun z => fderiv ℝ u z (Pi.single 0 1)
  set T := S.angularSpace u
  have hp : Continuous p := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  set q : Coord → ℝ := fun z =>
    (axisDist z)⁻¹ * ⟪S.radialAdj (Fin.tail z) (S.opSpace u z) - T z, T z⟫
  have hA := S.integral_cross_knot hu
  have hA' := S.adjointSystem.integral_cross_knot hv
  have hR : ∀ {z : Coord}, 0 < z 3 → ContinuousAt (fun w => (axisDist w)⁻¹) z := fun hz =>
    continuous_axisDist.continuousAt.inv₀ (axisDist_pos hz).1.ne'
  have hr := S.continuous_radial_tail.1
  have iq : Integrable q := integrable_of_four hu.2.1 hu.2.2 (fun z hz => (hR hz).mul
    (((hr.continuousAt.clm_apply (S.continuousAt_opSpace hu1 hz)).sub
      (S.continuousAt_angularSpace hu hz)).inner (S.continuousAt_angularSpace hu hz)))
    fun z hz => by simp [q, T, S.angularSpace_eq_zero hz]
  have hq : ∫ z, q z = 0 := by
    have hc : ∀ c : ℝ, ∫ x : Fin 3 → ℝ, q (Fin.cons c x) = 0 := fun c => by
      have hf := (hu.slice c).1
      rw [← S.integral_cross_eq_zero hf.1 hf.2.1 hf.2.2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [q, T, (S.slice_eq hu c x).1, (S.slice_eq hu c x).2, Fin.tail_cons, ← radius_tail,
        S.radialAdj_opThree, add_sub_cancel_right, euler]
    have i0 : Integrable fun _ : Coord => (0 : ℝ) := integrable_zero _ _ _
    exact le_antisymm
      ((integral_le_of_slices iq i0 fun c => by simp [hc c]).trans_eq (integral_zero _ _))
      ((integral_zero _ _).ge.trans (integral_le_of_slices i0 iq fun c => by simp [hc c]))
  have hsq : ∀ z, axisDist z ^ 2 = ∑ b, Fin.tail z b ^ 2 := fun z => by
    rw [← radius_tail, radius_sq]
  have hadj : ∀ x, S.adjointSystem.radialSymbol x = S.radialAdj x := fun _ => rfl
  have hC : ∀ z, (axisDist z)⁻¹ * ⟪S.adjointSystem.symbol 0 (v z),
      S.adjointSystem.radialSymbol (Fin.tail z) (fderiv ℝ v z (Pi.single 0 1))⟫ =
      -((axisDist z)⁻¹ * ⟪S.symbol 0 (u z), S.radialSymbol (Fin.tail z) (p z)⟫) := fun z => by
    by_cases hz : z ∈ tsupport u
    · have hR0 := (axisDist_pos (hu.2.2 hz)).1.ne'
      rw [hadj, S.fderiv_turn hu, turn, map_smul, S.radialAdj_radialSymbol, ← hsq,
        show S.adjointSystem.symbol 0 (v z) = -S.symbol 0 (v z) from rfl]
      simp only [v, turn, map_smul, ← S.radialAdj_symbol, inner_neg_left, real_inner_smul_left,
        real_inner_smul_right, S.inner_radialAdj]
      field_simp
      rfl
    · simp [v, turn, image_eq_zero_of_notMem_tsupport hz]
  set a : Coord → ℝ := fun z => axisDist z * ⟪S.symbol 0 (p z), S.opSpace u z⟫
  set a' : Coord → ℝ := fun z => axisDist z *
    ⟪S.adjointSystem.symbol 0 (fderiv ℝ v z (Pi.single 0 1)), S.adjointSystem.opSpace v z⟫
  have haa : (∫ z, a z) + ∫ z, a' z = 0 := by
    simp only [hC, integral_neg] at hA'
    linarith
  have ia : Integrable a := integrable_of_four hu.2.1 hu.2.2
    (fun z hz => continuous_axisDist.continuousAt.mul (((S.symbol 0).continuous.comp
      hp).continuousAt.inner (S.continuousAt_opSpace hu1 hz)))
    fun z hz => by simp [a, S.opSpace_eq_zero hz]
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have ia' : Integrable a' := integrable_of_four hv.2.1 hv.2.2
    (fun z hz => continuous_axisDist.continuousAt.mul (((S.adjointSystem.symbol 0).continuous.comp
      ((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousAt.inner
        (S.adjointSystem.continuousAt_opSpace hv1 hz)))
    fun z hz => by simp [a', S.adjointSystem.opSpace_eq_zero hz]
  have iT : Integrable fun z => (axisDist z)⁻¹ * ‖T z‖ ^ 2 := integrable_of_four hu.2.1 hu.2.2
    (fun z hz => (hR hz).mul ((S.continuousAt_angularSpace hu hz).norm.pow 2))
    fun z hz => by simp [T, S.angularSpace_eq_zero hz]
  have key : ∀ z, (axisDist z)⁻¹ * ⟪S.radialAdj (Fin.tail z) (S.op u z), T z⟫ =
      1 / 2 * (a z + a' z) + q z + (axisDist z)⁻¹ * ‖T z‖ ^ 2 := fun z => by
    by_cases hz : z ∈ tsupport u
    · have hR0 := (axisDist_pos (hu.2.2 hz)).1.ne'
      have h2 := congrArg (fun w => ⟪S.radialAdj (Fin.tail z) (S.symbol 0 (p z)), w⟫)
        (S.two_smul_angularSpace hu (hu.2.2 hz))
      simp only [real_inner_smul_right, inner_sub_right] at h2
      rw [S.inner_radialAdj _ _ (S.radialAdj _ _), S.radialSymbol_radialAdj, ← hsq,
        real_inner_smul_right] at h2
      have h3 : a' z =
          -⟪S.radialAdj (Fin.tail z) (S.symbol 0 (p z)), S.adjointSystem.opSpace v z⟫ := by
        simp only [a', v, S.fderiv_turn hu, turn, S.radialAdj_symbol]
        rw [show ∀ w, S.adjointSystem.symbol 0 w = -S.symbol 0 w from fun _ => rfl, map_smul,
          inner_neg_left, real_inner_smul_left]
        field_simp
        rfl
      rw [h3, S.op_eq, map_add, inner_add_left]
      simp only [q, a, inner_sub_left, real_inner_self_eq_norm_sq]
      change 2 * ⟪_, T z⟫ = _ at h2
      field_simp
      linear_combination h2
    · have hz' : z ∉ tsupport v := fun h => hz (closure_mono
        (fun y (hy : v y ≠ 0) (hy' : u y = 0) => hy (by simp [v, turn, hy'])) h)
      simp [a, a', q, T, S.angularSpace_eq_zero hz, S.opSpace_eq_zero hz,
        S.adjointSystem.opSpace_eq_zero hz']
  have i1 : Integrable fun z => 1 / 2 * (a z + a' z) := (ia.add ia').const_mul _
  have i2 : Integrable fun z => 1 / 2 * (a z + a' z) + q z := i1.add iq
  simp only [key]
  rw [integral_add i2 iT, integral_add i1 iq, integral_const_mul, integral_add ia ia', haa, hq,
    mul_zero, zero_add, zero_add]

/-- The system along `x¹, x², y` is bounded by the whole one and the field. -/
theorem integral_opSpace_le {u : Coord → F} (hu : IsTestFour u) :
    ∫ z, axisDist z * ‖S.opSpace u z‖ ^ 2 ≤
      (∫ z, axisDist z * ‖S.op u z‖ ^ 2) + 1 / 4 * ∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  set p : Coord → F := fun z => fderiv ℝ u z (Pi.single 0 1)
  have hp : Continuous p := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hp0 : ∀ z ∉ tsupport u, p z = 0 := fun z hz => by simp [p, fderiv_of_notMem_tsupport ℝ hz]
  have hR := fun z => continuous_axisDist.continuousAt (x := z)
  have ib : Integrable fun z => axisDist z * ‖S.opSpace u z‖ ^ 2 :=
    integrable_of_four hu.2.1 hu.2.2 (fun z hz => (hR z).mul
      ((S.continuousAt_opSpace hu1 hz).norm.pow 2)) fun z hz => by simp [S.opSpace_eq_zero hz]
  have ip : Integrable fun z => axisDist z * ‖p z‖ ^ 2 := integrable_of_four hu.2.1 hu.2.2
    (fun z _ => (hR z).mul (hp.continuousAt.norm.pow 2)) fun z hz => by simp [hp0 z hz]
  have ic : Integrable fun z => 2 * (axisDist z * ⟪S.symbol 0 (p z), S.opSpace u z⟫) :=
    (integrable_of_four hu.2.1 hu.2.2 (fun z hz => (hR z).mul
      (((S.symbol 0).continuous.comp hp).continuousAt.inner (S.continuousAt_opSpace hu1 hz)))
      fun z hz => by simp [hp0 z hz]).const_mul 2
  have ij : Integrable fun z => 1 / 4 * ((axisDist z)⁻¹ * ‖u z‖ ^ 2) :=
    (integrable_of_four hu.2.1 hu.2.2 (fun z hz => ((hR z).inv₀ (axisDist_pos hz).1.ne').mul
      (hu1.continuous.continuousAt.norm.pow 2))
      fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]).const_mul _
  have ipb : Integrable fun z => axisDist z * ‖p z‖ ^ 2 + axisDist z * ‖S.opSpace u z‖ ^ 2 :=
    ip.add ib
  have he : ∫ z, axisDist z * ‖S.op u z‖ ^ 2 = (∫ z, axisDist z * ‖p z‖ ^ 2) +
      (∫ z, axisDist z * ‖S.opSpace u z‖ ^ 2) +
        2 * ∫ z, axisDist z * ⟪S.symbol 0 (p z), S.opSpace u z⟫ := by
    rw [← integral_const_mul, ← integral_add ip ib, ← integral_add ipb ic]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [S.op_eq, norm_add_sq_real, S.norm_symbol]
    ring
  have hx : -((∫ z, axisDist z * ‖p z‖ ^ 2) + 1 / 4 * ∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2) ≤
      2 * ∫ z, axisDist z * ⟪S.symbol 0 (p z), S.opSpace u z⟫ := by
    rw [S.integral_cross_knot hu, ← integral_const_mul, ← integral_add ip ij, ← integral_neg]
    refine integral_mono (ip.add ij).neg ?_ fun z => ?_
    · exact integrable_of_four hu.2.1 hu.2.2 (fun z hz =>
        ((hR z).inv₀ (axisDist_pos hz).1.ne').mul
          (((S.symbol 0).continuous.comp hu1.continuous).continuousAt.inner
            (((continuous_finsetSum _ fun b _ => (continuous_apply b).smul
              continuous_const).comp tailMap.continuous).clm_apply hp).continuousAt))
        fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
    by_cases hz : z ∈ tsupport u
    · have hR0 := (axisDist_pos (hu.2.2 hz)).1
      have h := abs_real_inner_le_norm (S.symbol 0 (u z)) (S.radialSymbol (Fin.tail z) (p z))
      rw [S.norm_symbol, S.norm_radialSymbol, radius_tail] at h
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (neg_le_of_abs_le h) (inv_nonneg.2 hR0.le))
      dsimp only
      rw [mul_neg, neg_le_neg_iff]
      field_simp
      nlinarith [sq_nonneg (‖u z‖ - 2 * (axisDist z * ‖p z‖))]
    · simp [image_eq_zero_of_notMem_tsupport hz, hp0 z hz]
  linarith

/-- The system of a field times a power of the distance to the knot. -/
theorem op_rpow_smul (a : ℝ) {u : Coord → F} {z : Coord} (hu : DifferentiableAt ℝ u z)
    (hz : 0 < z 3) : S.op (fun w => axisDist w ^ (-a) • u w) z =
      axisDist z ^ (-a) •
        (S.op u z - (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)) := by
  obtain ⟨L, hL, hL0, hLb, -⟩ := hasFDerivAt_axisDist hz
  have hR := (axisDist_pos hz).1
  have hφ := hL.rpow_const (p := -a) (Or.inl hR.ne')
  rw [S.op_smul hφ.differentiableAt hu, hφ.fderiv, Fin.sum_univ_succ]
  simp only [smul_apply, hL0, hLb, smul_eq_mul, mul_zero, Real.rpow_sub_one hR.ne', radialSymbol,
    Fin.sum_univ_three, allSymbol, spatial, Fin.tail, smul_sub]
  simp
  match_scalars <;> field_simp

/-- The image of a field, moved by the radial symbol, is square integrable. -/
theorem integrable_op_add {u : Coord → F} (hu : IsTestFour u) (a : ℝ) :
    Integrable fun z => axisDist z *
      ‖S.op u z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)‖ ^ 2 := by
  have hr := S.continuous_radial_tail.2
  exact integrable_of_four hu.2.1 hu.2.2 (fun z hz => continuous_axisDist.continuousAt.mul
    ((((S.continuousOn_op hu.1.contDiffOn).continuousAt (isOpen_upperFour.mem_nhds hz)).add
      (((continuousAt_const (y := a)).div (continuous_axisDist.continuousAt.pow 2)
        (pow_ne_zero 2 (axisDist_pos hz).1.ne')).smul
          (hr.clm_apply hu.1.continuous).continuousAt)).norm.pow 2))
    fun z hz => by simp [S.op_eq_zero hz, image_eq_zero_of_notMem_tsupport hz]

/-- The bound of the field by the product with the angular operator. -/
theorem integral_inv_axisDist_le [FiniteDimensional ℝ F] {γ a : ℝ}
    (hγ : ∀ u, IsTest u → γ ^ 2 * mass u ≤ S.angularEnergy u) (ha : |a| < γ) {u : Coord → F}
    (hu : IsTestFour u) :
    (γ - |a|) ^ 2 * ∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2 ≤ ∫ z, axisDist z *
      ‖S.op u z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)‖ ^ 2 := by
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have hγ0 : 0 < γ := (abs_nonneg a).trans_lt ha
  set T := S.angularSpace u
  set g : Coord → F := fun z => S.op u z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)
  have hR : ∀ {z : Coord}, 0 < z 3 → ContinuousAt (fun w => (axisDist w)⁻¹) z := fun hz =>
    continuous_axisDist.continuousAt.inv₀ (axisDist_pos hz).1.ne'
  have iu : Integrable fun z => (axisDist z)⁻¹ * ‖u z‖ ^ 2 := integrable_of_four hu.2.1 hu.2.2
    (fun z hz => (hR hz).mul (hu1.continuous.continuousAt.norm.pow 2))
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have iT : Integrable fun z => (axisDist z)⁻¹ * ‖T z‖ ^ 2 := integrable_of_four hu.2.1 hu.2.2
    (fun z hz => (hR hz).mul ((S.continuousAt_angularSpace hu hz).norm.pow 2))
    fun z hz => by simp [T, S.angularSpace_eq_zero hz]
  have ig : Integrable fun z => axisDist z * ‖g z‖ ^ 2 := S.integrable_op_add hu a
  have ic : Integrable fun z => (axisDist z)⁻¹ * ⟪S.radialAdj (Fin.tail z) (S.op u z), T z⟫ :=
    integrable_of_four hu.2.1 hu.2.2 (fun z hz => (hR hz).mul
      ((S.continuous_radial_tail.1.continuousAt.clm_apply ((S.continuousOn_op
        hu.1.contDiffOn).continuousAt (isOpen_upperFour.mem_nhds hz))).inner
          (S.continuousAt_angularSpace hu hz))) fun z hz => by simp [T, S.angularSpace_eq_zero hz]
  have hgap : γ ^ 2 * (∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2) ≤ ∫ z, (axisDist z)⁻¹ * ‖T z‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_le_of_slices (iu.const_mul _) iT fun c => ?_
    simp only [integral_const_mul, ← radius_tail, Fin.tail_cons, T, (S.slice_eq hu c _).2]
    exact hγ _ (hu.slice c).1
  set d := γ - |a|
  have hd : 0 < d := sub_pos.2 ha
  have i1 : Integrable fun z => γ ^ 2 * (axisDist z * ‖g z‖ ^ 2) +
      d ^ 2 * ((axisDist z)⁻¹ * ‖T z‖ ^ 2) := (ig.const_mul _).add (iT.const_mul _)
  have i2 : Integrable fun z => |a| * d * (γ ^ 2 * ((axisDist z)⁻¹ * ‖u z‖ ^ 2) +
      (axisDist z)⁻¹ * ‖T z‖ ^ 2) := ((iu.const_mul _).add iT).const_mul _
  have hle : 2 * γ * d * (∫ z, (axisDist z)⁻¹ * ‖T z‖ ^ 2) ≤
      γ ^ 2 * (∫ z, axisDist z * ‖g z‖ ^ 2) + d ^ 2 * (∫ z, (axisDist z)⁻¹ * ‖T z‖ ^ 2) +
        |a| * d * (γ ^ 2 * (∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2) +
          ∫ z, (axisDist z)⁻¹ * ‖T z‖ ^ 2) := by
    rw [← S.integral_radialAdj_op hu, ← integral_const_mul, S.integral_radialAdj_op hu,
      ← integral_const_mul (γ ^ 2), ← integral_const_mul (d ^ 2), ← integral_add (ig.const_mul _)
        (iT.const_mul _), ← integral_const_mul (γ ^ 2), ← integral_add (iu.const_mul _) iT,
      ← integral_const_mul (|a| * d), ← integral_add i1 i2]
    refine integral_mono (ic.const_mul _) (i1.add i2) fun z => ?_
    dsimp only
    by_cases hz : z ∈ tsupport u
    · have hR0 := (axisDist_pos (hu.2.2 hz)).1
      have e : S.radialAdj (Fin.tail z) (S.op u z) = S.radialAdj (Fin.tail z) (g z) - a • u z := by
        simp only [g, map_add, map_smul, S.radialAdj_radialSymbol, ← radius_sq, radius_tail,
          smul_smul, div_mul_cancel₀ a (pow_ne_zero 2 hR0.ne'), add_sub_cancel_right]
      have h1 := (le_abs_self _).trans
        (abs_real_inner_le_norm (S.radialAdj (Fin.tail z) (g z)) (T z))
      have h2 := (neg_le_abs _).trans (abs_real_inner_le_norm (a • u z) (T z))
      rw [norm_radialAdj, radius_tail] at h1
      rw [norm_smul, Real.norm_eq_abs] at h2
      rw [e, inner_sub_left]
      have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ 2 * γ * d by positivity)
      have h4 := sq_nonneg (γ * axisDist z * ‖g z‖ - d * ‖T z‖)
      have h5 := mul_nonneg (mul_nonneg (abs_nonneg a) hd.le) (sq_nonneg (γ * ‖u z‖ - ‖T z‖))
      field_simp
      linear_combination h3 + h4 + h5
    · simp [T, g, S.op_eq_zero hz, S.angularSpace_eq_zero hz, image_eq_zero_of_notMem_tsupport hz]
  have h := mul_le_mul_of_nonneg_left hgap (sq_nonneg d)
  have h' := mul_le_mul_of_nonneg_left hgap (mul_nonneg (abs_nonneg a) hd.le)
  refine le_of_mul_le_mul_left ?_ (pow_pos hγ0 2)
  have e : γ = d + |a| := by simp [d]
  rw [e] at hle h h' ⊢
  nlinarith

/-- The bound of the quotient by the height. -/
theorem exists_height_bound_of_gap [FiniteDimensional ℝ F] {γ a : ℝ}
    (hγ : ∀ u, IsTest u → γ ^ 2 * mass u ≤ S.angularEnergy u) (ha : |a| < γ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Coord → F, IsTestFour u →
      ∫ z, axisDist z * ((z 3 ^ 2)⁻¹ * ‖u z‖ ^ 2) ≤ C * ∫ z, axisDist z *
        ‖S.op u z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)‖ ^ 2 := by
  obtain ⟨_, _, C, hC, hsl⟩ := S.exists_slice_bound
  have hd : 0 < γ - |a| := sub_pos.2 ha
  refine ⟨C * (2 + (2 * a ^ 2 + 1 / 4) * ((γ - |a|) ^ 2)⁻¹), by positivity, fun u hu => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.1.of_le (by simp)
  have iu : Integrable fun z => (axisDist z)⁻¹ * ‖u z‖ ^ 2 := integrable_of_four hu.2.1 hu.2.2
    (fun z hz => (continuous_axisDist.continuousAt.inv₀ (axisDist_pos hz).1.ne').mul
      (hu1.continuous.continuousAt.norm.pow 2))
    fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]
  have ig := S.integrable_op_add hu a
  set g : Coord → F := fun z => S.op u z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z)
  have h3 : ∫ z, axisDist z * ‖S.op u z‖ ^ 2 ≤
      2 * (∫ z, axisDist z * ‖g z‖ ^ 2) + 2 * a ^ 2 * ∫ z, (axisDist z)⁻¹ * ‖u z‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ig.const_mul _)
      (iu.const_mul _)]
    refine integral_mono_of_nonneg (ae_of_all _ fun z => mul_nonneg (Real.sqrt_nonneg _)
      (sq_nonneg _)) ((ig.const_mul _).add (iu.const_mul _)) (ae_of_all _ fun z => ?_)
    dsimp only
    by_cases hz : z ∈ tsupport u
    · have hR0 := (axisDist_pos (hu.2.2 hz)).1
      have e : S.op u z = g z - (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (u z) :=
        (add_sub_cancel_right _ _).symm
      have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (g z) ((a / axisDist z ^ 2) •
        S.radialSymbol (Fin.tail z) (u z))) 2).trans add_sq_le
      rw [← e, norm_smul, S.norm_radialSymbol, radius_tail, mul_pow, mul_pow, Real.norm_eq_abs,
        sq_abs] at h
      refine (mul_le_mul_of_nonneg_left h hR0.le).trans_eq ?_
      field_simp
      rfl
    · simp [S.op_eq_zero hz, image_eq_zero_of_notMem_tsupport hz]
  have h4 := (le_inv_mul_iff₀ (pow_pos hd 2)).2 (S.integral_inv_axisDist_le hγ ha hu)
  refine (hsl u hu).2.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * a ^ 2 + 1 / 4 by positivity)
  linarith [S.integral_opSpace_le hu]

/-- **The bound from the gap.** -/
theorem hasBound_one_of_gap [FiniteDimensional ℝ F] {γ μ : ℝ}
    (hγ : ∀ u, IsTest u → γ ^ 2 * mass u ≤ S.angularEnergy u) (hμ : |μ - 1 / 2| < γ) :
    S.HasBound μ 1 := by
  obtain ⟨C, hC, hb⟩ := S.exists_height_bound_of_gap hγ hμ
  refine ⟨C.toNNReal, fun u hu => ?_⟩
  set a := μ - 1 / 2
  set w : Coord → F := fun z => axisDist z ^ (-a) • u z
  have hw : IsTestFour w := hu.of_support (fun z hz =>
    ((contDiffAt_axisDist hz).rpow_const_of_ne (axisDist_pos hz).1.ne').smul hu.1.contDiffAt)
    fun z hz => by simp [w, hz]
  have h := ENNReal.ofReal_le_ofReal (hb w hw)
  rw [ENNReal.ofReal_mul hC] at h
  have hs : ∀ z : Coord, 0 < z 3 →
      (axisDist z ^ (1 - μ)) ^ 2 = axisDist z * (axisDist z ^ (-a)) ^ 2 := fun z hz => by
    have hR := (axisDist_pos hz).1
    nth_rw 2 [← Real.rpow_one (axisDist z)]
    rw [← Real.rpow_mul_natCast hR.le, ← Real.rpow_mul_natCast hR.le, ← Real.rpow_add hR]
    congr 1
    push_cast
    ring
  have e1 : ∀ z, (axisWeight (1 - μ) (-1) z * ‖u z‖) ^ 2 =
      axisDist z * ((z 3 ^ 2)⁻¹ * ‖w z‖ ^ 2) := fun z => by
    by_cases hz : z ∈ tsupport u
    · simp only [w, axisWeight, norm_smul, mul_pow, hs z (hu.2.2 hz), Real.norm_eq_abs, sq_abs,
        Real.rpow_neg_one, inv_pow]
      ring
    · simp [w, image_eq_zero_of_notMem_tsupport hz]
  have e2 : ∀ z, (axisWeight (1 - 1 - (μ - 1)) (-(1 - 1)) z * ‖S.op u z‖) ^ 2 = axisDist z *
      ‖S.op w z + (a / axisDist z ^ 2) • S.radialSymbol (Fin.tail z) (w z)‖ ^ 2 := fun z => by
    by_cases hz : z ∈ tsupport u
    · rw [S.op_rpow_smul a (hu.1.differentiable (by simp) z) (hu.2.2 hz)]
      simp only [w, map_smul, smul_comm (a / axisDist z ^ 2), ← smul_add, sub_add_cancel, norm_smul,
        mul_pow, axisWeight, sub_self, neg_zero, Real.rpow_zero, Real.norm_eq_abs, sq_abs, mul_one]
      rw [show 0 - (μ - 1) = 1 - μ by ring, hs z (hu.2.2 hz)]
      ring
    · have hz' : z ∉ tsupport w := fun h' => hz (tsupport_smul_subset_right _ _ h')
      simp [S.op_eq_zero hz, S.op_eq_zero hz', image_eq_zero_of_notMem_tsupport hz']
  rw [weightMass_eq μ 1 hu.2.1 hu.2.2 hu.1.continuous.continuousOn fun z hz =>
      image_eq_zero_of_notMem_tsupport hz, weightMass_eq (μ - 1) (1 - 1) hu.2.1 hu.2.2
      (S.continuousOn_op hu.1.contDiffOn) fun z hz => S.op_eq_zero hz]
  simp only [e1, e2]
  exact h

end KapustinWitten.KnotEstimate.System

end

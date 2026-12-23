/-
Circle-valued maps on the complement of a knot that runs along the great circle on one side.
-/
import Canon.Lemmas.Knot.Solvable.FramingLift
import Canon.Lemmas.Knot.SphereTubeMap

/-!
# A circle-valued map that is round on one side

Let the knot `K` of the 3-sphere agree with the great circle `x₂ = x₃ = 0` in the region
`s x₀ > -η`, for a sign `s`.  Then some map of the complement of `K` to the circle is the angle
of `x₂ + i x₃` wherever `s x₀ ≥ 0`.

The region without the circle is the product of a circle and a convex set of the pair `(x₀, x₁)`,
so a map that winds once around the circle differs there from the angle by a function with a real
logarithm, which is switched off towards `s x₀ = -η`.

## Main results

* `Knot.Tube.exists_circleMap_round`: the map.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

/-- The continuous real functions of two variables, periodic in the first one, evaluated at an
argument of a nonzero complex number, are continuous. -/
theorem ContinuousOn.continuous_comp_arg {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set (ℝ × Y)} {H : ℝ × Y → ℝ} (hH : ContinuousOn H D) (hD : IsOpen D) {z : X → ℂ}
    (hz : Continuous z) (hz0 : ∀ x, z x ≠ 0) {q : X → Y} (hq : Continuous q)
    (hmem : ∀ x θ, (θ, q x) ∈ D)
    (hper : ∀ x θ (m : ℤ), H (θ + m * (2 * Real.pi), q x) = H (θ, q x)) :
    Continuous fun x => H (Complex.arg (z x), q x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : z x ∈ Complex.slitPlane
  · have hc : ContinuousAt (fun y => (Complex.arg (z y), q y)) x :=
      ((Complex.continuousAt_arg hx).comp hz.continuousAt).prodMk hq.continuousAt
    exact (hH.continuousAt (hD.mem_nhds (hmem x _))).comp
      (f := fun y => (Complex.arg (z y), q y)) hc
  · have hx' : -z x ∈ Complex.slitPlane :=
      (Complex.mem_slitPlane_or_neg_mem_slitPlane (hz0 x)).resolve_left hx
    have hc : ContinuousAt (fun y => (Complex.arg (-z y) + Real.pi, q y)) x :=
      (((Complex.continuousAt_arg hx').comp (f := fun y => -z y) hz.continuousAt.neg).add
        continuousAt_const).prodMk hq.continuousAt
    have h1 : (fun y => H (Complex.arg (z y), q y)) =
        fun y => H (Complex.arg (-z y) + Real.pi, q y) := by
      funext y
      have h := Complex.arg_neg_coe_angle (hz0 y)
      have h' : ((Complex.arg (-z y) + Real.pi : ℝ) : Real.Angle) = Complex.arg (z y) := by
        rw [Real.Angle.coe_add, h, add_assoc, Real.Angle.coe_pi_add_coe_pi, add_zero]
      obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h'
      rw [show Complex.arg (-z y) + Real.pi = Complex.arg (z y) + m * (2 * Real.pi) by linarith,
        hper]
    rw [h1]
    exact (hH.continuousAt (hD.mem_nhds (hmem x _))).comp
      (f := fun y => (Complex.arg (-z y) + Real.pi, q y)) hc

namespace Knot.SumTubes

/-- The point `(a, b, √(1 - a² - b²) e^{iθ})` of the 3-sphere is off the great circle. -/
theorem exists_spherePoint_offCircle {a b : ℝ} (h : a ^ 2 + b ^ 2 < 1) (θ : ℝ) :
    ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (y : EuclideanSpace ℝ (Fin 4)) = !₂[a, b, Real.sqrt (1 - a ^ 2 - b ^ 2) * Real.cos θ,
        Real.sqrt (1 - a ^ 2 - b ^ 2) * Real.sin θ] ∧
      ¬ (y.1 2 = 0 ∧ y.1 3 = 0) := by
  refine ⟨⟨!₂[a, b, Real.sqrt (1 - a ^ 2 - b ^ 2) * Real.cos θ,
    Real.sqrt (1 - a ^ 2 - b ^ 2) * Real.sin θ], ?_⟩, rfl, ?_⟩
  · rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp
    have := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 - b ^ 2 by linarith)
    linear_combination this + Real.sqrt (1 - a ^ 2 - b ^ 2) ^ 2 * Real.cos_sq_add_sin_sq θ
  · rintro ⟨h2, h3⟩
    have hr : Real.sqrt (1 - a ^ 2 - b ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    simp [hr] at h2 h3
    have := Real.cos_sq_add_sin_sq θ
    rw [h2, h3] at this
    norm_num at this

end Knot.SumTubes

open Knot.SumTubes

namespace Knot.Tube

/-- **A circle-valued map that is round on one side.**  If the knot agrees with the great circle
where `s x₀ > -η` and the tube has a round meridian there, then some map of the complement to the
circle is the angle of `x₂ + i x₃` where `s x₀ ≥ 0`. -/
theorem exists_circleMap_round {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (T : Tube K) {s η : ℝ} (hη : 0 < η)
    (hK : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      -η < s * y.1 0 → (y ∈ range (K 0) ↔ y.1 2 = 0 ∧ y.1 3 = 0))
    {t₀ r : ℝ} (hr : 0 < r) (ht₀ : 0 < s * Real.cos t₀)
    (hT : ∀ θ : ℝ, T 0 (t₀, Complex.exp (θ * Complex.I)) =
      SphereTube.tubeMap 0 (t₀, r • Complex.exp (θ * Complex.I))) :
    ∃ u : C(↥(range (K 0))ᶜ, Circle), ∀ x : ↥(range (K 0))ᶜ, 0 ≤ s * x.1.1 0 →
      u x = Circle.exp (Complex.arg ⟨x.1.1 2, x.1.1 3⟩) := by
  obtain ⟨u, L, hL, hLp⟩ : ∃ (u : C(↥(range (K 0))ᶜ, Circle)) (L : C(ℝ × ℝ, ℝ)),
      (∀ t θ : ℝ, Circle.exp (L (t, θ)) = u ⟨T 0 (t, Complex.exp (θ * Complex.I)),
        T.apply_notMem_range 0 t (Complex.exp_ne_zero _)⟩) ∧
      ∀ t θ, L (t, θ + 2 * Real.pi) = L (t, θ) + 2 * Real.pi := by
    obtain ⟨u, L, hL, h | h⟩ := T.exists_circleMap_lift
    · exact ⟨u, L, hL, h⟩
    · exact ⟨u⁻¹, -L, fun t θ => by simp [Circle.exp_neg, hL],
        fun t θ => by simp [h]; ring⟩
  set D : Set (ℝ × ℝ × ℝ) := {p | p.2.1 ^ 2 + p.2.2 ^ 2 < 1 ∧ -η < s * p.2.1} with hDdef
  have hDo : IsOpen D := by
    have h1 : IsOpen {p : ℝ × ℝ × ℝ | p.2.1 ^ 2 + p.2.2 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {p : ℝ × ℝ × ℝ | -η < s * p.2.1} :=
      isOpen_lt continuous_const (by fun_prop)
    exact h1.inter h2
  have hDc : Convex ℝ D := by
    rintro ⟨θ, a, b⟩ ⟨h1, h2⟩ ⟨θ', a', b'⟩ ⟨h1', h2'⟩ l m hl hm hlm
    simp only [hDdef, mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
    have hm' : m = 1 - l := by linarith
    subst hm'
    rcases hl.eq_or_lt with rfl | hl'
    · simp [h1', h2']
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (mul_nonneg hl hm) (sq_nonneg (a - a')),
        mul_nonneg (mul_nonneg hl hm) (sq_nonneg (b - b')),
        mul_lt_mul_of_pos_left h1 hl', mul_le_mul_of_nonneg_left h1'.le hm]
    · nlinarith [mul_lt_mul_of_pos_left h2 hl', mul_le_mul_of_nonneg_left h2'.le hm]
  choose P hP hPc using fun p : D => exists_spherePoint_offCircle p.2.1 p.1.1
  have hPs : ∀ p : D, -η < s * (P p).1 0 := fun p => by
    rw [hP p]
    simpa using p.2.2
  have hPK : ∀ p : D, P p ∈ (range (K 0))ᶜ := fun p h => hPc p ((hK _ (hPs p)).1 h)
  have hPcont : Continuous P := by
    refine continuous_induced_rng.2 ?_
    have : (fun p : D => ((P p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))) = fun p : D =>
          !₂[p.1.2.1, p.1.2.2, Real.sqrt (1 - p.1.2.1 ^ 2 - p.1.2.2 ^ 2) * Real.cos p.1.1,
            Real.sqrt (1 - p.1.2.1 ^ 2 - p.1.2.2 ^ 2) * Real.sin p.1.1] := funext hP
    change Continuous fun p : D => ((P p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4))
    rw [this]
    fun_prop
  -- the core of the window
  set ρ₀ := SphereTube.rho (t₀, r • (1 : ℂ)) with hρ₀
  have hρ₀pos : 0 < ρ₀ := SphereTube.rho_pos _
  have hρsq : ρ₀ ^ 2 = 1 + r ^ 2 := by
    rw [hρ₀, SphereTube.rho_sq]
    simp [abs_of_pos hr]
  set q₀ : ℝ × ℝ := (ρ₀⁻¹ * Real.cos t₀, ρ₀⁻¹ * Real.sin t₀) with hq₀
  have hq₀sq : q₀.1 ^ 2 + q₀.2 ^ 2 = ρ₀⁻¹ ^ 2 := by
    show (ρ₀⁻¹ * Real.cos t₀) ^ 2 + (ρ₀⁻¹ * Real.sin t₀) ^ 2 = _
    linear_combination ρ₀⁻¹ ^ 2 * Real.cos_sq_add_sin_sq t₀
  have hq₀D : ∀ θ : ℝ, (θ, q₀) ∈ D := fun θ => by
    refine ⟨?_, ?_⟩
    · show q₀.1 ^ 2 + q₀.2 ^ 2 < 1
      rw [hq₀sq, inv_pow, hρsq]
      exact inv_lt_one_of_one_lt₀ (by nlinarith)
    · have : 0 < ρ₀⁻¹ * (s * Real.cos t₀) := by positivity
      show -η < s * (ρ₀⁻¹ * Real.cos t₀)
      nlinarith
  have hsqrt : Real.sqrt (1 - q₀.1 ^ 2 - q₀.2 ^ 2) = ρ₀⁻¹ * r := by
    rw [Real.sqrt_eq_iff_eq_sq _ (by positivity)]
    · rw [sub_sub, hq₀sq, mul_pow, inv_pow, hρsq]
      field_simp
      ring
    · rw [sub_sub, hq₀sq, sub_nonneg, inv_pow, hρsq]
      exact inv_le_one_of_one_le₀ (by nlinarith)
  have hPT : ∀ θ : ℝ, P ⟨(θ, q₀), hq₀D θ⟩ = T 0 (t₀, Complex.exp (θ * Complex.I)) := fun θ => by
    rw [hT]
    refine Subtype.ext ?_
    rw [hP]
    show _ = SphereTube.tubeFun 0 (t₀, r • Complex.exp (θ * Complex.I))
    have hrho : SphereTube.rho (t₀, r • Complex.exp (θ * Complex.I)) = ρ₀ := by
      simp [hρ₀, SphereTube.rho, Complex.norm_exp_ofReal_mul_I]
    rw [SphereTube.tubeFun, hrho]
    have hsqrt' : Real.sqrt (1 - (ρ₀⁻¹ * Real.cos t₀) ^ 2 - (ρ₀⁻¹ * Real.sin t₀) ^ 2) =
        ρ₀⁻¹ * r := hsqrt
    ext i
    fin_cases i <;>
      simp [hsqrt', hq₀, SphereTube.twist, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, mul_assoc]
  -- the logarithm over the window
  have : ContractibleSpace D := hDc.contractibleSpace ⟨_, hq₀D 0⟩
  have : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  obtain ⟨F, hF⟩ := Circle.exists_lift_of_forall_map_eq_one
    ⟨fun p : D => u ⟨P p, hPK p⟩, u.continuous.comp (hPcont.subtype_mk _)⟩
    ⟨_, hq₀D 0⟩ fun α => by rw [Subsingleton.elim α 1, map_one]
  have hsh : ∀ p : ℝ × ℝ × ℝ, p ∈ D → (p.1 + 2 * Real.pi, p.2) ∈ D := fun p hp => hp
  obtain ⟨n, hn⟩ := exists_forall_eq_add_int_mul_two_pi
    (f := fun p : D => F ⟨_, hsh p.1 p.2⟩) (g := F) (by fun_prop) F.continuous fun p => by
      rw [hF, hF p]
      refine congrArg u (Subtype.ext (Subtype.ext ?_))
      simp [hP]
  obtain ⟨m, hm⟩ := exists_forall_eq_add_int_mul_two_pi
    (f := fun θ : ℝ => F ⟨(θ, q₀), hq₀D θ⟩) (g := fun θ => L (t₀, θ))
    (F.continuous.comp ((by fun_prop : Continuous fun θ : ℝ => (θ, q₀)).subtype_mk _))
    (by fun_prop) fun θ => by
      rw [hF, hL]
      exact congrArg u (Subtype.ext (hPT θ))
  have hn1 : (n : ℝ) = 1 := by
    have h1 : F ⟨(0 + 2 * Real.pi, q₀), hq₀D _⟩ =
        F ⟨(0, q₀), hq₀D 0⟩ + n * (2 * Real.pi) := hn ⟨(0, q₀), hq₀D 0⟩
    have h2 := hm (0 + 2 * Real.pi)
    have h3 := hm 0
    rw [hLp] at h2
    refine mul_right_cancel₀ Real.two_pi_pos.ne' ?_
    linarith
  set H : ℝ × ℝ × ℝ → ℝ := fun p => if h : p ∈ D then F ⟨p, h⟩ - p.1 else 0 with hHdef
  have hHc : ContinuousOn H D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : D.domRestrict H = fun p => F p - p.1.1 := funext fun p => dif_pos p.2
    rw [h1]
    fun_prop
  have hHper : ∀ θ q, ((θ, q) : ℝ × ℝ × ℝ) ∈ D → ∀ k : ℤ,
      H (θ + k * (2 * Real.pi), q) = H (θ, q) := fun θ q hq k => by
    have hp : Function.Periodic (fun θ => H (θ, q)) (2 * Real.pi) := fun θ' => by
      have h' : ((θ' + 2 * Real.pi, q) : ℝ × ℝ × ℝ) ∈ D := hq
      have h'' : ((θ', q) : ℝ × ℝ × ℝ) ∈ D := hq
      have e := hn ⟨(θ', q), h''⟩
      simp only [hn1] at e
      simp only [hHdef, dif_pos h', dif_pos h'', e]
      ring
    exact hp.int_mul k θ
  -- the coordinates of the part of the complement in the window
  set V : Set ↥(range (K 0))ᶜ := {x | -η < s * x.1.1 0} with hV
  have hx0 : Continuous fun x : ↥(range (K 0))ᶜ => s * x.1.1 0 := by fun_prop
  have hVo : IsOpen V := isOpen_lt continuous_const hx0
  set z : ↥(range (K 0))ᶜ → ℂ := fun x => ⟨x.1.1 2, x.1.1 3⟩ with hzdef
  have hz : Continuous z := by
    have : z = fun x => ((x.1.1 2 : ℝ) : ℂ) + ((x.1.1 3 : ℝ) : ℂ) * Complex.I := by
      funext x
      apply Complex.ext <;> simp [hzdef]
    rw [this]
    fun_prop
  have hz0 : ∀ x ∈ V, z x ≠ 0 := fun x hx h =>
    x.2 ((hK x.1 hx).2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩)
  set q : ↥(range (K 0))ᶜ → ℝ × ℝ := fun x => (x.1.1 0, x.1.1 1) with hqdef
  have hsum : ∀ x, (q x).1 ^ 2 + (q x).2 ^ 2 + ‖z x‖ ^ 2 = 1 := fun x => by
    have h : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by simp
    rw [norm_sq_eq_sum_four] at h
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [hzdef, hqdef]
    linarith
  have hqD : ∀ x ∈ V, ∀ θ : ℝ, (θ, q x) ∈ D := fun x hx θ => by
    refine ⟨?_, hx⟩
    have h1 := hsum x
    have h2 : 0 < ‖z x‖ ^ 2 := pow_pos (norm_pos_iff.2 (hz0 x hx)) 2
    show (q x).1 ^ 2 + (q x).2 ^ 2 < 1
    linarith
  have hG : ContinuousOn (fun x => H (Complex.arg (z x), q x)) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hHc.continuous_comp_arg hDo (z := fun x : V => z x) (by fun_prop)
      (fun x => hz0 x x.2) (q := fun x : V => q x) (by fun_prop) (fun x => hqD x x.2)
      fun x θ k => hHper θ _ (hqD x x.2 θ) k
  set χ : ↥(range (K 0))ᶜ → ℝ := fun x => max 0 (min 1 (1 + s * x.1.1 0 / (η / 2))) with hχ
  have hχ0 : ∀ x, s * x.1.1 0 ≤ -(η / 2) → χ x = 0 := fun x hx => by
    have : s * x.1.1 0 / (η / 2) ≤ -1 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have hχ1 : ∀ x, 0 ≤ s * x.1.1 0 → χ x = 1 := fun x hx => by
    have : 0 ≤ s * x.1.1 0 / (η / 2) := by positivity
    simp only [hχ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hχc : Continuous χ := by fun_prop
  have hcorr : Continuous fun x => χ x * H (Complex.arg (z x), q x) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ V
    · exact hχc.continuousAt.mul (hG.continuousAt (hVo.mem_nhds hx))
    · have hopen : {y | s * y.1.1 0 < -(η / 2)} ∈ 𝓝 x := by
        refine (isOpen_lt hx0 continuous_const).mem_nhds ?_
        have : s * x.1.1 0 ≤ -η := le_of_not_gt hx
        show s * x.1.1 0 < -(η / 2)
        linarith
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hopen] with y hy
      rw [hχ0 y (le_of_lt hy), zero_mul]
  refine ⟨⟨fun x => u x * Circle.exp (-(χ x * H (Complex.arg (z x), q x))),
    u.continuous.mul (Circle.exp.continuous.comp hcorr.neg)⟩, fun x hx => ?_⟩
  have hxV : x ∈ V := lt_of_lt_of_le (neg_lt_zero.2 hη) hx
  have hpD := hqD x hxV (Complex.arg (z x))
  have hpt : P ⟨_, hpD⟩ = x.1 := by
    refine Subtype.ext ?_
    rw [hP]
    have h1 : Real.sqrt (1 - x.1.1 0 ^ 2 - x.1.1 1 ^ 2) = ‖z x‖ := by
      rw [show 1 - x.1.1 0 ^ 2 - x.1.1 1 ^ 2 = ‖z x‖ ^ 2 by
        linarith [show x.1.1 0 ^ 2 + x.1.1 1 ^ 2 + ‖z x‖ ^ 2 = 1 from hsum x],
        Real.sqrt_sq (norm_nonneg _)]
    ext i
    fin_cases i <;> simp [h1, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg, hqdef, hzdef]
  have hu : Circle.exp (F ⟨_, hpD⟩) = u x :=
    (hF ⟨_, hpD⟩).trans (congrArg u (Subtype.ext hpt))
  show u x * Circle.exp (-(χ x * H (Complex.arg (z x), q x))) = _
  rw [hχ1 x hx, one_mul, ← hu, ← Circle.exp_add]
  simp only [hHdef, dif_pos hpD]
  congr 1
  ring

end Knot.Tube

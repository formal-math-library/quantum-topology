/-
Connecting paths whose planes do not turn.
-/
import Canon.Lemmas.KnotContact.LinkGrading.LinkPhase

/-!
# Connecting paths whose planes do not turn

A plane that projects onto the tangent plane of the sphere of covectors has a phase in an interval
of length one.  So a connecting path of such planes over one point of the sphere has no choice of
turns, and its shift only depends on the sheet of the torus on which it begins.  Such paths exist
for every knot and point.

## Main results

* `KnotContact.ConnectingPath.hasShift_of_linearIndependent`: the shift is zero if the knot is
  curved against the covector at which the path begins, and one if it is curved in its direction.
* `KnotContact.ConnectingPath.exists_linearIndependent`: the paths.
-/

open EmbeddedKahler Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- The signed area of the projection of a frame to the tangent plane at `u` of the sphere of
covectors.  The projection of a vector `(δq, δp)` is its covector part `δp`. -/
def frameArea (u : Space) (v : Fin 2 → Phase) : ℝ :=
  ⟪u, cross (v 0).2 (v 1).2⟫

/-- The area form on two vectors in coordinates of the tangent plane. -/
theorem sphereVolume_coordinates {u T : Space} (hu : ‖u‖ = 1) (hT : ‖T‖ = 1) (huT : ⟪u, T⟫ = 0)
    (a b c d : ℂ) : sphereVolume u ![a • realVector T + b • realVector (cross u T),
      c • realVector T + d • realVector (cross u T)] = a * d - b * c := by
  have h1 := ofReal_inner u u
  have h2 := ofReal_inner T T
  have h3 := ofReal_inner u T
  rw [real_inner_self_eq_norm_sq, hu] at h1
  rw [real_inner_self_eq_norm_sq, hT] at h2
  rw [huT] at h3
  rw [sphereVolume_apply]
  simp [realVector, cross, crossProduct] at h1 h2 h3 ⊢
  linear_combination (-(a * d - b * c)) * ((T 0 * T 0 + T 1 * T 1 + T 2 * T 2) * h1 + h2 -
    (u 0 * T 0 + u 1 * T 1 + u 2 * T 2) * h3)

/-- On real vectors the area form is the area. -/
theorem volume_realVector (u v w : Space) :
    sphereVolume u ![realVector v, realVector w] = (⟪u, cross v w⟫ : ℝ) := by
  rw [sphereVolume_apply, ofReal_inner]
  simp [realVector, cross, crossProduct]
  ring

/-- A plane that projects onto the tangent plane of the sphere has an area in the complex plane
without the negative real numbers, relative to the area of the projection. -/
theorem IsLegendrianFrame.volume_div_mem_slitPlane {x : Phase} {v : Fin 2 → Phase}
    (h : IsLegendrianFrame x v) (h0 : LinearIndependent ℝ fun i => (v i).2) :
    frameArea x.2 v ≠ 0 ∧
      sphereVolume x.2 (projectedFrame x v) / frameArea x.2 v ∈ Complex.slitPlane := by
  obtain ⟨T, hT, hxT⟩ := exists_unit_tangent x.2
  have hu := h.norm_eq
  have hdec {w : Space} (hw : ⟪x.2, w⟫ = 0) : ∃ a b : ℝ, w = a • T + b • cross x.2 T :=
    ⟨_, _, eq_smul_add_smul_of_inner_eq_zero ⟨hu, hT, (real_inner_comm _ _).trans hxT⟩
      ((real_inner_comm _ _).trans hw)⟩
  have hy (i : Fin 2) : ⟪x.2, (v i).1 - ⟪x.1, x.2⟫ • (v i).2⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, h.contact, h.tangent, mul_zero, sub_zero]
  obtain ⟨a, b, h1⟩ := hdec (h.tangent 0)
  obtain ⟨c, d, h2⟩ := hdec (h.tangent 1)
  obtain ⟨e, f, h3⟩ := hdec (hy 0)
  obtain ⟨g, k, h4⟩ := hdec (hy 1)
  have hη : sphereVolume x.2 (projectedFrame x v) =
      (a + Complex.I * e) * (d + Complex.I * k) - (b + Complex.I * f) * (c + Complex.I * g) := by
    rw [← sphereVolume_coordinates hu hT hxT]
    congr 1
    funext i
    have h5 (a b c d : ℝ) : realVector (a • T + b • cross x.2 T) +
        Complex.I • realVector (c • T + d • cross x.2 T) = (a + Complex.I * c : ℂ) • realVector T +
          (b + Complex.I * d : ℂ) • realVector (cross x.2 T) := by
      ext j
      simp [realVector]
      ring
    fin_cases i
    · exact (congrArg₂ (fun w w' => realVector w + Complex.I • realVector w') h1 h3).trans
        (h5 a b e f)
    · exact (congrArg₂ (fun w w' => realVector w + Complex.I • realVector w') h2 h4).trans
        (h5 c d g k)
  have huu : ⟪x.2, x.2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hTT : ⟪T, T⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hT, one_pow]
  have hBB : ⟪cross x.2 T, cross x.2 T⟫ = 1 := by
    rw [inner_cross_cross, huu, hTT, hxT, zero_mul, sub_zero, one_mul]
  have hTB : ⟪T, cross x.2 T⟫ = 0 := (inner_self_cross x.2 T).2
  have hA : frameArea x.2 v = a * d - b * c := by
    have h5 (a b : ℝ) : realVector (a • T + b • cross x.2 T) =
        (a : ℂ) • realVector T + (b : ℂ) • realVector (cross x.2 T) := by
      ext j
      simp [realVector]
    have h6 := volume_realVector x.2 (v 0).2 (v 1).2
    rw [h1, h2, h5, h5, sphereVolume_coordinates hu hT hxT, ← h1, ← h2] at h6
    rw [frameArea]
    exact_mod_cast h6.symm
  have hD : a * d - b * c ≠ 0 := fun h5 => by
    have h6 := LinearIndependent.pair_iff.1 ((linearIndependent_equiv' (Equiv.refl _)
      (funext fun i => by fin_cases i <;> rfl)).1 h0 : LinearIndependent ℝ ![(v 0).2, (v 1).2])
    have h7 := h6 c (-a) (by rw [h1, h2]; linear_combination (norm := module) (-h5) • cross x.2 T)
    have h8 := h6 d (-b) (by rw [h1, h2]; linear_combination (norm := module) h5 • T)
    have h9 := h6 1 0 (by rw [h1, neg_eq_zero.1 h7.2, neg_eq_zero.1 h8.2]; simp)
    exact one_ne_zero h9.1
  have hs : a * g + b * k = c * e + d * f := by
    have h5 := h.isotropic
    rw [eq_add_of_sub_eq h3, eq_add_of_sub_eq h4, h1, h2] at h5
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hTT,
      hBB, hTB, real_inner_comm T (cross x.2 T)] at h5
    linarith
  rw [hA]
  refine ⟨hD, ?_⟩
  have hre : (sphereVolume x.2 (projectedFrame x v)).re = a * d - b * c - (e * k - f * g) := by
    rw [hη]
    simp
    ring
  have him : (sphereVolume x.2 (projectedFrame x v)).im = a * k + e * d - b * g - f * c := by
    rw [hη]
    simp
    ring
  rw [Complex.mem_slitPlane_iff, Complex.div_ofReal_re, Complex.div_ofReal_im, hre, him, or_comm,
    or_iff_not_imp_left, not_not, div_eq_zero_iff, or_iff_left hD]
  intro h5
  have h6 : (a * d - b * c - (e * k - f * g)) * (a * d - b * c) =
      (a * d - b * c) ^ 2 + (e * d - g * b) ^ 2 + (a * g - c * e) ^ 2 := by
    linear_combination -(e * d - g * b) * h5 - (a * g - c * e) * hs
  rw [← mul_div_mul_right _ _ hD, h6]
  exact div_pos (by positivity) (mul_self_pos.2 hD)

/-- The argument of a product of a positive number with a number of the circle. -/
theorem arg_eq_of_eq_mul_exp {w : ℂ} {r a : ℝ} (hr : 0 < r) (ha : a ∈ Ioc (-Real.pi) Real.pi)
    (hw : w = r * Complex.exp (a * Complex.I)) : Complex.arg w = a := by
  rw [hw, Complex.exp_mul_I, Complex.arg_mul_cos_add_sin_mul_I hr ha]

namespace ConnectingPath

variable {δ : ConnectingPath K p}

/-- The area of the planes along the path relative to that of their projections. -/
def relativeArea (δ : ConnectingPath K p) (t : unitInterval) : ℂ :=
  sphereVolume (δ.point t).2 (projectedFrame (δ.point t) (δ.frame t)) /
    frameArea (δ.point t).2 (δ.frame t)

/-- For a path of planes that do not turn, the angles in `(-π, π)` give a lift of the phases. -/
theorem exists_isLift_of_linearIndependent
    (h : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) :
    ∃ φ, δ.IsLift φ ∧ ∀ t, φ t = Complex.arg (δ.relativeArea t) / Real.pi := by
  have hs (t : unitInterval) : frameArea (δ.point t).2 (δ.frame t) ≠ 0 ∧
      δ.relativeArea t ∈ Complex.slitPlane :=
    (δ.isLegendrianFrame t).volume_div_mem_slitPlane (h t)
  have hA : Continuous fun t => frameArea (δ.point t).2 (δ.frame t) := by
    have h1 := δ.point.continuous
    have h2 (i : Fin 2) : Continuous fun t => δ.frame t i :=
      (continuous_apply i).comp δ.frame.continuous
    simp only [frameArea, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [cross, crossProduct]
    simp
    fun_prop
  have hc : Continuous δ.relativeArea :=
    δ.continuous_volume.div (Complex.continuous_ofReal.comp hA) fun t =>
      Complex.ofReal_ne_zero.2 (hs t).1
  have hπ := Real.pi_ne_zero
  refine ⟨⟨fun t => Complex.arg (δ.relativeArea t) / Real.pi,
    (continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (f := δ.relativeArea)
      (Complex.continuousAt_arg (hs t).2) hc.continuousAt).div_const _⟩, fun t => ?_, fun t => rfl⟩
  obtain ⟨hl, hv⟩ := (δ.isLegendrianFrame t).volume_ne_zero
  obtain ⟨z, hz, hz'⟩ := FurtherTheory.SymplecticKhovanov.exists_phase hl hv
  rw [projectedSpan_eq_span (δ.isLegendrianFrame t)]
  suffices hE : Circle.exp (2 * Real.pi * (Complex.arg (δ.relativeArea t) / Real.pi)) = z from
    hE ▸ hz
  refine Circle.ext ?_
  have hw : δ.relativeArea t ≠ 0 := Complex.slitPlane_ne_zero (hs t).2
  have h1 := Complex.norm_mul_exp_arg_mul_I (δ.relativeArea t)
  have h2 : (2 * Real.pi * (Complex.arg (δ.relativeArea t) / Real.pi) : ℝ) =
      Complex.arg (δ.relativeArea t) + Complex.arg (δ.relativeArea t) := by
    field_simp
    ring
  have h3 : sphereVolume (δ.point t).2 (projectedFrame (δ.point t) (δ.frame t)) =
      frameArea (δ.point t).2 (δ.frame t) * δ.relativeArea t :=
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hs t).1)).symm
  have h4 : (‖δ.relativeArea t‖ : ℂ) ≠ 0 := by simpa
  have h5 := Complex.ofReal_ne_zero.2 (hs t).1
  rw [hz', h3, norm_mul, Complex.norm_real, Complex.ofReal_mul, mul_pow, mul_pow,
    ← Complex.ofReal_pow ‖frameArea _ _‖, Real.norm_eq_abs, sq_abs, Complex.ofReal_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 h5), h2, Circle.exp_add,
    Circle.coe_mul, Circle.coe_exp, ← sq, eq_div_iff (pow_ne_zero 2 h4), ← mul_pow,
    mul_comm (Complex.exp _), h1]

/-- At the fibre sphere the lift is the standard one. -/
theorem arg_relativeArea_one (h : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) :
    Complex.arg (δ.relativeArea 1) / Real.pi = fibrePhase (δ.point 1) := by
  obtain ⟨h1, hu⟩ := δ.target_mem
  have hA := ((δ.isLegendrianFrame 1).volume_div_mem_slitPlane (h 1)).1
  have ht (i : Fin 2) : (δ.frame 1 i).1 = 0 := by
    have h2 := δ.target_tangent i
    rw [show δ.point 1 = (p, (δ.point 1).2) from Prod.ext h1 rfl] at h2
    exact ((Checks.LagrangianProjection.mem_tangentConeAt_unitFibre hu).1 h2).1
  set z := ⟪(δ.point 1).1, (δ.point 1).2⟫ with hz
  have h2 : projectedFrame (δ.point 1) (δ.frame 1) = fun i => (1 - z * Complex.I : ℂ) •
      ![realVector (δ.frame 1 0).2, realVector (δ.frame 1 1).2] i := by
    funext i
    have h3 : projectedFrame (δ.point 1) (δ.frame 1) i =
        (1 - z * Complex.I : ℂ) • realVector (δ.frame 1 i).2 := by
      rw [projectedFrame, ht, ← hz]
      ext j
      simp [realVector]
      ring
    fin_cases i <;> exact h3
  have h3 : δ.relativeArea 1 = (1 - z * Complex.I) ^ 2 := by
    rw [relativeArea, h2, AlternatingMap.map_smul_univ, volume_realVector]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hA)
  have h6 := Real.neg_pi_div_two_lt_arctan z
  have h7 := Real.arctan_lt_pi_div_two z
  rw [arg_eq_of_eq_mul_exp (r := 1 + z ^ 2) (a := -2 * Real.arctan z) (by positivity)
    ⟨by linarith, by linarith⟩, fibrePhase]
  rw [h3, one_sub_mul_I, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity)]
  congr 2
  push_cast
  ring

/-- At the torus the lift is the standard one or one less. -/
theorem arg_relativeArea_zero (h : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) :
    liftCurvature K (δ.point 0) ≠ 0 ∧
    Complex.arg (δ.relativeArea 0) / Real.pi = liftPhase K (δ.point 0) -
      if liftCurvature K (δ.point 0) < 0 then 0 else 1 := by
  have hx := δ.source_mem
  obtain ⟨hT, hu, huT⟩ := isUnitPair_liftTangent hx
  have hA := ((δ.isLegendrianFrame 0).volume_div_mem_slitPlane (h 0)).1
  rw [liftPhase, relativeArea]
  set x := δ.point 0
  set T := liftTangent K x
  set κ := liftCurvature K x
  set z := ⟪x.1, x.2⟫ with hz
  obtain ⟨a, b, h1⟩ := (mem_tangentConeAt_iff hx).1 (δ.source_tangent 0)
  obtain ⟨c, d, h2⟩ := (mem_tangentConeAt_iff hx).1 (δ.source_tangent 1)
  have hc : cross T x.2 = -cross x.2 T := by
    ext i
    fin_cases i <;> simp [cross, crossProduct, mul_comm]
  have h3 (a b : ℝ) : realVector (-(a * κ) • T + b • cross T x.2) =
      (-(a * κ) : ℂ) • realVector T + (-b : ℂ) • realVector (cross x.2 T) := by
    rw [hc]
    ext j
    simp [realVector]
  have h4 : frameArea x.2 (δ.frame 0) = κ * (a * d - b * c) := by
    have h5 := volume_realVector x.2 (δ.frame 0 0).2 (δ.frame 0 1).2
    rw [h1, h2, h3, h3, sphereVolume_coordinates hu hT huT, ← h1, ← h2] at h5
    rw [frameArea]
    have h6 : ((κ * (a * d - b * c) : ℝ) : ℂ) =
        (⟪x.2, cross (δ.frame 0 0).2 (δ.frame 0 1).2⟫ : ℝ) := by
      rw [← h5]
      push_cast
      ring
    exact_mod_cast h6.symm
  have h5 : sphereVolume x.2 (projectedFrame x (δ.frame 0)) =
      -(Complex.I * (1 + (z + Complex.I) * κ) * (1 - z * Complex.I)) * (a * d - b * c) := by
    have h6 (i : Fin 2) {a b : ℝ} (h : δ.frame 0 i = (a • T, -(a * κ) • T + b • cross T x.2)) :
        projectedFrame x (δ.frame 0) i =
          (a * (Complex.I * (1 + (z + Complex.I) * κ)) : ℂ) • realVector T +
            (-(b * (1 - z * Complex.I)) : ℂ) • realVector (cross x.2 T) := by
      rw [projectedFrame, h, ← hz]
      dsimp only
      rw [hc]
      ext j
      simp [realVector]
      linear_combination -(a * κ * T j) * Complex.I_sq
    have h7 : projectedFrame x (δ.frame 0) = ![_, _] :=
      funext fun i => by
        fin_cases i
        exacts [h6 0 h1, h6 1 h2]
    rw [h7, sphereVolume_coordinates hu hT huT]
    ring
  rw [h4] at hA
  obtain ⟨hκ, hD⟩ := mul_ne_zero_iff.1 hA
  refine ⟨hκ, ?_⟩
  have hπ := Real.pi_ne_zero
  set N := ‖(1 + (z + Complex.I) * κ : ℂ)‖ * √(1 + z ^ 2)
  have h6 : sphereVolume x.2 (projectedFrame x (δ.frame 0)) / (κ * (a * d - b * c) : ℝ) =
      (-(N / κ) : ℝ) * Complex.exp ((Real.pi * spherePhase κ z : ℝ) * Complex.I) := by
    have h7 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
    have h8 : (a * d - b * c : ℂ) ≠ 0 := by exact_mod_cast hD
    rw [h5, ChordGrading.coeff_mul_eq]
    push_cast
    field_simp
    exact congrArg Neg.neg (Complex.ofReal_mul _ _).symm
  have hN : 0 < N := mul_pos (norm_pos_iff.2
    (Complex.slitPlane_ne_zero (one_add_mul_mem_slitPlane κ z))) (by positivity)
  obtain ⟨M, hM, h7, -, h8, h9⟩ := tangentAngle_eq κ z
  have h10 := Real.neg_pi_div_two_lt_arctan z
  have h11 := Real.arctan_lt_pi_div_two z
  have h12 : Real.pi * spherePhase κ z = tangentAngle κ z - Real.arctan z := by
    rw [spherePhase_eq]
    field_simp
  rw [h4, h6]
  rcases hκ.lt_or_gt with hκ | hκ
  · have h13 : tangentAngle κ z < Real.pi / 2 := by
      by_contra! h14
      have h15 := Real.cos_nonpos_of_pi_div_two_le_of_le h14 (by linarith)
      nlinarith
    rw [if_pos hκ, arg_eq_of_eq_mul_exp (neg_pos.2 (div_neg_of_pos_of_neg hN hκ))
      ⟨by linarith, by linarith⟩ rfl, sub_zero, mul_div_cancel_left₀ _ hπ]
  · have h13 : Real.pi / 2 < tangentAngle κ z := by
      by_contra! h14
      have h15 := Real.cos_nonneg_of_mem_Icc ⟨h8.le, h14⟩
      nlinarith
    rw [if_neg hκ.not_gt, arg_eq_of_eq_mul_exp (r := N / κ)
      (a := Real.pi * spherePhase κ z - Real.pi) (div_pos hN hκ) ⟨by linarith, by linarith⟩,
      sub_div, mul_div_cancel_left₀ _ hπ, div_self hπ]
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
    push_cast
    ring

/-- **The shift of a path whose planes do not turn.** -/
theorem hasShift_of_linearIndependent
    (h : ∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) :
    δ.HasShift (if liftCurvature K (δ.point 0) < 0 then 0 else 1) := by
  obtain ⟨φ, hφ, h1⟩ := exists_isLift_of_linearIndependent h
  refine ⟨φ, hφ, ?_⟩
  rw [h1, h1, arg_relativeArea_one h, (arg_relativeArea_zero h).2]
  split_ifs <;> simp

end ConnectingPath

/-- **Paths whose planes do not turn** begin at every point of the torus at which the knot is curved
in the direction of the covector or against it. -/
theorem ConnectingPath.exists_linearIndependent {x : Phase} (hx : x ∈ unitConormal K)
    (h : liftCurvature K x ≠ 0) (p : Space) :
    ∃ δ : ConnectingPath K p, (∀ t, LinearIndependent ℝ fun i => (δ.frame t i).2) ∧
      δ.point 0 = x := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := exists_frames hx h p
  have hu := (isUnitPair_liftTangent hx).2.1
  obtain ⟨y, hy, h6, h7⟩ : ∃ y : C(unitInterval, Phase), (∀ t, (y t).2 = x.2) ∧ y 0 = x ∧
      y 1 = (p, x.2) :=
    ⟨⟨fun t => ((1 - t : ℝ) • x.1 + (t : ℝ) • p, x.2), by fun_prop⟩, fun _ => rfl, by simp, by simp⟩
  refine ⟨⟨y, v, fun t => ?_, h6 ▸ hx, h6 ▸ h4, h7 ▸ ⟨rfl, hu⟩, h7 ▸ h5⟩, h3, h6⟩
  rw [← hy t] at hu h1
  exact ⟨hu, fun i => (h1 t i).1, fun i => (h1 t i).2, h2 t, .of_comp (LinearMap.snd ..) (h3 t)⟩

end KnotContact

end

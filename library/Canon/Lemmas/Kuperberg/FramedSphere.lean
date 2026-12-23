/-
A framed Heegaard diagram of genus zero of the 3-sphere with its quaternion framing.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.EquatorChart
import Canon.Lemmas.Kuperberg.FramedZeroChart
import Canon.Lemmas.Manifold.QuaternionFrame
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The framed Heegaard diagram of genus zero of the 3-sphere

The 3-sphere of unit quaternions carries the framing `p ↦ (p i, p j, p k)`
(`Manifold.quatFrame`). Its splitting into the hemispheres `x₀ ≥ 0` and `x₀ ≤ 0` has genus
zero, so a Heegaard diagram on it has no circles and no crossings. A framed diagram in the
sense of `Kuperberg.IsFramedHeegaardCode` asks in addition for the zeros of the projection of
the first framing vector field `p ↦ p i` to the Heegaard sphere `x₀ = 0`. The derivatives of
the function `h = -x₀` along the frame at `p` are `(x₁, x₂, x₃)`, so this projection vanishes
on the sphere `x₀ = 0` at the two points `i` and `-i` only. Both lie in the image of the open
unit disc of one chart, and around the unit circle of this chart the projection turns twice:
its index is `2`, the Euler characteristic of the 2-sphere. On the unit circle the projection
is a field of quadratic forms in the coordinates of the chart, whose only zero in the disc is
the centre: this is the combing of the diagram inside the disc, with one zero of index `2`.

* `Kuperberg.isOppositePair_equatorChart`: `Kuperberg.equatorChart` takes the unit disc of the
  plane to a disc whose zeros `i` and `-i` have index `1` and are of opposite types.
* `Kuperberg.hasCombingIndex_quatFrame_equatorChart`: the index around the unit circle of the
  chart is `2`.
* `Kuperberg.isIndexTwoChart_equatorChart`: the chart shows the zero of index `2` of the combing
  of the diagram.
* `Kuperberg.isFramedHeegaardCode_sphere`: the framed Heegaard diagram.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter Metric Module

namespace Kuperberg

/-! ### Gradients in the quaternion frame -/

/-- The derivatives of a linear form of `ℝ⁴`, restricted to the 3-sphere, along the vectors of
the quaternion frame. -/
theorem frameGradient_quatFrame (l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 3) :
    frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l (q : EuclideanSpace ℝ (Fin 4))) p i =
      l (Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p :=
    (contMDiff_coe_sphere p).mdifferentiableAt one_ne_zero
  have hl : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) l
      (p : EuclideanSpace ℝ (Fin 4)) := l.differentiableAt.mdifferentiableAt
  have hcomp : (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l
      (q : EuclideanSpace ℝ (Fin 4))) =
      l ∘ (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) := rfl
  unfold frameGradient
  rw [hcomp, mfderiv_comp p hl hι, mfderiv_eq_fderiv, l.fderiv]
  exact congrArg l (Manifold.mvfderiv_coe_quatFrame p _)

/-- The derivatives of the function `-x₀` on the 3-sphere along the three vectors of the
quaternion frame at `p` are the coordinates `x₁`, `x₂`, `x₃` of `p`. -/
theorem frameGradient_quatFrame_neg_proj_zero (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (i : Fin 3) :
    frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) p i =
      (p : EuclideanSpace ℝ (Fin 4)) i.succ := by
  rw [frameGradient_quatFrame]
  change -(Manifold.quatMul (p : EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single i 1)) 0 = _
  rw [Manifold.quatMul_apply_zero]
  fin_cases i <;> simp

/-! ### The combing of the equator of the 3-sphere -/

/-- The vector `-(4/25) (1 + 4 cos 2s, 4 sin 2s)` turns twice when `s` runs once around the
circle: `(π + 2s - arctan (sin 2s / (4 + cos 2s))) / 2π` is an angle of it. -/
theorem isAngle_combing (s : ℝ) :
    IsAngle (-(4 / 25) * (1 + 4 * Real.cos (2 * s))) (-(16 / 25) * Real.sin (2 * s))
      ((π + 2 * s - Real.arctan (Real.sin (2 * s) / (4 + Real.cos (2 * s)))) / (2 * π)) := by
  have hπ := Real.pi_pos
  have h4 : 0 < 4 + Real.cos (2 * s) := by linarith [Real.neg_one_le_cos (2 * s)]
  have hCS := Real.cos_sq_add_sin_sq (2 * s)
  set C := Real.cos (2 * s) with hC
  set S := Real.sin (2 * s) with hS
  set t := S / (4 + C) with ht'
  have ht : t * (4 + C) = S := by
    rw [ht']
    field_simp
  have hκ : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
  have hsin : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
    have h := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hκ.ne'] at h
    exact h
  set κ := Real.cos (Real.arctan t) with hκ'
  have e : 2 * π * ((π + 2 * s - Real.arctan t) / (2 * π)) = 2 * s - Real.arctan t + π := by
    field_simp
    ring
  unfold IsAngle
  rw [e, Real.sin_add_pi, Real.cos_add_pi, Real.sin_sub, Real.cos_sub, hsin, ← hC, ← hS, ← hκ']
  constructor
  · linear_combination (-(4 * κ / 25)) * ht + (-(16 * κ * t / 25)) * hCS
  · have hSt : 0 ≤ S * t := by
      rw [ht', mul_div_assoc']
      exact div_nonneg (mul_self_nonneg S) h4.le
    have h1 : -(4 / 25) * (1 + 4 * C) * -(C * κ + S * (t * κ)) +
        -(16 / 25) * S * -(S * κ - C * (t * κ)) = 4 / 25 * κ * (C + 4 + S * t) := by
      linear_combination (16 * κ / 25) * hCS
    rw [h1]
    have h2 : 0 < C + 4 + S * t := by linarith
    positivity

/-- The projection of the first vector of the quaternion frame to the equator of the 3-sphere
has index `2` around the unit circle of the chart. -/
theorem hasCombingIndex_quatFrame_equatorChart :
    HasCombingIndex (I := 𝓡 3) Manifold.quatFrame equatorChart 2 := by
  have h4 : ∀ s : ℝ, 4 + Real.cos (2 * s) ≠ 0 := fun s =>
    (by linarith [Real.neg_one_le_cos (2 * s)] : 0 < 4 + Real.cos (2 * s)).ne'
  refine ⟨fun s => (π + 2 * s - Real.arctan (Real.sin (2 * s) / (4 + Real.cos (2 * s)))) /
    (2 * π), ?_, fun s => ?_, fun s => ?_⟩
  · have hq : Continuous fun s : ℝ => Real.sin (2 * s) / (4 + Real.cos (2 * s)) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div
        (continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))) h4
    exact ((continuous_const.add (continuous_const.mul continuous_id)).sub
      (Real.continuous_arctan.comp hq)).div_const _
  · have hπ := Real.pi_pos
    have e : 2 * (s + 2 * π) = 2 * s + (2 : ℤ) * (2 * π) := by push_cast; ring
    simp only [e, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    push_cast
    field_simp
    ring
  · obtain ⟨hX, hY⟩ := quatFrame_symm_mfderiv_equatorChart_circle s
    rw [hX, hY]
    exact isAngle_combing s

/-- The chart `Kuperberg.equatorChart` straightens the equator `x₀ = 0` of the 3-sphere, with the
side `x₀ < 0` above. -/
theorem isSurfaceChart_equatorChart :
    IsSurfaceChart (Manifold.sphereOrientation 3)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
        (q : EuclideanSpace ℝ (Fin 4))) equatorChart := by
  refine ⟨contMDiff_equatorChart, equatorChart_injective, equatorChart_preserves, fun v => ?_⟩
  have hD := equatorChartDen_pos v
  have hval : (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
      ((equatorChart v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
        4 * v 2 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) := by
    simp [coe_equatorChart, equatorChartMap_apply_zero]
    ring
  beta_reduce
  rw [hval]
  rcases lt_trichotomy (v 2) 0 with h | h | h
  · rw [sign_neg h, sign_neg (div_neg_of_neg_of_pos (by linarith) hD)]
  · rw [h]
    simp
  · rw [sign_pos h, sign_pos (div_pos (by linarith) hD)]

/-- The first coordinates, in the quaternion frame, of the two coordinate directions of the
chart at a point of its plane: positive multiples of `4y² - 4x² - 1` and `-8xy`. -/
theorem quatFrame_symm_mfderiv_equatorChart {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    (Manifold.quatFrame (equatorChart v)).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart v (EuclideanSpace.single 0 (1 : ℝ))) 0 =
      4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2 * (4 * v 1 ^ 2 - 4 * v 0 ^ 2 - 1) ∧
    (Manifold.quatFrame (equatorChart v)).symm
        (mfderiv (𝓡 3) (𝓡 3) equatorChart v (EuclideanSpace.single 1 (1 : ℝ))) 0 =
      4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2 * (-(8 * v 0 * v 1)) := by
  have hD := (equatorChartDen_pos v).ne'
  rw [Manifold.quatFrame_symm_apply, Manifold.quatFrame_symm_apply,
      mvfderiv_coe_mfderiv_equatorChart,
    mvfderiv_coe_mfderiv_equatorChart, coe_equatorChart, fderiv_equatorChartMap_single_zero,
    fderiv_equatorChartMap_single_one]
  constructor <;>
    · simp [PiLp.inner_apply, Fin.sum_univ_four, Manifold.quatMul_apply_zero,
        Manifold.quatMul_apply_one, Manifold.quatMul_apply_two, Manifold.quatMul_apply_three,
        equatorChartMap_apply_zero, equatorChartMap_apply_one, equatorChartMap_apply_two,
        equatorChartMap_apply_three, hv]
      simp only [hv, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hD
      field_simp
      ring

/-- For the quaternion frame the zeros of the combing in the plane of the chart
`Kuperberg.equatorChart` are its points `(0, ± 1/2, 0)`. -/
theorem isCombingZero_equatorChart_iff {v : EuclideanSpace ℝ (Fin 3)} (hv : v 2 = 0) :
    IsCombingZero (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) (equatorChart v) ↔
      v = !₂[0, 1 / 2, 0] ∨ v = !₂[0, -(1 / 2), 0] := by
  have hD := (equatorChartDen_pos v).ne'
  unfold IsCombingZero
  rw [frameGradient_quatFrame_neg_proj_zero, frameGradient_quatFrame_neg_proj_zero]
  change equatorChartMap v 2 = 0 ∧ equatorChartMap v 3 = 0 ↔ _
  rw [equatorChartMap_apply_two, equatorChartMap_apply_three, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hD, or_false]
  constructor
  · rintro ⟨h0, h1⟩
    have h0' : v 0 = 0 := by linarith
    rw [h0', hv] at h1
    have h2 : (v 1 - 1 / 2) * (v 1 + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · left
      ext i
      fin_cases i <;> simp [h0', hv]
      linarith
    · right
      ext i
      fin_cases i <;> simp [h0', hv]
      linarith
  · rintro (rfl | rfl) <;> simp <;> norm_num

/-- At the point `(0, e, 0)` of the chart `Kuperberg.equatorChart`, where `e = ± 1/2`, the
combing has a zero of index `1`: the derivative of the projection there has positive
determinant. -/
theorem exists_isZeroChart_equatorChart {e : ℝ} (he : e ^ 2 = 1 / 4) :
    ∃ χ, IsZeroChart (Manifold.sphereOrientation 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
            (q : EuclideanSpace ℝ (Fin 4))) χ 1 ∧ χ 0 = equatorChart !₂[0, e, 0] := by
  have hx : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := hasFDerivAt_fst
  have hy : HasFDerivAt (fun p : ℝ × ℝ => e + p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 :=
    hasFDerivAt_snd.const_add e
  have hX := (((hy.pow 2).const_mul 4).fun_sub ((hx.pow 2).const_mul 4)).sub_const 1
  have hY := ((hx.const_mul 8).fun_mul hy).neg
  refine exists_isZeroChart_one isSurfaceChart_equatorChart (c := !₂[0, e, 0]) rfl
    (G := fun p => (4 * (e + p.2) ^ 2 - 4 * p.1 ^ 2 - 1, -(8 * p.1 * (e + p.2))))
    (by fun_prop) (by simp [he]) (hX.prodMk hY) ?_ (fun x y => ?_) ?_
  · simp
    nlinarith
  · set v : EuclideanSpace ℝ (Fin 3) := !₂[0, e, 0] + !₂[x, y, 0] with hv
    obtain ⟨h1, h2⟩ := quatFrame_symm_mfderiv_equatorChart (v := v) (by simp [hv])
    refine ⟨4 / (4 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) + 1) ^ 2, ?_, h1.trans ?_, h2.trans ?_⟩
    · have := equatorChartDen_pos v
      positivity
    · simp [hv]
    · simp [hv]
  · rw [Metric.eventually_nhds_iff]
    refine ⟨1 / 2, by norm_num, fun v hv hv2 hz => ?_⟩
    have hcoord := (PiLp.norm_apply_le (v - !₂[0, e, 0]) 1).trans_lt (by rwa [← dist_eq_norm])
    simp only [PiLp.sub_apply, Real.norm_eq_abs] at hcoord
    have h2 : (e - 1 / 2) * (e + 1 / 2) = 0 := by linear_combination he
    rcases (isCombingZero_equatorChart_iff hv2).1 hz with rfl | rfl <;>
      rcases mul_eq_zero.1 h2 with h | h
    · rw [show e = 1 / 2 by linarith]
    · rw [show e = -(1 / 2) by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = 1 / 2 by linarith] at hcoord
      norm_num at hcoord
    · rw [show e = -(1 / 2) by linarith]

/-- In the chart `Kuperberg.equatorChart` of the equator the projection of `p ↦ p i` vanishes at
two points only, `i` and `-i`, each a zero of index `1`, and they are of opposite types. -/
theorem isOppositePair_equatorChart :
    IsOppositePair (Manifold.sphereOrientation 3) Manifold.quatFrame
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
        (q : EuclideanSpace ℝ (Fin 4))) equatorChart := by
  obtain ⟨χu, hu, hu0⟩ := exists_isZeroChart_equatorChart (e := 1 / 2) (by norm_num)
  obtain ⟨χl, hl, hl0⟩ := exists_isZeroChart_equatorChart (e := -(1 / 2)) (by norm_num)
  have hpt : ∀ e : ℝ, e ^ 2 = 1 / 4 →
      (!₂[0, e, 0] : EuclideanSpace ℝ (Fin 3)) ∈ unitDisc := fun e he => by
    refine ⟨rfl, ?_⟩
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    simp [he]
    norm_num
  refine ⟨χu, χl, hu, hl, ?_, ?_, ?_⟩
  · rw [hu0, frameGradient_quatFrame_neg_proj_zero]
    change 0 < equatorChartMap _ 1
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hl0, frameGradient_quatFrame_neg_proj_zero]
    change equatorChartMap _ 1 < 0
    rw [equatorChartMap_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hu0, hl0]
    ext p
    constructor
    · rintro ⟨⟨v, hv, rfl⟩, hz⟩
      exact (isCombingZero_equatorChart_iff hv.1).1 hz |>.imp (congrArg equatorChart)
        (congrArg equatorChart)
    · rintro (rfl | rfl)
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩, (isCombingZero_equatorChart_iff rfl).2 (Or.inl rfl)⟩
      · exact ⟨⟨_, hpt _ (by norm_num), rfl⟩, (isCombingZero_equatorChart_iff rfl).2 (Or.inr rfl)⟩

/-! ### The framed Heegaard diagram of genus zero of the 3-sphere -/

/-- The chart `Kuperberg.equatorChart` shows the zero of index `2` of the combing of the equator
`x₀ = 0` of the 3-sphere for the quaternion frame. On the unit circle of the chart the projection
of `p ↦ p i` has the coordinates `-(4/25) (5 v₀² - 3 v₁²)` and `-(32/25) v₀ v₁`; this pair of
quadratic forms is a continuous field on the disc whose only zero is the centre. -/
theorem isIndexTwoChart_equatorChart :
    IsIndexTwoChart (Manifold.sphereOrientation 3) Manifold.quatFrame
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (-(EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))
        (q : EuclideanSpace ℝ (Fin 4))) equatorChart := by
  refine ⟨isSurfaceChart_equatorChart,
    ⟨fun v => (-(4 / 25) * (5 * v 0 ^ 2 - 3 * v 1 ^ 2), -(32 / 25) * (v 0 * v 1)), ?_,
      fun v hv => ⟨fun hb => ?_, fun hv0 => ?_⟩, fun s => ?_⟩,
    hasCombingIndex_quatFrame_equatorChart, isOppositePair_equatorChart⟩
  · have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 0 :=
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) => v 1 :=
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
    exact (Continuous.prodMk (continuous_const.mul (((continuous_const.mul (h0.pow 2)).sub
      (continuous_const.mul (h1.pow 2))))) (continuous_const.mul (h0.mul h1))).continuousOn
  · have hb1 : -(4 / 25) * (5 * v 0 ^ 2 - 3 * v 1 ^ 2) = 0 := congrArg Prod.fst hb
    have hb2 : -(32 / 25) * (v 0 * v 1) = 0 := congrArg Prod.snd hb
    have h01 : v 0 * v 1 = 0 := by linarith
    have hv0 : v 0 = 0 := by
      rcases mul_eq_zero.1 h01 with h | h
      · exact h
      · rw [h] at hb1
        nlinarith [sq_nonneg (v 0)]
    have hv1 : v 1 = 0 := by
      rw [hv0] at hb1
      nlinarith [sq_nonneg (v 1)]
    ext i
    fin_cases i
    · simpa using hv0
    · simpa using hv1
    · simpa using hv.1
  · rw [hv0]
    simp
  · obtain ⟨hX, hY⟩ := quatFrame_symm_mfderiv_equatorChart_circle s
    rw [hX, hY]
    have h1 := Real.cos_sq_add_sin_sq s
    refine Prod.ext ?_ ?_
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.cos_two_mul]
      linear_combination (12 / 25 : ℝ) * h1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Real.sin_two_mul]
      ring

/-- A point of the equator `x₀ = 0` of the 3-sphere with `x₂ = x₃ = 0` lies in the open unit disc
of the chart. -/
theorem exists_equatorChart_eq (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0)
    (h2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0) (h3 : (p : EuclideanSpace ℝ (Fin 4)) 3 = 0) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 ∧ ‖v‖ < 1 ∧ equatorChart v = p := by
  have hsq := Manifold.sum_sq_of_mem_sphere_fin_four p
  rw [h0, h2, h3] at hsq
  have h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = 1 := by linarith
  refine ⟨!₂[0, (p : EuclideanSpace ℝ (Fin 4)) 1 / 2, 0], rfl, ?_, ?_⟩
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have e : (!₂[(0 : ℝ), (p : EuclideanSpace ℝ (Fin 4)) 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 0 ^
        2 +
        (!₂[(0 : ℝ), (p : EuclideanSpace ℝ (Fin 4)) 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (!₂[(0 : ℝ), (p : EuclideanSpace ℝ (Fin 4)) 1 / 2, 0] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 =
          1 / 4 := by
      simp
      linarith
    rw [e]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · apply Subtype.ext
    rw [coe_equatorChart]
    ext i
    fin_cases i
    · simp [equatorChartMap_apply_zero, h0]
    · simp [equatorChartMap_apply_one]
      have e : 4 * ((p : EuclideanSpace ℝ (Fin 4)) 1 / 2) ^ 2 + 1 = 2 := by
        linear_combination h1
      rw [e]
      ring
    · simp [equatorChartMap_apply_two, h2]
    · simp [equatorChartMap_apply_three, h3]
      left
      linear_combination h1

/-- The 3-sphere of unit quaternions, with its standard orientation and the framing by `p i`,
`p j`, `p k`, has a framed Heegaard diagram of genus zero: the two hemispheres `x₀ ≥ 0` and
`x₀ ≤ 0`, no circles and no crossings. The projection of `p i` to the equator vanishes at the
two points `±i`, which lie in one disc around which it has index `2`; the combing of the diagram
has one zero in this disc. -/
theorem isFramedHeegaardCode_sphere
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {X : Type*} [IsEmpty X]
    (lower upper : Fin 0 → ℝ × List X) (n t : X → ℤ) :
    IsFramedHeegaardCode (Manifold.sphereOrientation 3) Manifold.quatFrame
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1)}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace.single 0 1) ≤ 0}
      α β lower upper n t := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  set l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := -(EuclideanSpace.proj (0 : Fin 4)) with hl
  have hlval : ∀ x : EuclideanSpace ℝ (Fin 4), l x = -x 0 := fun x => rfl
  have hgrad : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (i : Fin 3),
      frameGradient (I := 𝓡 3) Manifold.quatFrame
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l (q : EuclideanSpace ℝ (Fin 4))) p i
          =
        (p : EuclideanSpace ℝ (Fin 4)) i.succ :=
    frameGradient_quatFrame_neg_proj_zero
  refine ⟨⟨Manifold.continuous_quatFrame, Manifold.quatFrame_orientation⟩,
    (Manifold3.isHeegaardSplitting_hemispheres (E := EuclideanSpace ℝ (Fin 4)) (by simp)
      (EuclideanSpace.single 0 1) (by simp)).isHeegaardDiagram_zero α β,
    fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l (q : EuclideanSpace ℝ (Fin 4)), ?_, ?_,
        ?_, ?_, ?_⟩
  · exact l.contMDiff.comp contMDiff_coe_sphere
  · ext p
    simp [hlval, EuclideanSpace.inner_single_right]
  · ext p
    simp [hlval, EuclideanSpace.inner_single_right]
  · intro p hp
    by_contra hcon
    have hcon' : ∀ i : Fin 3, frameGradient (I := 𝓡 3) Manifold.quatFrame
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => l (q : EuclideanSpace ℝ (Fin 4))) p i =
            0 :=
      fun i => by_contra fun hi => hcon ⟨i, hi⟩
    have hsq := Manifold.sum_sq_of_mem_sphere_fin_four p
    have h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      have h : l (p : EuclideanSpace ℝ (Fin 4)) = 0 := hp
      rw [hlval] at h
      linarith
    have h1 := hcon' 0
    have h2 := hcon' 1
    have h3 := hcon' 2
    rw [hgrad] at h1 h2 h3
    have h1' : (p : EuclideanSpace ℝ (Fin 4)) 1 = 0 := h1
    have h2' : (p : EuclideanSpace ℝ (Fin 4)) 2 = 0 := h2
    have h3' : (p : EuclideanSpace ℝ (Fin 4)) 3 = 0 := h3
    rw [h0, h1', h2', h3'] at hsq
    norm_num at hsq
  · refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
      fun i => i.elim0, fun j => j.elim0,
      ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
        isEmptyElim, fun i₀ => i₀.elim0, fun i₀ => i₀.elim0, fun j₀ => j₀.elim0⟩,
      equatorChart, isIndexTwoChart_equatorChart, fun v _ i => i.elim0, fun p hp hz => ?_⟩
    refine Or.inr (Or.inr ?_)
    obtain ⟨h1, h2⟩ := hz
    rw [hgrad] at h1 h2
    have h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      have h : l (p : EuclideanSpace ℝ (Fin 4)) = 0 := hp
      rw [hlval] at h
      linarith
    obtain ⟨v, hv2, hv, hvp⟩ := exists_equatorChart_eq p h0 h1 h2
    exact ⟨v, ⟨hv2, hv.le⟩, hvp⟩

end Kuperberg

/-
The two stages that take a turned planar arc to an arc through the pole in the fixed great circle.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.ArcAngles
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.PlanarMotion
import Canon.Lemmas.Lasagna.Pole.Rotation

/-!
# Stages of a turned planar arc

The turns of a planar arc are deformed, keeping the pole off, to the turns of an arc whose last
coordinate and height run once along a half circle; this arc is then pushed into the fixed great
circle of the turns while the pole moves away in a circle round it.  At the end the link stands
still and the pole runs round the point of the arc at the old pole.

## Main results

* `FloerLinks.SphereLoops.IsPlanarArc.exists_stages`: the two families.
-/

open scoped Manifold ContDiff Topology Real RealInnerProductSpace
open Knot Metric Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The square of the norm of a turned vector. -/
theorem norm_turnedVec_sq (u r z w : ℝ) : ‖turnedVec u r z w‖ ^ 2 = r ^ 2 + z ^ 2 + w ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (2 * π * u)

/-- A multiple of a turned vector is turned. -/
theorem smul_turnedVec (d u r z w : ℝ) :
    d • turnedVec u r z w = turnedVec u (d * r) (d * z) (d * w) := by
  ext m
  fin_cases m <;> simp <;> ring

/-- A full turn changes nothing. -/
theorem turnedVec_one (r z w : ℝ) : turnedVec 1 r z w = turnedVec 0 r z w := by
  ext m
  fin_cases m <;> simp

/-- A vector on the axis is not turned. -/
theorem turnedVec_zero_radius (u u' z w : ℝ) : turnedVec u 0 z w = turnedVec u' 0 z w := by
  ext m
  fin_cases m <;> simp

/-- Positive multiples have one direction. -/
theorem inv_norm_smul_smul {d : ℝ} (hd : 0 < d) (v : E₄) :
    ‖d • v‖⁻¹ • d • v = ‖v‖⁻¹ • v := by
  rw [norm_smul, Real.norm_of_nonneg hd.le, smul_smul, mul_inv, mul_comm d⁻¹, mul_assoc,
    inv_mul_cancel₀ hd.ne', mul_one]

variable {n : ℕ} {i : Fin n} {a b : ℝ}

/-- A parameter stands for one in the open arc or for one off it, for all links at once. -/
theorem exists_arc_or_offArc (i : Fin n) (a b : ℝ) (j : Fin n) (t : ℝ) :
    ∃ t', (∀ M : Link (𝓡 3) S₃ n, M j t = M j t') ∧
      (OffArc i a b j t' ∨ j = i ∧ t' ∈ Ioo a b) := by
  refine ⟨toIocMod Real.two_pi_pos a t, fun M => ?_, ?_⟩
  · conv_lhs => rw [← toIocMod_add_toIocDiv_zsmul Real.two_pi_pos a t]
    rw [zsmul_eq_mul]
    exact (M.periodic j).int_mul _ _
  · have hm := toIocMod_mem_Ioc Real.two_pi_pos a t
    rcases em (j = i) with rfl | hj
    · rcases lt_or_ge (toIocMod Real.two_pi_pos a t) b with h | h
      · exact Or.inr ⟨rfl, hm.1, h⟩
      · exact Or.inl (Or.inr ⟨h, hm.2⟩)
    · exact Or.inl (Or.inl hj)

/-- Two links that agree on the arc and off it are one. -/
theorem eq_of_arc {M M' : Link (𝓡 3) S₃ n}
    (hoff : ∀ j t, OffArc i a b j t → M j t = M' j t) (hon : ∀ t ∈ Icc a b, M i t = M' i t) :
    M = M' := Link.ext fun j t => by
  obtain ⟨t', ht, h | ⟨rfl, h⟩⟩ := exists_arc_or_offArc i a b j t
  · rw [ht M, ht M', hoff j t' h]
  · rw [ht M, ht M', hon t' (Ioo_subset_Icc_self h)]

variable {K : Link (𝓡 3) S₃ n} {ξ : ℝ → ℝ} {s : ℝ}

/-- The sign of a planar arc squares to one. -/
theorem IsPlanarArc.sign_sq (h : IsPlanarArc K i a b ξ s) : s * s = 1 := by
  rcases h.sign with h | h <;> rw [h] <;> norm_num

/-- Near the arc but outside the open interval the distance from the axis is zero and the last
coordinate is not positive. -/
theorem IsPlanarArc.outside (h : IsPlanarArc K i a b ξ s) {θ : ℝ} (hθ : θ ∉ Ioo a b)
    (h1 : b - 2 * π ≤ θ) (h2 : θ ≤ a + 2 * π) : ξ θ = 0 ∧ (K i θ : E₄) 3 ≤ 0 := by
  obtain ⟨k, hk⟩ := exists_offArc i hθ h1 h2
  refine ⟨h.zero θ hθ h1 h2, ?_⟩
  rw [← show K i (θ + k * (2 * π)) = K i θ from (K.periodic i).int_mul k θ]
  exact h.rest i _ hk

/-- The coordinates of a point of a planar arc have squares of sum one. -/
theorem IsPlanarArc.sum_sq (h : IsPlanarArc K i a b ξ s) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    ξ θ ^ 2 + (K i θ : E₄) 2 ^ 2 + (K i θ : E₄) 3 ^ 2 = 1 := by
  have e := EuclideanSpace.real_norm_sq_eq (K i θ : E₄)
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, (h.plane θ hθ).1, (h.plane θ hθ).2] at e
  linarith

/-- The angle `γ` falls at a nonzero speed on the closed interval from a right one to the opposite
one and is, outside the open interval, that of the last coordinate and the height of the arc. -/
structure IsFallenAngle (K : Link (𝓡 3) S₃ n) (i : Fin n) (a b : ℝ) (s δ : ℝ) (γ : ℝ → ℝ) :
    Prop where
  pos : 0 < δ
  window : b + δ < a - δ + 2 * π
  smooth : ContDiffOn ℝ ∞ γ (Ioo (a - δ) (b + δ))
  out : ∀ θ ∈ Ioo (a - δ) (b + δ), θ ∉ Ioo a b →
    γ θ = Complex.arg ⟨(K i θ : E₄) 3, s * (K i θ : E₄) 2⟩ ∧ s * (K i θ : E₄) 2 ≠ 0
  start : γ a = π / 2
  finish : γ b = -(π / 2)
  falls : ∀ θ ∈ Icc a b, deriv γ θ < 0

/-- A planar arc has a falling angle. -/
theorem IsPlanarArc.exists_isFallenAngle (h : IsPlanarArc K i a b ξ s) :
    ∃ δ γ, IsFallenAngle K i a b s δ γ := by
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  have hp := contDiff_euclidean.1 hX 3
  have hq : ContDiff ℝ ∞ fun t => s * (K i t : E₄) 2 :=
    contDiff_const.mul (contDiff_euclidean.1 hX 2)
  have hd : ∀ c, HasDerivAt (fun t => (K i t : E₄) 3) (deriv (fun t => (K i t : E₄) 3) c) c :=
    fun c => (hp.differentiable (by simp) c).hasDerivAt
  -- the last coordinate rises at the start and falls at the finish
  have ha : 0 < deriv (fun t => (K i t : E₄) 3) a := by
    refine (h.deriv_end_ne_zero (Or.inl rfl)).lt_or_gt.resolve_left fun hneg => ?_
    have hev : ∀ᶠ t in 𝓝[>] a, (K i t : E₄) 3 < (K i a : E₄) 3 := by
      have hs := ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi a) self_notMem_Ioi).1
        (hd a).hasDerivWithinAt).eventually (Iio_mem_nhds hneg)
      filter_upwards [hs, eventually_mem_nhdsWithin] with t ht (hat : a < t)
      rw [slope_def_field] at ht
      have := (div_neg_iff).1 ht
      rcases this with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsGT h.lt)).exists
    rw [h.start.2] at ht
    exact (h.pos t htI).2.not_gt ht
  have hb : deriv (fun t => (K i t : E₄) 3) b < 0 := by
    refine (h.deriv_end_ne_zero (Or.inr rfl)).lt_or_gt.resolve_right fun hpos => ?_
    have hev : ∀ᶠ t in 𝓝[<] b, (K i t : E₄) 3 < (K i b : E₄) 3 := by
      have hs := ((hasDerivWithinAt_iff_tendsto_slope' (s := Iio b) self_notMem_Iio).1
        (hd b).hasDerivWithinAt).eventually (Ioi_mem_nhds hpos)
      filter_upwards [hs, eventually_mem_nhdsWithin] with t ht (hat : t < b)
      rw [slope_def_field] at ht
      have := (div_pos_iff).1 ht
      rcases this with ⟨-, h2⟩ | ⟨h1, -⟩ <;> linarith
    obtain ⟨t, ht, htI⟩ := (hev.and (Ioo_mem_nhdsLT h.lt)).exists
    rw [h.finish.2] at ht
    exact (h.pos t htI).2.not_gt ht
  obtain ⟨δ, hδ, γ, hγ, hout, ga, gb, hfall⟩ := exists_fallingAngle hp hq h.lt h.start.2 ha
    h.start.1 h.finish.2 hb h.finish.1 fun θ hθ => (h.pos θ hθ).2
  refine ⟨min δ ((a + 2 * π - b) / 3), γ, ⟨lt_min hδ (by linarith [h.lt_period]),
    by linarith [h.lt_period, min_le_right δ ((a + 2 * π - b) / 3)],
    hγ.mono (Ioo_subset_Ioo (by linarith [min_le_left δ ((a + 2 * π - b) / 3)])
      (by linarith [min_le_left δ ((a + 2 * π - b) / 3)])),
    fun θ hθ => hout θ ⟨by linarith [hθ.1, min_le_left δ ((a + 2 * π - b) / 3)],
      by linarith [hθ.2, min_le_left δ ((a + 2 * π - b) / 3)]⟩, ga, gb, hfall⟩⟩

variable {δ : ℝ} {γ : ℝ → ℝ}

/-- Inside the arc the falling angle is not a right one. -/
theorem IsFallenAngle.strictAntiOn (g : IsFallenAngle K i a b s δ γ) :
    StrictAntiOn γ (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b)
    (g.smooth.continuousOn.mono fun θ hθ =>
      ⟨by linarith [hθ.1, g.pos], by linarith [hθ.2, g.pos]⟩)
    fun θ hθ => g.falls θ (interior_subset hθ)

/-- Inside the arc the falling angle lies strictly between the right ones. -/
theorem IsFallenAngle.mem_Ioo (g : IsFallenAngle K i a b s δ γ) {θ : ℝ} (hθ : θ ∈ Ioo a b) :
    γ θ ∈ Ioo (-(π / 2)) (π / 2) := by
  have hab := (hθ.1.trans hθ.2).le
  constructor
  · have := g.strictAntiOn (Ioo_subset_Icc_self hθ) (right_mem_Icc.2 hab) hθ.2
    rwa [g.finish] at this
  · have := g.strictAntiOn (left_mem_Icc.2 hab) (Ioo_subset_Icc_self hθ) hθ.1
    rwa [g.start] at this

/-- Outside the arc the falling angle has the cosine and the sine of the arc, up to the length. -/
theorem IsPlanarArc.out_trig (h : IsPlanarArc K i a b ξ s) (g : IsFallenAngle K i a b s δ γ)
    {θ : ℝ} (hθ : θ ∈ Ioo (a - δ) (b + δ)) (hn : θ ∉ Ioo a b) :
    let μ := ‖(⟨(K i θ : E₄) 3, s * (K i θ : E₄) 2⟩ : ℂ)‖
    μ * Real.cos (γ θ) = (K i θ : E₄) 3 ∧ μ * Real.sin (γ θ) = s * (K i θ : E₄) 2 ∧
      0 < μ ∧ Real.cos (γ θ) ≤ 0 ∧ Real.sin (γ θ) ≠ 0 := by
  intro μ
  obtain ⟨e, hne⟩ := g.out θ hθ hn
  have hc : μ * Real.cos (γ θ) = (K i θ : E₄) 3 := by rw [e]; exact Complex.norm_mul_cos_arg _
  have hs : μ * Real.sin (γ θ) = s * (K i θ : E₄) 2 := by rw [e]; exact Complex.norm_mul_sin_arg _
  have hμ : 0 < μ := norm_pos_iff.2 fun z => hne (congrArg Complex.im z)
  have h3 : (K i θ : E₄) 3 ≤ 0 :=
    (h.outside hn (by linarith [hθ.1, g.window, g.pos]) (by linarith [hθ.2, g.window, g.pos])).2
  refine ⟨hc, hs, hμ, ?_, fun z => hne (by rw [← hs, z, mul_zero])⟩
  nlinarith

/-- **The first stage.**  The turns of the arc are deformed into those of an arc whose last
coordinate and height run along a half circle. -/
theorem IsPlanarArc.exists_firstStage (h : IsPlanarArc K i a b ξ s)
    (g : IsFallenAngle K i a b s δ γ) :
    ∃ U : ℝ × ℝ → Link (𝓡 3) S₃ n, Link.IsLinkFamily U ∧
      (∀ p j θ, OffArc i a b j θ → U p j θ = K j θ) ∧
      (∀ u, ∀ θ ∈ Icc a b,
        (U (0, u) i θ : E₄) = turnedVec u (ξ θ) ((K i θ : E₄) 2) ((K i θ : E₄) 3)) ∧
      (∀ u, ∀ θ ∈ Icc a b, (U (1, u) i θ : E₄) =
        ‖turnedVec u (expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ)) (Real.cos (γ θ))‖⁻¹ •
          turnedVec u (expNegInvGlue (Real.cos (γ θ))) (s * Real.sin (γ θ)) (Real.cos (γ θ))) ∧
      (∀ x, U (x, 1) = U (x, 0)) ∧ ∀ p j t, U p j t ≠ Lasagna.Pole.pole := by
  set W : Set ℝ := Ioo (a - δ) (b + δ)
  have hWo : IsOpen W := isOpen_Ioo
  have hIW : ∀ θ ∈ Icc a b, θ ∈ W := fun θ hθ =>
    ⟨by linarith [hθ.1, g.pos], by linarith [hθ.2, g.pos]⟩
  have hX : ContDiff ℝ ∞ fun t => (K i t : E₄) :=
    ((contMDiff_coe_sphere (n := 3)).comp (K.contMDiff i)).contDiff
  set η : ℝ → ℝ := fun θ => s * (K i θ : E₄) 2
  set k3 : ℝ → ℝ := fun θ => (K i θ : E₄) 3
  have hη : ContDiff ℝ ∞ η := contDiff_const.mul (contDiff_euclidean.1 hX 2)
  have hk3 : ContDiff ℝ ∞ k3 := contDiff_euclidean.1 hX 3
  have hξW : ∀ θ ∈ W, θ ∉ Ioo a b → ξ θ = 0 := fun θ hθ hn =>
    (h.outside hn (by linarith [hθ.1, g.window, g.pos]) (by linarith [hθ.2, g.window, g.pos])).1
  set E : ℝ → ℝ := fun θ => expNegInvGlue (Real.cos (γ θ))
  set S : ℝ → ℝ := fun θ => Real.sin (γ θ)
  set Cγ : ℝ → ℝ := fun θ => Real.cos (γ θ)
  have hS : ContDiffOn ℝ ∞ S W := Real.contDiff_sin.comp_contDiffOn g.smooth
  have hC : ContDiffOn ℝ ∞ Cγ W := Real.contDiff_cos.comp_contDiffOn g.smooth
  have hE : ContDiffOn ℝ ∞ E W := expNegInvGlue.contDiff.comp_contDiffOn hC
  have hCpos : ∀ θ ∈ Ioo a b, 0 < Cγ θ := fun θ hθ =>
    Real.cos_pos_of_mem_Ioo (g.mem_Ioo hθ)
  have hin : ∀ θ ∈ W, 0 < ξ θ ∨ η θ ≠ 0 := fun θ hθ => by
    by_cases hi : θ ∈ Ioo a b
    exacts [Or.inl (h.pos θ hi).1, Or.inr (g.out θ hθ hi).2]
  have hin1 : ∀ θ ∈ W, 0 < E θ ∨ S θ ≠ 0 := fun θ hθ => by
    by_cases hi : θ ∈ Ioo a b
    exacts [Or.inl (expNegInvGlue.pos_of_pos (hCpos θ hi)),
      Or.inr (h.out_trig g hθ hi).2.2.2.2]
  set β0 : ℝ → ℝ := fun θ => Complex.arg ⟨ξ θ, η θ⟩
  set β1 : ℝ → ℝ := fun θ => Complex.arg ⟨E θ, S θ⟩
  set μ : ℝ → ℝ := fun θ => ‖(⟨ξ θ, η θ⟩ : ℂ)‖
  set q0 : ℝ → ℝ := fun θ => k3 θ / μ θ
  set q1 : ℝ → ℝ := fun θ => Cγ θ / ‖(⟨E θ, S θ⟩ : ℂ)‖
  have hne : ∀ {u v : ℝ}, 0 < u ∨ v ≠ 0 → (⟨u, v⟩ : ℂ) ≠ 0 := fun {u v} huv z => by
    have hu := congrArg Complex.re z
    have hv := congrArg Complex.im z
    rcases huv with h' | h'
    exacts [h'.ne' hu, h' hv]
  have hμ : ∀ θ ∈ W, 0 < μ θ := fun θ hθ => norm_pos_iff.2 (hne (hin θ hθ))
  have hν : ∀ θ ∈ W, 0 < ‖(⟨E θ, S θ⟩ : ℂ)‖ := fun θ hθ => norm_pos_iff.2 (hne (hin1 θ hθ))
  have hnorm : ∀ {u v : ℝ → ℝ}, ContDiffOn ℝ ∞ u W → ContDiffOn ℝ ∞ v W →
      (∀ θ ∈ W, 0 < u θ ∨ v θ ≠ 0) → ContDiffOn ℝ ∞ (fun θ => ‖(⟨u θ, v θ⟩ : ℂ)‖) W :=
    fun hu hv huv => ((Complex.equivRealProdCLM.symm.contDiff).comp_contDiffOn
      (hu.prodMk hv)).norm ℝ fun θ hθ => hne (huv θ hθ)
  have hβ0 : ContDiffOn ℝ ∞ β0 W := contDiffOn_angle h.smooth.contDiffOn hη.contDiffOn hin
  have hβ1 : ContDiffOn ℝ ∞ β1 W := contDiffOn_angle hE hS hin1
  have hμs : ContDiffOn ℝ ∞ μ W := hnorm h.smooth.contDiffOn hη.contDiffOn hin
  have hq0 : ContDiffOn ℝ ∞ q0 W := hk3.contDiffOn.div hμs fun θ hθ => (hμ θ hθ).ne'
  have hq1 : ContDiffOn ℝ ∞ q1 W := hC.div (hnorm hE hS hin1) fun θ hθ => (hν θ hθ).ne'
  -- outside the arc both sets of functions agree
  have hout : ∀ θ ∈ W, θ ∉ Ioo a b →
      β1 θ = β0 θ ∧ q1 θ = q0 θ ∧ Real.cos (β0 θ) = 0 ∧ μ θ * Real.sin (β0 θ) = η θ ∧
        μ θ * q0 θ = k3 θ := by
    intro θ hθ hn
    obtain ⟨hc, hs, hpos, hcn, hsn⟩ := h.out_trig g hθ hn
    have hξ0 := hξW θ hθ hn
    have hE0 : E θ = 0 := expNegInvGlue.zero_of_nonpos hcn
    have hη0 : η θ ≠ 0 := (g.out θ hθ hn).2
    refine ⟨?_, ?_, ?_, Complex.norm_mul_sin_arg _, ?_⟩
    · simp only [β1, β0, hE0, hξ0]
      rw [angle_of_axis hsn, angle_of_axis hη0]
      have e : 0 < η θ ↔ 0 < S θ := by
        rw [show η θ = _ from hs.symm]
        exact mul_pos_iff_of_pos_left hpos
      simp only [e, S]
    · have e1 : ‖(⟨E θ, S θ⟩ : ℂ)‖ = |S θ| := by
        rw [hE0, Complex.norm_def, Complex.normSq_mk, mul_zero, zero_add, Real.sqrt_mul_self_eq_abs]
      have e0 : μ θ = |η θ| := by
        simp only [μ, hξ0]
        rw [Complex.norm_def, Complex.normSq_mk, mul_zero, zero_add, Real.sqrt_mul_self_eq_abs]
      simp only [q1, q0, e0, e1]
      rw [show η θ = _ from hs.symm, show k3 θ = _ from hc.symm, abs_mul, abs_of_pos hpos,
        mul_div_mul_left _ _ hpos.ne']
    · simp only [β0, hξ0]
      rw [angle_of_axis hη0]
      split_ifs <;> simp
    · simp only [q0]
      rw [mul_div_cancel₀ _ (hμ θ hθ).ne']
  -- the angles fall
  have hcont : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f W → ContinuousOn f (Icc a b) := fun hf =>
    hf.continuousOn.mono hIW
  have haβ : β0 b ≤ β0 a := by
    have e : ∀ c ∈ Icc a b, c ∉ Ioo a b → β0 c = if 0 < η c then π / 2 else -(π / 2) :=
      fun c hc hn => by
        simp only [β0, hξW c (hIW c hc) hn]
        exact angle_of_axis (g.out c (hIW c hc) hn).2
    rw [e a (left_mem_Icc.2 h.lt.le) (fun z => lt_irrefl _ z.1),
      e b (right_mem_Icc.2 h.lt.le) (fun z => lt_irrefl _ z.2)]
    simp only [η, h.start.1, h.finish.1]
    norm_num
    linarith [Real.pi_pos]
  have hA0 : StrictAntiOn β0 (Icc a b) :=
    ContinuousOn.strictAntiOn_of_injOn_Icc h.lt.le haβ (hcont hβ0) h.injOn
  have hd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f W → ∀ θ ∈ W, HasDerivAt f (deriv f θ) θ :=
    fun hf θ hθ => ((hf.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hθ)).hasDerivAt
  have hd1 : ∀ θ ∈ Ioo a b, deriv β1 θ < 0 := fun θ hθ => by
    have hW' := hIW θ (Ioo_subset_Icc_self hθ)
    have dγ := hd g.smooth θ hW'
    have dC : HasDerivAt Cγ (-Real.sin (γ θ) * deriv γ θ) θ :=
      (Real.hasDerivAt_cos _).comp θ dγ
    have dG := (expNegInvGlue.contDiff (n := 1)).differentiable (by simp) (Cγ θ)
    have dE : HasDerivAt E (deriv expNegInvGlue (Cγ θ) * (-Real.sin (γ θ) * deriv γ θ)) θ :=
      dG.hasDerivAt.comp θ dC
    have dS : HasDerivAt S (Real.cos (γ θ) * deriv γ θ) θ := (Real.hasDerivAt_sin _).comp θ dγ
    rw [(hasDerivAt_angle dE dS (hin1 θ hW')).deriv]
    have hEp := expNegInvGlue.pos_of_pos (hCpos θ hθ)
    have hG : 0 ≤ deriv expNegInvGlue (Cγ θ) := expNegInvGlue.monotone.deriv_nonneg
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hγ' := g.falls θ (Ioo_subset_Icc_self hθ)
    have hk : 0 < E θ * Cγ θ + S θ ^ 2 * deriv expNegInvGlue (Cγ θ) :=
      add_pos_of_pos_of_nonneg (mul_pos hEp (hCpos θ hθ)) (mul_nonneg (sq_nonneg _) hG)
    calc E θ * (Real.cos (γ θ) * deriv γ θ) -
          S θ * (deriv expNegInvGlue (Cγ θ) * (-Real.sin (γ θ) * deriv γ θ))
        = deriv γ θ * (E θ * Cγ θ + S θ ^ 2 * deriv expNegInvGlue (Cγ θ)) := by
          simp only [S, Cγ]; ring
      _ < 0 := mul_neg_of_neg_of_pos hγ' hk
  have hA1 : StrictAntiOn β1 (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) (hcont hβ1)
    fun θ hθ => hd1 θ (by rwa [interior_Icc] at hθ)
  have hd0 : ∀ θ ∈ Ioo a b, deriv β0 θ ≤ 0 := fun θ hθ => by
    rw [← derivWithin_of_isOpen isOpen_Ioo hθ]
    exact (hA0.antitoneOn.mono Ioo_subset_Icc_self).derivWithin_nonpos
  -- the motion
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ0 : ∀ x, 0 ≤ σ x := Real.smoothTransition.nonneg
  have hσ1 : ∀ x, σ x ≤ 1 := Real.smoothTransition.le_one
  set β : ℝ → ℝ → ℝ := fun x θ => (1 - σ x) * β0 θ + σ x * β1 θ
  set q : ℝ → ℝ → ℝ := fun x θ => (1 - σ x) * q0 θ + σ x * q1 θ
  have hanti : ∀ x, StrictAntiOn (β x) (Icc a b) := fun x θ hθ φ hφ hlt => by
    have e0 := hA0 hθ hφ hlt
    have e1 := hA1 hθ hφ hlt
    simp only [β]
    rcases (hσ0 x).eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [hσ1 x, mul_lt_mul_of_pos_left e1 e]
  have hβI : ∀ x, ∀ θ ∈ Ioo a b, β x θ ∈ Ioo (-(π / 2)) (π / 2) := fun x θ hθ => by
    have e0 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (h.pos θ hθ).1) : |β0 θ| < π / 2)
    have e1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
      (Or.inl (expNegInvGlue.pos_of_pos (hCpos θ hθ))) : |β1 θ| < π / 2)
    rcases (hσ0 x).eq_or_lt with e | e
    · simp only [β, ← e]; constructor <;> linarith
    · constructor <;> simp only [β] <;> nlinarith [hσ1 x]
  have hqpos : ∀ x, ∀ θ ∈ Ioo a b, 0 < q x θ := fun x θ hθ => by
    have hW' := hIW θ (Ioo_subset_Icc_self hθ)
    have e0 : 0 < q0 θ := div_pos (h.pos θ hθ).2 (hμ θ hW')
    have e1 : 0 < q1 θ := div_pos (hCpos θ hθ) (hν θ hW')
    simp only [q]
    rcases (hσ0 x).eq_or_lt with e | e
    · rw [← e]; linarith
    · nlinarith [hσ1 x, mul_pos e e1]
  have h2 : ∀ {f f' : ℝ → ℝ}, ContDiffOn ℝ ∞ f W → ContDiffOn ℝ ∞ f' W →
      ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => (1 - σ z.1) * f z.2 + σ z.1 * f' z.2) (univ ×ˢ W) :=
    fun {f f'} hf hf' => by
      have hσs : ContDiff ℝ ∞ fun z : ℝ × ℝ => σ z.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hsnd : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (univ ×ˢ W) W := fun z hz => hz.2
      exact ((contDiff_const.sub hσs).contDiffOn.mul
        (hf.comp contDiff_snd.contDiffOn hsnd)).add
          (hσs.contDiffOn.mul (hf'.comp contDiff_snd.contDiffOn hsnd))
  have hμ2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => μ z.2) (univ ×ˢ W) :=
    hμs.comp contDiff_snd.contDiffOn fun z hz => hz.2
  obtain ⟨U, hU, hUoff, hUarc⟩ := h.exists_motion g.pos g.window
    (R := fun x θ => μ θ * Real.cos (β x θ)) (Z := fun x θ => s * (μ θ * Real.sin (β x θ)))
    (W := fun x θ => μ θ * q x θ)
    (hμ2.mul (Real.contDiff_cos.comp_contDiffOn (h2 hβ0 hβ1)))
    (contDiffOn_const.mul (hμ2.mul (Real.contDiff_sin.comp_contDiffOn (h2 hβ0 hβ1))))
    (hμ2.mul (h2 hq0 hq1))
    (fun x θ hθ hn => by
      obtain ⟨e1, e2, e3, e4, e5⟩ := hout θ hθ hn
      have eb : β x θ = β0 θ := by simp only [β, e1]; ring
      have eq : q x θ = q0 θ := by simp only [q, e2]; ring
      rw [eb, eq, e3, e4, e5, mul_zero]
      refine ⟨rfl, ?_, rfl⟩
      simp only [η, ← mul_assoc, h.sign_sq, one_mul])
    (fun x θ hθ => mul_pos (hμ θ (hIW θ (Ioo_subset_Icc_self hθ))) (hqpos x θ hθ))
    (fun x θ hθ φ hφ d hd' eR eZ _ => by
      have hW' := hIW θ (Ioo_subset_Icc_self hθ)
      have hW'' := hIW φ (Ioo_subset_Icc_self hφ)
      have eS : μ θ * Real.sin (β x θ) = d * μ φ * Real.sin (β x φ) := by
        linear_combination s * eZ - (μ θ * Real.sin (β x θ) - d * μ φ * Real.sin (β x φ)) * h.sign_sq
      have em : μ θ = d * μ φ := by
        refine (pow_left_inj₀ (hμ θ hW').le (by positivity) two_ne_zero).1 ?_
        linear_combination (μ θ * Real.cos (β x θ) + d * μ φ * Real.cos (β x φ)) * eR +
          (μ θ * Real.sin (β x θ) + d * μ φ * Real.sin (β x φ)) * eS -
          μ θ ^ 2 * Real.sin_sq_add_cos_sq (β x θ) +
          (d * μ φ) ^ 2 * Real.sin_sq_add_cos_sq (β x φ)
      rw [← em] at eS
      have hb := Real.injOn_sin (Ioo_subset_Icc_self (hβI x θ hθ))
        (Ioo_subset_Icc_self (hβI x φ hφ)) (mul_left_cancel₀ (hμ θ hW').ne' eS)
      exact (hanti x).injOn (Ioo_subset_Icc_self hθ) (Ioo_subset_Icc_self hφ) hb)
    (fun x θ hθ A B eR eZ eW => by
      have hW' := hIW θ (Ioo_subset_Icc_self hθ)
      rcases (hσ0 x).eq_or_lt with e | e
      · -- no motion yet
        have hk : ∀ m, DifferentiableAt ℝ (fun t => (K i t : E₄) m) θ := fun m =>
          (contDiff_euclidean.1 hX m).differentiable (by simp) θ
        have hIc : Ioo a b ∈ 𝓝 θ := isOpen_Ioo.mem_nhds hθ
        have c0 : (fun t => μ t * Real.cos (β x t)) =ᶠ[𝓝 θ] fun t => (K i t : E₄) 0 := by
          filter_upwards [hIc] with t ht
          simp only [β, ← e, sub_zero, one_mul, zero_mul, add_zero]
          rw [(h.plane t (Ioo_subset_Icc_self ht)).1]
          exact Complex.norm_mul_cos_arg _
        have c2 : (fun t => s * (μ t * Real.sin (β x t))) =ᶠ[𝓝 θ] fun t => (K i t : E₄) 2 := by
          filter_upwards [hIc] with t _
          simp only [β, ← e, sub_zero, one_mul, zero_mul, add_zero]
          rw [show μ t * Real.sin (β0 t) = η t from Complex.norm_mul_sin_arg _]
          simp only [η, ← mul_assoc, h.sign_sq, one_mul]
        have c3 : (fun t => μ t * q x t) =ᶠ[𝓝 θ] fun t => (K i t : E₄) 3 := by
          filter_upwards [hIc] with t ht
          simp only [q, ← e, sub_zero, one_mul, zero_mul, add_zero, q0]
          exact mul_div_cancel₀ _ (hμ t (hIW t (Ioo_subset_Icc_self ht))).ne'
        have c1 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 θ] fun t => (K i t : E₄) 1 := by
          filter_upwards [hIc] with t ht using (h.plane t (Ioo_subset_Icc_self ht)).2.symm
        rw [c0.deriv_eq, c0.eq_of_nhds] at eR
        rw [c2.deriv_eq, c2.eq_of_nhds] at eZ
        rw [c3.deriv_eq, c3.eq_of_nhds] at eW
        have e1 : A * (K i θ : E₄) 1 + B * deriv (fun t => (K i t : E₄) 1) θ = 0 := by
          rw [← c1.deriv_eq, ← c1.eq_of_nhds]; simp
        set v := deriv (fun t => (K i t : E₄)) θ with hv
        have hvd : HasDerivAt (fun t => (K i t : E₄)) v θ :=
          (hX.differentiable (by simp) θ).hasDerivAt
        have hm : ∀ m, deriv (fun t => (K i t : E₄) m) θ = v m := fun m =>
          ((EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.comp_hasDerivAt θ hvd).deriv
        have hcomb : A • (K i θ : E₄) + B • v = 0 := by
          ext m
          fin_cases m <;> simp [← hm] <;> assumption
        have horth : ⟪(K i θ : E₄), v⟫ = 0 := by
          have h1 := hvd.norm_sq
          have h2 : HasDerivAt (fun t => ‖(K i t : E₄)‖ ^ 2) 0 θ := by
            simp only [norm_eq_of_mem_sphere]
            exact hasDerivAt_const _ _
          linarith [h1.unique h2]
        have hA : A = 0 := by
          have := congrArg (fun z => ⟪(K i θ : E₄), z⟫) hcomb
          simpa [inner_add_right, inner_smul_right, horth, norm_eq_of_mem_sphere,
            real_inner_self_eq_norm_sq] using this
        rw [hA, zero_smul, zero_add, smul_eq_zero] at hcomb
        exact hcomb.resolve_right (Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
          ((K.contMDiff i).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero i θ))
      · have db : HasDerivAt (β x) ((1 - σ x) * deriv β0 θ + σ x * deriv β1 θ) θ :=
          ((hd hβ0 θ hW').const_mul _).add ((hd hβ1 θ hW').const_mul _)
        have dq : HasDerivAt (q x) _ θ :=
          ((hd hq0 θ hW').const_mul _).add ((hd hq1 θ hW').const_mul _)
        have dm := hd hμs θ hW'
        rw [(dm.fun_mul db.cos).deriv] at eR
        rw [((dm.fun_mul db.sin).const_mul s).deriv] at eZ
        have hb' : (1 - σ x) * deriv β0 θ + σ x * deriv β1 θ < 0 := by
          nlinarith [hd0 θ hθ, mul_neg_of_pos_of_neg e (hd1 θ hθ), hσ1 x]
        have eB : B * μ θ * ((1 - σ x) * deriv β0 θ + σ x * deriv β1 θ) = 0 := by
          linear_combination Real.cos (β x θ) * s * eZ - Real.sin (β x θ) * eR -
            Real.cos (β x θ) * (A * (μ θ * Real.sin (β x θ)) +
              B * (deriv μ θ * Real.sin (β x θ) +
                μ θ * (Real.cos (β x θ) * ((1 - σ x) * deriv β0 θ + σ x * deriv β1 θ)))) *
              h.sign_sq -
            B * μ θ * ((1 - σ x) * deriv β0 θ + σ x * deriv β1 θ) *
              Real.sin_sq_add_cos_sq (β x θ)
        rcases mul_eq_zero.1 eB with e' | e'
        · exact (mul_eq_zero.1 e').resolve_right (hμ θ hW').ne'
        · exact absurd e' hb'.ne)
  have hT : ∀ x u, ∀ θ ∈ Icc a b, (U (x, u) i θ : E₄) =
      ‖turnedVec u (μ θ * Real.cos (β x θ)) (s * (μ θ * Real.sin (β x θ))) (μ θ * q x θ)‖⁻¹ •
        turnedVec u (μ θ * Real.cos (β x θ)) (s * (μ θ * Real.sin (β x θ))) (μ θ * q x θ) :=
    fun x u θ hθ => hUarc (x, u) θ hθ
  refine ⟨U, hU, hUoff, fun u θ hθ => ?_, fun u θ hθ => ?_, fun x => ?_, fun p j t e => ?_⟩
  · rw [hT 0 u θ hθ]
    simp only [β, q, σ, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul, add_zero]
    rw [show μ θ * Real.cos (β0 θ) = ξ θ from Complex.norm_mul_cos_arg _,
      show μ θ * Real.sin (β0 θ) = η θ from Complex.norm_mul_sin_arg _,
      show μ θ * q0 θ = k3 θ from mul_div_cancel₀ _ (hμ θ (hIW θ hθ)).ne']
    simp only [η, k3, ← mul_assoc, h.sign_sq, one_mul]
    have e1 : ‖turnedVec u (ξ θ) ((K i θ : E₄) 2) ((K i θ : E₄) 3)‖ = 1 := by
      rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, norm_turnedVec_sq, one_pow,
        h.sum_sq hθ]
    rw [e1, inv_one, one_smul]
  · rw [hT 1 u θ hθ]
    simp only [β, q, σ, Real.smoothTransition.one, sub_self, zero_mul, zero_add, one_mul]
    set ν := ‖(⟨E θ, S θ⟩ : ℂ)‖
    have hν' : 0 < ν := hν θ (hIW θ hθ)
    have e1 : μ θ * Real.cos (β1 θ) = μ θ / ν * E θ := by
      rw [div_mul_eq_mul_div, eq_div_iff hν'.ne', mul_assoc, mul_comm (Real.cos _) ν]
      exact congrArg (μ θ * ·) (Complex.norm_mul_cos_arg _)
    have e2 : s * (μ θ * Real.sin (β1 θ)) = μ θ / ν * (s * S θ) := by
      rw [← show ν * Real.sin (β1 θ) = S θ from Complex.norm_mul_sin_arg _]
      field_simp
    have e3 : μ θ * q1 θ = μ θ / ν * Cγ θ := by simp only [q1, ν]; ring
    rw [e1, e2, e3, ← smul_turnedVec, inv_norm_smul_smul (div_pos (hμ θ (hIW θ hθ)) hν')]
  · refine eq_of_arc (i := i) (a := a) (b := b) (fun j t ht => by rw [hUoff _ j t ht, hUoff _ j t ht])
      fun t ht => Subtype.ext ?_
    rw [hT x 1 t ht, hT x 0 t ht, turnedVec_one]
  · obtain ⟨t', ht, ho | ⟨rfl, hI⟩⟩ := exists_arc_or_offArc i a b j t
    · rw [ht, hUoff p j t' ho] at e
      have := h.rest j t' ho
      rw [e] at this
      simp [Lasagna.Pole.pole] at this
      linarith
    · rw [ht] at e
      have e0 := congrArg (fun v : S₃ => (v : E₄) 0) e
      have e1 := congrArg (fun v : S₃ => (v : E₄) 1) e
      simp only [hUarc p t' (Ioo_subset_Icc_self hI)] at e0 e1
      have hW' := hIW t' (Ioo_subset_Icc_self hI)
      have hR : 0 < μ t' * Real.cos (β p.1 t') :=
        mul_pos (hμ t' hW') (Real.cos_pos_of_mem_Ioo (hβI p.1 t' hI))
      have hN : ‖turnedVec p.2 (μ t' * Real.cos (β p.1 t')) (s * (μ t' * Real.sin (β p.1 t')))
          (μ t' * q p.1 t')‖⁻¹ ≠ 0 := inv_ne_zero fun z => by
        have := norm_turnedVec_sq p.2 (μ t' * Real.cos (β p.1 t'))
          (s * (μ t' * Real.sin (β p.1 t'))) (μ t' * q p.1 t')
        rw [z] at this
        nlinarith [sq_pos_of_pos hR, sq_nonneg (s * (μ t' * Real.sin (β p.1 t'))),
          sq_nonneg (μ t' * q p.1 t')]
      simp [Lasagna.Pole.pole, hN, hR.ne'] at e0 e1
      have hcs := Real.sin_sq_add_cos_sq (2 * π * p.2)
      rcases mul_eq_zero.1 (show (μ t' * Real.cos (β p.1 t')) * 1 = 0 by
        rw [← hcs]; simp [e0, e1]) with z | z
      exacts [hR.ne' z, one_ne_zero z]

end FloerLinks.SphereLoops

end

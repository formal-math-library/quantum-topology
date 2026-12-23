/-
Quaternion frames over three-space and over the conormal torus of a knot.
-/
import Canon.Lemmas.KnotContact.DualField.Framing
import Canon.Lemmas.KnotContact.DualField.PeriodicLogarithm
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CappingPaths

/-!
# Frames of a dual field

A nowhere vanishing field `w` on three-space and a field normal to it give quaternion frames over
three-space.  The complex part of a unit quaternion over a covector, relative to the frame, vanishes
where the covector is a positive multiple of `w`.

## Main definitions

* `KnotContact.complexPart`, `KnotContact.crossPart`: the complex numbers `a`, `b` of `a + b j`.

-/

open Complex ComplexConjugate Metric Quaternion Set
open Manifold.ClosedBall.PositiveFrames (imVector)
open scoped ContDiff Quaternion Real RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- The complex number `a` of the quaternion `a + b j`. -/
def complexPart (q : ℍ[ℝ]) : ℂ := ⟨q.re, q.imI⟩

/-- The complex number `b` of the quaternion `a + b j`. -/
def crossPart (q : ℍ[ℝ]) : ℂ := ⟨q.imJ, q.imK⟩

/-- The inner product of two vectors through their quaternions. -/
theorem inner_imVector {x y : ℍ[ℝ]} (hx : x.re = 0) :
    ⟪imVector x, imVector y⟫ = (x * star y).re := by
  simp [imVector, PiLp.inner_apply, Fin.sum_univ_three, hx]
  ring

theorem re_conj_mul_star_conj (p r x y : ℍ[ℝ]) : (p * x * star p * star (r * y * star r)).re =
    (x * star (star p * r * y * star (star p * r))).re := by
  have h : ∀ a b : ℍ[ℝ], (a * b).re = (b * a).re := fun a b => by
    simp
    ring
  rw [mul_assoc p, mul_assoc p, h]
  simp only [star_mul, star_star, mul_assoc]

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  calc _ = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = _ := by
        rw [h, mul_one]
        simp only [mul_assoc]

variable {R F : sphere (0 : ℍ[ℝ]) 1}

/-- How a quaternion turns the unit vectors, in terms of its two complex parts. -/
theorem re_mul_star_conj (q : ℍ[ℝ]) {i j k : ℍ[ℝ]} (i₀ : i.re = 0) (i₁ : i.imI = 1)
    (i₂ : i.imJ = 0) (i₃ : i.imK = 0) (j₀ : j.re = 0) (j₁ : j.imI = 0) (j₂ : j.imJ = 1)
    (j₃ : j.imK = 0) (k₀ : k.re = 0) (k₁ : k.imI = 0) (k₂ : k.imJ = 0) (k₃ : k.imK = 1) :
    (j * star (q * i * star q)).re = 2 * (complexPart q * crossPart q).im ∧
      (i * star (q * j * star q)).re = 2 * (complexPart q * conj (crossPart q)).im ∧
      (k * star (q * j * star q)).re = (complexPart q ^ 2 + crossPart q ^ 2).im := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [complexPart, crossPart, sq, i₀, i₁, i₂, i₃, j₀, j₁, j₂, j₃, k₀, k₁, k₂, k₃] <;> ring

/-- The angle between the second vector of one frame and the first vector of another one. -/
theorem inner_adPair {T U : Space} (hR : (adPair R).2 = imQuat T) (hF : (adPair F).1 = imQuat U) :
    ⟪T, U⟫ = 2 * (complexPart (star (R : ℍ[ℝ]) * F) * crossPart (star (R : ℍ[ℝ]) * F)).im := by
  rw [← imVector_imQuat T, ← imVector_imQuat U, inner_imVector rfl, ← hR, ← hF]
  exact (re_conj_mul_star_conj _ _ _ _).trans (re_mul_star_conj _ (k := ⟨0, 0, 0, 1⟩)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1

/-- The position of the second vector of one frame in another frame. -/
theorem frameOffset_adPair {P T V : Space} (hR : adPair R = (imQuat P, imQuat T)) (h : ⟪P, T⟫ = 0)
    (hF : (adPair F).2 = imQuat V) :
    frameOffset (complexPart (star (R : ℍ[ℝ]) * F)) (crossPart (star (R : ℍ[ℝ]) * F)) =
      ⟨⟪P, V⟫, ⟪cross P T, V⟫⟩ := by
  have key : ∀ i j : ℍ[ℝ], i.re = 0 → i.imI = 1 → i.imJ = 0 → i.imK = 0 → j.re = 0 → j.imI = 0 →
      j.imJ = 1 → j.imK = 0 → (R : ℍ[ℝ]) * i * star (R : ℍ[ℝ]) = imQuat P →
      (R : ℍ[ℝ]) * j * star (R : ℍ[ℝ]) = imQuat T → (F : ℍ[ℝ]) * j * star (F : ℍ[ℝ]) = imQuat V →
      frameOffset (complexPart (star (R : ℍ[ℝ]) * F)) (crossPart (star (R : ℍ[ℝ]) * F)) =
        ⟨⟪P, V⟫, ⟪cross P T, V⟫⟩ := by
    intro i j i₀ i₁ i₂ i₃ j₀ j₁ j₂ j₃ hi hj hV
    have h1 : imQuat (cross P T) = (R : ℍ[ℝ]) * (i * j) * star (R : ℍ[ℝ]) := by
      have := imQuat_turn h 0 1
      rw [zero_smul, zero_add, one_smul, zero_smul, zero_add, one_smul] at this
      rw [this, ← hi, ← hj, conj_mul_conj]
    obtain ⟨-, h2, h3⟩ := re_mul_star_conj (star (R : ℍ[ℝ]) * F) (k := i * j) i₀ i₁ i₂ i₃
      j₀ j₁ j₂ j₃ (by simp [*]) (by simp [*]) (by simp [*]) (by simp [*])
    rw [← re_conj_mul_star_conj, hi, hV] at h2
    rw [← re_conj_mul_star_conj, ← h1, hV] at h3
    rw [frameOffset, ← h2, ← h3, ← inner_imVector rfl, ← inner_imVector rfl]
    simp only [imVector_imQuat]
  exact key _ _ rfl rfl rfl rfl rfl rfl rfl rfl (congrArg Prod.fst hR) (congrArg Prod.snd hR) hF

theorem continuous_complexPart : Continuous complexPart := by
  have e : complexPart = fun q => (q.re : ℂ) + q.imI * I := funext fun q => by
    apply Complex.ext <;> simp [complexPart]
  rw [e]
  have := Quaternion.continuous_re
  have := Quaternion.continuous_imI
  fun_prop

theorem continuous_crossPart : Continuous crossPart := by
  have e : crossPart = fun q => (q.imJ : ℂ) + q.imK * I := funext fun q => by
    apply Complex.ext <;> simp [crossPart]
  rw [e]
  have := Quaternion.continuous_imJ
  have := Quaternion.continuous_imK
  fun_prop

/-- **Frames of a field on space.**  A nowhere vanishing field and a field normal to it are the
vectors of quaternion frames. -/
theorem exists_spaceFrame {w v : Space → Space} (hw : Continuous w) (hv : Continuous v)
    (h : ∀ q, w q ≠ 0 ∧ v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) :
    ∃ Q : Space → sphere (0 : ℍ[ℝ]) 1, Continuous Q ∧
      ∀ q, adPair (Q q) = (imQuat (-(‖w q‖⁻¹ • w q)), imQuat (‖v q‖⁻¹ • v q)) := by
  have hn : ∀ x : Space, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have hmem : ∀ q, (imQuat (-(‖w q‖⁻¹ • w q)), imQuat (‖v q‖⁻¹ • v q)) ∈ ImPairs := fun q =>
    imQuat_pair_mem (by rw [norm_neg, hn _ (h q).1]) (hn _ (h q).2.1) (by
      rw [inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_comm, (h q).2.2]
      simp)
  have hw' := (hw.norm.inv₀ fun q => norm_ne_zero_iff.2 (h q).1).smul hw
  have hv' := (hv.norm.inv₀ fun q => norm_ne_zero_iff.2 (h q).2.1).smul hv
  let G : C(Space, ImPairs) := ⟨fun q => ⟨_, hmem q⟩, Continuous.subtype_mk
    ((continuous_imQuat.comp hw'.neg).prodMk (continuous_imQuat.comp hv')) _⟩
  obtain ⟨p₀, hp₀⟩ := exists_adPair_eq (hmem 0)
  obtain ⟨Q, ⟨-, hQ⟩, -⟩ := isCoveringMap_adPairCover.existsUnique_continuousMap_lifts G 0 p₀
    (Subtype.ext hp₀)
  exact ⟨Q, Q.continuous, fun q => congrArg Subtype.val (congrFun hQ q)⟩

variable {K : SpaceKnot} {N : ℝ → Space} {R : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1}

/-- **The frames of a dual field over the torus.**  Relative to these frames the frames of the torus
have a doubly periodic logarithm.  The field points against the knot. -/
theorem IsTorusFrame.exists_log (hN : IsSeifertNormal K N) (hR : IsTorusFrame K N R)
    {w v : Space → Space} (hv : ContDiff ℝ ∞ v) (h : ∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0)
    (hneg : ∀ s, ⟪w (K 0 s), deriv (K 0) s⟫ < 0) (hlk : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1)
    {Q : Space → sphere (0 : ℍ[ℝ]) 1} (hQ : Continuous Q)
    (hQw : ∀ q, adPair (Q q) = (imQuat (-(‖w q‖⁻¹ • w q)), imQuat (‖v q‖⁻¹ • v q))) :
    ∃ L : ℝ × ℝ → ℂ, Continuous L ∧ (∀ t : ℝ × ℝ, L (t.1 + 2 * π, t.2) = L t) ∧
      (∀ t : ℝ × ℝ, L (t.1, t.2 + 2 * π) = L t) ∧ ∀ t, exp (L t) =
        exp ((t.1 + t.2 : ℝ) / 2 * I) * complexPart (star (R t : ℍ[ℝ]) * Q (K 0 t.1)) := by
  have hT : ∀ s, ⟪unitTangent K s, w (K 0 s)⟫ < 0 := fun s => by
    rw [unitTangent, real_inner_smul_left, real_inner_comm]
    exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 (K.deriv_ne_zero 0 s))) (hneg s)
  have htan : ∀ s, ∀ c : ℝ, v (K 0 s) ≠ c • deriv (K 0) s := fun s c hc => by
    have h1 := (h (K 0 s)).2
    rw [hc, real_inner_smul_left, real_inner_comm] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_right (hneg s).ne
    exact (h (K 0 s)).1 (by rw [hc, h2, zero_smul])
  obtain ⟨Θ, hΘ, hΘp, hΘv⟩ := hN.exists_angle_of_lk (V := fun s => v (K 0 s)) (k := -1)
    (hv.comp (K.contDiff 0)) (fun s => congrArg v (K.periodic 0 s)) htan hlk
  have hc : Continuous fun t : ℝ × ℝ => star (R t : ℍ[ℝ]) * Q (K 0 t.1) := by
    have := hR.continuous
    have := (K.contDiff 0).continuous
    fun_prop
  have hsign : ∀ q : ℍ[ℝ], complexPart (-q) = -complexPart q ∧ crossPart (-q) = -crossPart q :=
    fun q => ⟨by apply Complex.ext <;> simp [complexPart],
      by apply Complex.ext <;> simp [crossPart]⟩
  refine exists_periodic_log (continuous_complexPart.comp hc) (continuous_crossPart.comp hc)
    (fun t => ?_) hΘ.continuous (fun s => ?_) (fun t => ?_) (fun t => ?_) fun t => ?_
  · have h1 := inner_adPair (congrArg Prod.snd (hR.adPair_eq t)) (congrArg Prod.fst (hQw (K 0 t.1)))
    rw [inner_neg_right, real_inner_smul_right] at h1
    have h2 : ‖w (K 0 t.1)‖⁻¹ * ⟪unitTangent K t.1, w (K 0 t.1)⟫ < 0 := mul_neg_of_pos_of_neg
      (inv_pos.2 (norm_pos_iff.2 fun h0 => by simpa [h0] using hneg t.1)) (hT t.1)
    simp only [Function.comp_apply]
    linarith
  · rw [hΘp]
    push_cast
    ring
  · obtain ⟨r, hr, h1, h2⟩ := hΘv t.1
    have hu := isUnitPair_unitTangent hN t.1
    obtain ⟨pp, ee, pe⟩ := hu.inner_self
    have hP : ⟪(torusPoint K N t.1 t.2).2, unitTangent K t.1⟫ = 0 := by
      rw [torusPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu.2.2,
        real_inner_comm, (inner_self_cross _ _).1]
      ring
    have h3 := frameOffset_adPair (hR.adPair_eq t) hP (congrArg Prod.snd (hQw (K 0 t.1)))
    have h4 : ⟪(torusPoint K N t.1 t.2).2, v (K 0 t.1)⟫ = r * Real.cos (t.2 - Θ t.1) := by
      rw [torusPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm, h1, real_inner_comm, h2, Real.cos_sub]
      ring
    have h5 : ⟪cross (torusPoint K N t.1 t.2).2 (unitTangent K t.1), v (K 0 t.1)⟫ =
        r * Real.sin (t.2 - Θ t.1) := by
      have hx : ∀ x y z : Space, ⟪cross x y, z⟫ = ⟪x, cross y z⟫ := fun x y z => by
        simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
        ring
      have h6 := inner_cross_swap (unitTangent K t.1) (N t.1) (v (K 0 t.1))
      rw [hx, torusPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_cross_cross, pp, hu.2.2, ← neg_eq_iff_eq_neg.2 h6, real_inner_comm, h2,
        real_inner_comm, h1, Real.sin_sub]
      ring
    have h6 : frameOffset (complexPart (star (R t : ℍ[ℝ]) * Q (K 0 t.1)))
        (crossPart (star (R t : ℍ[ℝ]) * Q (K 0 t.1))) =
          ((‖v (K 0 t.1)‖⁻¹ * r : ℝ) : ℂ) * exp ((t.2 - Θ t.1 : ℝ) * I) := by
      rw [h3, real_inner_smul_right, real_inner_smul_right, h4, h5]
      apply Complex.ext
      · rw [re_ofReal_mul, exp_ofReal_mul_I_re]
        ring
      · rw [im_ofReal_mul, exp_ofReal_mul_I_im]
        ring
    have h7 : 0 < ‖v (K 0 t.1)‖⁻¹ * r := mul_pos (inv_pos.2 (norm_pos_iff.2 (h _).1)) hr
    simp only [Function.comp_apply]
    rw [h6, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg h7.le]
  · have h1 : (R (t.1 + 2 * π, t.2) : ℍ[ℝ]) = -R t := congrArg Subtype.val (hR.add_left t)
    simp only [Function.comp_apply, h1, K.periodic 0 t.1, star_neg, neg_mul]
    exact hsign _
  · have h1 : (R (t.1, t.2 + 2 * π) : ℍ[ℝ]) = -R t := congrArg Subtype.val (hR.add_right t)
    simp only [Function.comp_apply, h1, star_neg, neg_mul]
    exact hsign _

end KnotContact

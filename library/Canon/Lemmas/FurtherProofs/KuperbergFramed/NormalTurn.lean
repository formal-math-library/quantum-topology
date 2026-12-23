/-
Turning a framing about the normal of a surface and back about its first vector.
-/
import Canon.Lemmas.Kuperberg.FramedCliffordReverse
import Canon.Lemmas.Kuperberg.FramedSaddleCircle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalWinding
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Screw

/-!
# Turns about the normal of a surface

On a surface let a framing be changed by the turn about the normal, followed by the turn by the same
angle back about the first vector.  Then the projection of the first vector to the surface turns by
this angle, and so does the projection of the normal to the plane of the last two vectors.  In a
framed diagram the rotation and the twist along a circle change by the same function.

## Main results

* `FurtherProofs.KuperbergFramed.unitNormal`: the unit normal in the coordinates of the frame.
* `FurtherProofs.KuperbergFramed.isCircleRotation_of_screw_along`,
  `FurtherProofs.KuperbergFramed.isCircleRotation_of_screw`: the rotation and the twist along a
  circle.
* `FurtherProofs.KuperbergFramed.isCombingZero_iff_of_screw`: the zeros of the combing.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The turn about a direction. -/
def axisTurn (a : ℝ) (u : VecThree) : ℍ[ℝ] := (Real.cos a : ℍ[ℝ]) + imag (Real.sin a • u)

/-- The screw is the product of two turns. -/
theorem screw_eq (a : ℝ) (u : VecThree) :
    screw a u = axisTurn a u * axisTurn a (EuclideanSpace.single 0 1) := rfl

/-- The screw has the period `π`. -/
theorem screw_add_int_mul_pi (a : ℝ) (n : ℤ) (u : VecThree) : screw (a + n * π) u = screw a u := by
  rw [screw, screw, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, one_mul, one_mul]
  · rw [h.neg_one_zpow]
    ext <;> simp

/-- The turn backwards. -/
theorem star_axisTurn (a : ℝ) (u : VecThree) : star (axisTurn a u) = axisTurn (-a) u := by
  ext <;> simp [axisTurn]

/-- The action of a turn on the vectors orthogonal to its axis. -/
theorem rotor_axisTurn_of_inner_eq_zero {u v : VecThree} (hu : ‖u‖ = 1) (h : inner ℝ u v = 0)
    (a : ℝ) : rotor (axisTurn a u) v = Real.cos (2 * a) • v + Real.sin (2 * a) •
      !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0] := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  have h2 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using h
  have hc : Real.cos (2 * a) = Real.cos a ^ 2 - Real.sin a ^ 2 := Real.cos_two_mul' a
  have hs := Real.sin_two_mul a
  ext i
  fin_cases i
  · simp [rotor_apply, axisTurn, hc, hs]
    linear_combination 2 * Real.sin a ^ 2 * u 0 * h2 + Real.sin a ^ 2 * v 0 * h1
  · simp [rotor_apply, axisTurn, hc, hs]
    linear_combination 2 * Real.sin a ^ 2 * u 1 * h2 + Real.sin a ^ 2 * v 1 * h1
  · simp [rotor_apply, axisTurn, hc, hs]
    linear_combination 2 * Real.sin a ^ 2 * u 2 * h2 + Real.sin a ^ 2 * v 2 * h1

/-- A turn keeps its axis. -/
theorem rotor_axisTurn_self {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) : rotor (axisTurn a u) u = u := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  have hc := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i
  · simp [rotor_apply, axisTurn]
    linear_combination -Real.sin a ^ 2 * u 0 * h1 + u 0 * hc
  · simp [rotor_apply, axisTurn]
    linear_combination -Real.sin a ^ 2 * u 1 * h1 + u 1 * hc
  · simp [rotor_apply, axisTurn]
    linear_combination -Real.sin a ^ 2 * u 2 * h1 + u 2 * hc

/-- The turn about the first coordinate vector. -/
theorem rotor_axisTurn_single (a : ℝ) (v : VecThree) :
    rotor (axisTurn a (EuclideanSpace.single 0 1)) v =
      !₂[v 0, Real.cos (2 * a) * v 1 - Real.sin (2 * a) * v 2,
        Real.sin (2 * a) * v 1 + Real.cos (2 * a) * v 2] := by
  have hc : Real.cos (2 * a) = Real.cos a ^ 2 - Real.sin a ^ 2 := Real.cos_two_mul' a
  have hs := Real.sin_two_mul a
  have h1 := Real.cos_sq_add_sin_sq a
  ext i
  fin_cases i
  · simp [rotor_apply, axisTurn]
    linear_combination v 0 * h1
  · simp [rotor_apply, axisTurn, hc, hs]
    ring
  · simp [rotor_apply, axisTurn, hc, hs]
    ring

/-- A product of quaternions acts by the composite. -/
theorem rotor_mul_apply (p q : ℍ[ℝ]) (v : VecThree) : rotor (p * q) v = rotor p (rotor q v) := by
  rw [rotor_mul]
  rfl

/-- The inverse of the screw is a turn about its axis and one about the first coordinate vector. -/
theorem rotor_star_screw (a : ℝ) (u v : VecThree) : rotor (star (screw a u)) v =
    rotor (axisTurn (-a) (EuclideanSpace.single 0 1)) (rotor (axisTurn (-a) u) v) := by
  rw [screw_eq, star_mul, star_axisTurn, star_axisTurn, rotor_mul_apply]

/-- The inverse of the screw takes its axis to the turned axis. -/
theorem rotor_star_screw_self {u : VecThree} (hu : ‖u‖ = 1) (a : ℝ) :
    rotor (star (screw a u)) u = !₂[u 0, Real.cos (2 * a) * u 1 + Real.sin (2 * a) * u 2,
      -(Real.sin (2 * a) * u 1) + Real.cos (2 * a) * u 2] := by
  rw [rotor_star_screw, rotor_axisTurn_self hu, rotor_axisTurn_single, mul_neg, Real.cos_neg,
    Real.sin_neg]
  ext i
  fin_cases i <;> simp

/-- The first coordinate of a vector orthogonal to the axis after the inverse of the screw, and its
vector product with the axis. -/
theorem rotor_star_screw_of_inner_eq_zero {u v : VecThree} (hu : ‖u‖ = 1) (h : inner ℝ u v = 0)
    (a : ℝ) :
    rotor (star (screw a u)) v 0 = Real.cos (2 * a) * v 0 +
        Real.sin (2 * a) * (v 1 * u 2 - v 2 * u 1) ∧
      rotor (star (screw a u)) v 1 * rotor (star (screw a u)) u 2 -
          rotor (star (screw a u)) v 2 * rotor (star (screw a u)) u 1 =
        Real.cos (2 * a) * (v 1 * u 2 - v 2 * u 1) - Real.sin (2 * a) * v 0 := by
  have h1 := norm_sq_three u
  rw [hu] at h1
  have h2 : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    simpa [PiLp.inner_apply, Fin.sum_univ_three, mul_comm] using h
  have hc := Real.cos_sq_add_sin_sq (2 * a)
  have e : rotor (star (screw a u)) v = rotor (axisTurn (-a) (EuclideanSpace.single 0 1))
      (Real.cos (2 * a) • v - Real.sin (2 * a) •
        !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]) := by
    rw [rotor_star_screw, rotor_axisTurn_of_inner_eq_zero hu h, mul_neg, Real.cos_neg, Real.sin_neg,
      neg_smul, ← sub_eq_add_neg]
  rw [e, rotor_star_screw_self hu, rotor_axisTurn_single, mul_neg, Real.cos_neg, Real.sin_neg]
  constructor
  · simp
    ring
  · simp
    linear_combination
      ((Real.cos (2 * a) * v 1 - Real.sin (2 * a) * (u 2 * v 0 - u 0 * v 2)) * u 2 -
      (Real.cos (2 * a) * v 2 - Real.sin (2 * a) * (u 0 * v 1 - u 1 * v 0)) * u 1) * hc +
      Real.sin (2 * a) * v 0 * h1 + Real.sin (2 * a) * u 0 * h2

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {p : M} {q : ℍ[ℝ]}

/-- The coordinates of the differential of a function in a frame, as a vector. -/
def gradVec (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (p : M) :
    VecThree := WithLp.toLp 2 (frameGradient F h p)

/-- Its coordinates. -/
theorem gradVec_apply (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (p : M) (i : Fin 3) : gradVec F h p i = frameGradient F h p i := rfl

/-- **The unit normal of a surface** in the coordinates of a frame. -/
def unitNormal (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ) (p : M) :
    VecThree := ‖gradVec F h p‖⁻¹ • gradVec F h p

/-- The coordinates of a tangent vector in a turned frame. -/
theorem symm_apply_of_rotor (hq : Quaternion.normSq q = 1) (hG : ∀ v, G p v = F p (rotor q v))
    (w : TangentSpace I p) : (G p).symm w = rotor (star q) ((F p).symm w) := by
  refine (G p).injective ?_
  rw [LinearEquiv.apply_symm_apply, hG, ← rotor_mul_apply, Quaternion.self_mul_star, hq]
  simp [rotor_one]

/-- The adjoint of a turn. -/
theorem inner_rotor_left (hq : Quaternion.normSq q = 1) (u v : VecThree) :
    inner ℝ (rotor q u) v = inner ℝ u (rotor (star q) v) := by
  have h1 := inner_rotor (star q) (rotor q u) v
  rw [← rotor_mul_apply, Quaternion.star_mul_self, hq, Quaternion.normSq_star, hq] at h1
  simpa [rotor_one] using h1.symm

/-- The differential of a function in a turned frame. -/
theorem gradVec_of_rotor (hq : Quaternion.normSq q = 1) (hG : ∀ v, G p v = F p (rotor q v)) :
    gradVec G h p = rotor (star q) (gradVec F h p) := by
  ext i
  have h1 : frameGradient G h p i = inner ℝ (rotor q (EuclideanSpace.single i 1))
      (gradVec F h p) := by
    rw [frameGradient, hG, mfderiv_eq_sum_frameGradient F]
    simp [PiLp.inner_apply, gradVec_apply, mul_comm]
  rw [gradVec_apply, h1, inner_rotor_left hq, EuclideanSpace.inner_single_left]
  simp

/-- The unit normal is a unit vector. -/
theorem norm_unitNormal (hN : gradVec F h p ≠ 0) : ‖unitNormal F h p‖ = 1 := by
  rw [unitNormal, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hN)]

/-- The differential is a multiple of the unit normal. -/
theorem norm_smul_unitNormal (hN : gradVec F h p ≠ 0) :
    ‖gradVec F h p‖ • unitNormal F h p = gradVec F h p := by
  rw [unitNormal, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hN), one_smul]

/-- The length of the differential. -/
theorem norm_gradVec (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (p : M) : ‖gradVec F h p‖ = √(∑ i, frameGradient F h p i ^ 2) := by
  simp [EuclideanSpace.norm_eq, gradVec_apply]

section Point

variable {a : ℝ} (hN : gradVec F h p ≠ 0)
  (hG : ∀ v, G p v = F p (rotor (screw (π * a) (unitNormal F h p)) v))

include hN hG

/-- **The differential of the function of the surface after the turn.** -/
theorem frameGradient_of_screw : frameGradient G h p 0 = frameGradient F h p 0 ∧
    frameGradient G h p 1 = Real.cos (2 * π * a) * frameGradient F h p 1 +
      Real.sin (2 * π * a) * frameGradient F h p 2 ∧
    frameGradient G h p 2 = -(Real.sin (2 * π * a) * frameGradient F h p 1) +
      Real.cos (2 * π * a) * frameGradient F h p 2 := by
  have h1 := gradVec_of_rotor (normSq_screw (norm_unitNormal hN) _) hG (h := h)
  have h2 : ∀ i, frameGradient F h p i = ‖gradVec F h p‖ * unitNormal F h p i := fun i => by
    rw [← gradVec_apply, ← norm_smul_unitNormal hN]
    simp [norm_smul, norm_unitNormal hN]
  conv_rhs at h1 => rw [← norm_smul_unitNormal hN, map_smul, rotor_star_screw_self
    (norm_unitNormal hN), ← mul_assoc]
  have h3 : ∀ i, frameGradient G h p i = gradVec G h p i := fun i => rfl
  simp only [h3, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
    ring
  · simp
    ring

/-- The length of the differential does not change. -/
theorem sum_frameGradient_sq_of_screw :
    ∑ i, frameGradient G h p i ^ 2 = ∑ i, frameGradient F h p i ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := frameGradient_of_screw hN hG
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
  linear_combination (frameGradient F h p 1 ^ 2 + frameGradient F h p 2 ^ 2) *
    Real.cos_sq_add_sin_sq (2 * π * a)

/-- **The zeros of the combing** do not change. -/
theorem isCombingZero_iff_of_screw : IsCombingZero G h p ↔ IsCombingZero F h p := by
  obtain ⟨-, h1, h2⟩ := frameGradient_of_screw hN hG
  have h3 := Real.cos_sq_add_sin_sq (2 * π * a)
  unfold IsCombingZero
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · linear_combination Real.cos (2 * π * a) * ha - Real.sin (2 * π * a) * hb -
        frameGradient F h p 1 * h3
    · linear_combination Real.sin (2 * π * a) * ha + Real.cos (2 * π * a) * hb -
        frameGradient F h p 2 * h3
  · rintro ⟨ha, hb⟩
    simp [ha, hb]

/-- **The angle of a tangent vector of the surface** after the turn. -/
theorem isAngle_of_screw {w : TangentSpace I p} (hw : mfderiv I 𝓘(ℝ, ℝ) h p w = 0) {α : ℝ}
    (hα : IsAngle ((F p).symm w 0 * √(∑ i, frameGradient F h p i ^ 2))
      ((F p).symm w 1 * frameGradient F h p 2 - (F p).symm w 2 * frameGradient F h p 1) α) :
    IsAngle ((G p).symm w 0 * √(∑ i, frameGradient G h p i ^ 2))
      ((G p).symm w 1 * frameGradient G h p 2 - (G p).symm w 2 * frameGradient G h p 1)
      (α - a) := by
  have hn := norm_unitNormal hN
  have hq := normSq_screw hn (π * a)
  set m := √(∑ i, frameGradient F h p i ^ 2) with hm
  have hmn : ‖gradVec F h p‖ = m := norm_gradVec F h p
  set u := unitNormal F h p with hu
  set V := (F p).symm w with hV
  have h2 : ∀ i, frameGradient F h p i = m * u i := fun i => by
    rw [← gradVec_apply, ← norm_smul_unitNormal hN, hmn]
    rfl
  have h3 : ∀ i, frameGradient G h p i = m * rotor (star (screw (π * a) u)) u i := fun i => by
    rw [← gradVec_apply, gradVec_of_rotor hq hG, ← norm_smul_unitNormal hN, map_smul, hmn]
    rfl
  have horth : inner ℝ u V = 0 := by
    have h4 : ∑ i, V i * frameGradient F h p i = 0 :=
      (mfderiv_eq_sum_frameGradient F h p w).symm.trans hw
    rw [hu, unitNormal, inner_smul_left, PiLp.inner_apply]
    simpa [gradVec_apply] using Or.inr h4
  obtain ⟨e1, e2⟩ := rotor_star_screw_of_inner_eq_zero hn horth (π * a)
  have h5 := hα.rotate (-(2 * π * a))
  have e3 : α + -(2 * π * a) / (2 * π) = α - a := by
    have := Real.pi_ne_zero
    field_simp
    ring
  rw [e3, Real.cos_neg, Real.sin_neg, h2, h2] at h5
  rw [sum_frameGradient_sq_of_screw hN hG, symm_apply_of_rotor hq hG, h3, h3, ← hm]
  rw [← mul_assoc 2 π a] at e1 e2
  convert h5 using 1
  · rw [e1]
    ring
  · linear_combination m * e2

end Point

/-- **The rotation and the twist along a circle** of the surface change by the angle of the turn,
which is a function along the circle and `0` at the beginning. -/
theorem isCircleRotation_of_screw_along {c : Circle → M} {σ θ ψ₀ k : ℝ} {ϑ ψ a : ℝ → ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hh : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℝ) h (c z))
    (hc0 : ∀ z, h (c z) = 0) (hG₁ : G (c 1) = F (c 1))
    (hG : ∀ s v, G (c (Circle.exp s)) v =
      F (c (Circle.exp s)) (rotor (screw (π * a s) (unitNormal F h (c (Circle.exp s)))) v))
    (ha : ContinuousOn a (Ioo 0 (2 * π))) (ha0 : Tendsto a (𝓝[>] 0) (𝓝 0))
    (ha2 : Tendsto a (𝓝[<] (2 * π)) (𝓝 k)) (hk : σ * k = k) :
    IsCircleRotation G h c σ (fun s => ϑ s - a s) (fun s => ψ s - a s) (θ - k) ψ₀ := by
  obtain ⟨hsm, hϑc, hψc, hang, hϑ0, hϑ2, hψ0, hψ2, hψi, hg⟩ := hc
  refine ⟨hsm, hϑc.sub ha, hψc.sub ha, fun τ hτ => ?_, by simpa using hϑ0.sub ha0, hϑ2.sub ha2,
    by simpa using hψ0.sub ha0, ?_, hψi, by simpa only [frameGradient, hG₁] using hg⟩
  · obtain ⟨h1, h2⟩ := hang τ hτ
    have hNτ : gradVec F h (c (Circle.exp τ)) ≠ 0 := fun h0 => by
      have h3 : ∀ i, frameGradient F h (c (Circle.exp τ)) i = 0 := fun i => by
        rw [← gradVec_apply, h0]
        rfl
      rw [h3, h3] at h2
      exact h2.ne_zero rfl
    have hw : mfderiv I 𝓘(ℝ, ℝ) h (c (Circle.exp τ))
        (mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c (Circle.exp s)) τ (1 : ℝ)) = 0 :=
      (mfderiv_eq_sum_frameGradient F h _ _).trans
        (sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hh _)
          (hsm.mdifferentiableAt (by simp)) hc0)
    refine ⟨isAngle_of_screw hNτ (hG _) hw h1, ?_⟩
    obtain ⟨-, e1, e2⟩ := frameGradient_of_screw hNτ (hG _)
    have h5 := h2.rotate (-(2 * π * a τ))
    have e3 : ψ τ + -(2 * π * a τ) / (2 * π) = ψ τ - a τ := by
      have := Real.pi_ne_zero
      field_simp
      ring
    rw [e3, Real.cos_neg, Real.sin_neg] at h5
    rw [e1, e2]
    convert h5 using 1 <;> ring
  · rw [mul_sub, hk, ← add_sub_assoc]
    exact hψ2.sub ha2

/-- **The rotation and the twist along a circle** of the surface change by the angle of the turn. -/
theorem isCircleRotation_of_screw {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} {a : M → ℝ}
    (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hh : ∀ z, MDifferentiableAt I 𝓘(ℝ, ℝ) h (c z))
    (hc0 : ∀ z, h (c z) = 0)
    (hG : ∀ z v, G (c z) v = F (c z) (rotor (screw (π * a (c z)) (unitNormal F h (c z))) v))
    (ha : Continuous fun s : ℝ => a (c (Circle.exp s))) {k : ℤ} (hk : a (c 1) = k) :
    IsCircleRotation G h c σ (fun s => ϑ s - a (c (Circle.exp s)) + k)
      (fun s => ψ s - a (c (Circle.exp s)) + k) θ ψ₀ := by
  have h0 : Tendsto (fun s : ℝ => a (c (Circle.exp s)) - k) (𝓝 0) (𝓝 0) := by
    simpa [hk] using (ha.tendsto 0).sub_const (k : ℝ)
  have h2 : Tendsto (fun s : ℝ => a (c (Circle.exp s)) - k) (𝓝 (2 * π)) (𝓝 0) := by
    simpa [hk] using (ha.tendsto (2 * π)).sub_const (k : ℝ)
  have h1 := isCircleRotation_of_screw_along (G := G) (a := fun s => a (c (Circle.exp s)) - k) hc hh
    hc0 (LinearEquiv.ext fun v => ?_) (fun s v => ?_) (ha.sub continuous_const).continuousOn
    (h0.mono_left nhdsWithin_le_nhds) (h2.mono_left nhdsWithin_le_nhds) (mul_zero σ)
  · simpa only [sub_sub_eq_add_sub, sub_zero, add_sub_right_comm] using h1
  · rw [hG, hk, screw_of_sin_eq_zero (by rw [mul_comm]; exact Real.sin_int_mul_pi k), rotor_one]
    rfl
  · have h3 := screw_add_int_mul_pi (π * (a (c (Circle.exp s)) - k)) k
    rw [show π * (a (c (Circle.exp s)) - k) + k * π = π * a (c (Circle.exp s)) by ring] at h3
    rw [hG, h3]

end FurtherProofs.KuperbergFramed

end

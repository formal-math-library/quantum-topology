/-
The coordinates of two conormal tori that a diffeomorphism near the identity exchanges.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Composite
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Cylindrical
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.DiscFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.SeifertLift

/-!
# Coordinates of two tori

A diffeomorphism of space near the identity carries one knot to another, and its cotangent lift
carries the cone over one conormal torus to that over the other.  It hardly turns the covectors and
the tangents.  So it moves the coordinates of boundary points with frames by periodic functions.

## Main results

* `KnotContact.IsSeifertNormal.exists_angleMap`: the angles on the two tori.
* `KnotContact.LinkCoordinates.exists_coordinateMap`: the coordinates of boundary points.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

/-- A unit vector with a multiple near another one has nearly the same direction. -/
theorem le_inner_of_norm_sub_le {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t)
    (h : ‖t • v - u‖ ≤ 1 / 4) : 9 / 10 ≤ ⟪u, v⟫ := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq_real, norm_smul, hu, hv, real_inner_smul_left, real_inner_comm,
    Real.norm_of_nonneg ht.le] at h1
  nlinarith [sq_nonneg (t - 9 / 10)]

/-- The planes normal to near vectors are turned in the same sense. -/
theorem inner_cross_pos {D : Space →L[ℝ] Space} (hD : ‖D - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4)
    {T₀ N₀ T₁ N₁ : Space} (h₀ : IsUnitPair T₀ N₀) (h₁ : IsUnitPair T₁ N₁) (hT : 9 / 10 ≤ ⟪T₀, T₁⟫)
    (hN : 9 / 10 ≤ ⟪N₁, N₀⟫) : 0 < ⟪cross T₁ N₁, D (cross T₀ N₀)⟫ := by
  have hW : ∀ {T N : Space}, IsUnitPair T N → ‖cross T N‖ = 1 := fun {T N} h => by
    simpa using norm_tangent h (Real.pi / 2)
  have h1 := (D - ContinuousLinearMap.id ℝ Space).le_of_opNorm_le hD (cross T₀ N₀)
  have h2 := (abs_real_inner_le_norm (cross T₁ N₁)
    ((D - ContinuousLinearMap.id ℝ Space) (cross T₀ N₀))).trans
    (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  rw [hW h₀, hW h₁] at h2
  have h3 : ⟪cross T₁ N₁, cross T₀ N₀⟫ = ⟪T₀, T₁⟫ * ⟪N₁, N₀⟫ - ⟪T₁, N₀⟫ * ⟪N₁, T₀⟫ := by
    simp only [cross, crossProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    simp [Fin.sum_univ_three]
    ring
  -- the products of the tangents with the normals are small
  have h4 : ∀ {a b c : Space}, IsUnitPair a b → ‖c‖ = 1 → ⟪c, a⟫ ^ 2 + ⟪c, b⟫ ^ 2 ≤ 1 :=
    fun {a b c} h hc => by
      obtain ⟨aa, bb, ab⟩ := h.inner_self
      have h5 := real_inner_self_nonneg (x := c - ⟪c, a⟫ • a - ⟪c, b⟫ • b)
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, aa,
        bb, ab, real_inner_comm a b, real_inner_comm c a, real_inner_comm c b,
        real_inner_self_eq_norm_sq c, hc] at h5
      linarith
  have h5 := h4 h₀ h₁.1
  have h6 := h4 h₁ h₀.1
  rw [real_inner_comm] at h5
  rw [real_inner_comm N₁ T₀] at h6
  rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_right, h3] at h2
  have h7 := (abs_le.1 h2).1
  nlinarith [sq_nonneg (⟪T₁, N₀⟫ - ⟪N₁, T₀⟫), sq_nonneg (⟪T₁, N₀⟫ + ⟪N₁, T₀⟫)]

variable {K₀ K₁ : SpaceKnot} {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}

/-- Near the identity the cotangent lift hardly turns the covectors. -/
theorem le_inner_direction_cotangentLift
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) {x : Phase}
    (hx : x.2 ≠ 0) : 9 / 10 ≤ ⟪direction x, direction (cotangentLift φ.symm x)⟫ := by
  have h0 := cotangentLift_snd_ne_zero φ.symm hx
  obtain ⟨q, p⟩ := x
  obtain ⟨q, rfl⟩ : ∃ r, φ r = q := φ.surjective q
  refine le_inner_of_norm_sub_le (norm_direction hx) (norm_direction h0)
    (t := ‖p‖⁻¹ * ‖(cotangentLift φ.symm (φ q, p)).2‖)
    (mul_pos (inv_pos.2 (norm_pos_iff.2 hx)) (norm_pos_iff.2 h0)) ?_
  have h1 : ‖ContinuousLinearMap.adjoint (fderiv ℝ φ q) - ContinuousLinearMap.id ℝ Space‖ ≤
      1 / 4 := by
    rw [← ContinuousLinearMap.adjoint_id, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hφ q
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ h1 (direction (φ q, p))
  rw [norm_direction hx, mul_one] at h2
  rw [mul_smul, norm_smul_direction h0, cotangentLift_symm_apply]
  rwa [sub_apply, direction, map_smul] at h2

/-- The velocities of the two knots. -/
theorem deriv_eq_fderiv (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s) (s : ℝ) :
    deriv (K₁ 0) s = fderiv ℝ φ (K₀ 0 s) (deriv (K₀ 0) s) := by
  rw [show K₁ 0 = φ ∘ K₀ 0 from funext fun s => (hK s).symm]
  exact fderiv_comp_deriv s ((contDiff_diffeomorph φ).differentiable (by simp) _)
    ((K₀.contDiff 0).differentiable (by simp) s)

/-- Near the identity the tangents of the two knots have nearly the same direction. -/
theorem le_inner_unitTangent (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) (s : ℝ) :
    9 / 10 ≤ ⟪unitTangent K₀ s, unitTangent K₁ s⟫ := by
  have h0 := K₀.deriv_ne_zero 0 s
  have h1 := K₁.deriv_ne_zero 0 s
  refine le_inner_of_norm_sub_le (by simp [unitTangent, norm_smul, h0])
    (by simp [unitTangent, norm_smul, h1]) (t := ‖deriv (K₀ 0) s‖⁻¹ * ‖deriv (K₁ 0) s‖)
    (mul_pos (inv_pos.2 (norm_pos_iff.2 h0)) (norm_pos_iff.2 h1)) ?_
  have h2 := ContinuousLinearMap.le_of_opNorm_le _ (hφ (K₀ 0 s)) (unitTangent K₀ s)
  rw [unitTangent, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0),
    mul_one] at h2
  rw [unitTangent, unitTangent, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h1),
    mul_one, deriv_eq_fderiv hK]
  rwa [sub_apply, map_smul] at h2

/-- The covectors of the torus vanish on the velocity of the knot. -/
theorem IsSeifertNormal.inner_torusPoint {K : SpaceKnot} {N : ℝ → Space} (h : IsSeifertNormal K N)
    (s θ : ℝ) : ⟪(torusPoint K N s θ).2, deriv (K 0) s⟫ = 0 := by
  have h1 := (inner_self_cross (unitTangent K s) (N s)).1
  nth_rw 1 [unitTangent] at h1
  rw [real_inner_smul_left] at h1
  rw [torusPoint, inner_add_left, real_inner_smul_left, real_inner_smul_left, h.inner_deriv,
    real_inner_comm, (mul_eq_zero.1 h1).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s))), mul_zero, mul_zero, add_zero]

/-- A triangular matrix with positive entries on the diagonal turns no vector about. -/
theorem mem_slitPlane_of_pos {r β γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (θ : ℝ) :
    (⟨(r * Real.cos θ + β * Real.sin θ) * Real.cos θ + γ * Real.sin θ * Real.sin θ,
      γ * Real.sin θ * Real.cos θ - (r * Real.cos θ + β * Real.sin θ) * Real.sin θ⟩ : ℂ) ∈
        Complex.slitPlane := by
  have h := Real.sin_sq_add_cos_sq θ
  rw [Complex.mem_slitPlane_iff, or_iff_not_imp_right, not_not]
  dsimp only
  intro h1
  rcases eq_or_ne (Real.sin θ) 0 with h2 | h2
  · rw [h2] at h ⊢
    have h3 : Real.cos θ ^ 2 = 1 := by linarith
    convert hr using 1
    linear_combination r * h3
  · have h3 : β * Real.sin θ = (γ - r) * Real.cos θ :=
      mul_left_cancel₀ h2 (by linear_combination -h1)
    convert hγ using 1
    linear_combination Real.cos θ * h3 + γ * h

/-- The cotangent lift moves the angles of the torus by a periodic angle. -/
theorem IsSeifertNormal.exists_angleMap {N₀ N₁ : ℝ → Space} (h₀ : IsSeifertNormal K₀ N₀)
    (h₁ : IsSeifertNormal K₁ N₁) (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) :
    ∃ h : ℝ × ℝ → ℝ, Continuous h ∧ (∀ a : ℝ × ℝ, h (a.1 + 2 * Real.pi, a.2) = h a) ∧
      (∀ a : ℝ × ℝ, h (a.1, a.2 + 2 * Real.pi) = h a) ∧
      ∀ a : ℝ × ℝ, unitCovector (KnotContact.cotangentLift φ.symm (torusPoint K₁ N₁ a.1 a.2)) =
        torusPoint K₀ N₀ a.1 (a.2 + h a) := by
  have h' := h₁.cotangentLift hK hφ
  obtain ⟨α, hα, hαp, hαN⟩ := h₀.exists_periodic_angle h'
  set N : ℝ → Space := fun s => direction (KnotContact.cotangentLift φ.symm (K₁ 0 s, N₁ s))
  let v : ℝ → ℝ → Space := fun s θ =>
    (KnotContact.cotangentLift φ.symm (torusPoint K₁ N₁ s θ)).2
  let V : ℝ → Space := fun s => cross (unitTangent K₀ s) (N s)
  have hv : ∀ s θ, KnotContact.cotangentLift φ.symm (torusPoint K₁ N₁ s θ) = (K₀ 0 s,
      ContinuousLinearMap.adjoint (fderiv ℝ φ (K₀ 0 s)) (torusPoint K₁ N₁ s θ).2) := fun s θ => by
    rw [← cotangentLift_symm_apply, hK]
    rfl
  have hN₁ : ∀ s, N₁ s ≠ 0 := fun s => norm_ne_zero_iff.1 (by
    rw [h₁.norm_eq_one]
    exact one_ne_zero)
  have hv0 : ∀ s, 0 < ‖v s 0‖ ∧ v s 0 = ‖v s 0‖ • N s := fun s => by
    have h1 : torusPoint K₁ N₁ s 0 = (K₁ 0 s, N₁ s) := by simp [torusPoint]
    have h2 : v s 0 ≠ 0 := by
      simp only [v, h1]
      exact cotangentLift_snd_ne_zero φ.symm (hN₁ s)
    have h3 : N s = ‖v s 0‖⁻¹ • v s 0 := by
      simp only [v, h1]
      rfl
    rw [h3, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h2), one_smul]
    exact ⟨norm_pos_iff.2 h2, rfl⟩
  have hv1 : ∀ s θ, v s θ = Real.cos θ • v s 0 + Real.sin θ • v s (Real.pi / 2) := fun s θ => by
    simp only [v, hv]
    simp [torusPoint]
  let r : ℝ → ℝ := fun s => ⟪v s 0, N s⟫
  let β : ℝ → ℝ := fun s => ⟪v s (Real.pi / 2), N s⟫
  let γ : ℝ → ℝ := fun s => ⟪v s (Real.pi / 2), V s⟫
  have hr : ∀ s, 0 < r s := fun s => by
    simp only [r]
    rw [(hv0 s).2, real_inner_smul_left, real_inner_self_eq_norm_sq, h'.norm_eq_one, one_pow,
      mul_one]
    exact (hv0 s).1
  have hγ : ∀ s, 0 < γ s := fun s => by
    have h1 := inner_cross_pos (hφ (K₀ 0 s)) (isUnitPair_unitTangent h' s)
      (isUnitPair_unitTangent h₁ s) (le_inner_unitTangent hK hφ s) (by
        have h2 := le_inner_direction_cotangentLift hφ (x := (K₁ 0 s, N₁ s)) (hN₁ s)
        rwa [direction, h₁.norm_eq_one, inv_one, one_smul] at h2)
    rw [← ContinuousLinearMap.adjoint_inner_left] at h1
    simp only [γ, v, hv]
    simpa [torusPoint] using h1
  let z : ℝ × ℝ → ℂ := fun a =>
    ⟨(r a.1 * Real.cos a.2 + β a.1 * Real.sin a.2) * Real.cos a.2 +
        γ a.1 * Real.sin a.2 * Real.sin a.2,
      γ a.1 * Real.sin a.2 * Real.cos a.2 -
        (r a.1 * Real.cos a.2 + β a.1 * Real.sin a.2) * Real.sin a.2⟩
  have hz : ∀ a, z a ∈ Complex.slitPlane := fun a => mem_slitPlane_of_pos (hr _) (hγ _) _
  refine ⟨fun a => (z a).arg + α a.1, ?_, fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have h1 : Continuous fun a : ℝ × ℝ => v a.1 a.2 :=
      ((contDiff_cotangentLift φ.symm).continuous.comp h₁.continuous_torusPoint).snd
    have h2 : Continuous V := by
      have h3 := (h'.continuous_torusPoint.comp (f := fun s : ℝ => (s, Real.pi / 2))
        (by fun_prop)).snd
      simpa [torusPoint, Function.comp_def] using h3
    have h3 := h'.contDiff.continuous
    have h4 (θ : ℝ) : Continuous fun s => v s θ := h1.comp (f := fun s => (s, θ)) (by fun_prop)
    have h5 : Continuous r := (h4 _).inner h3
    have h6 : Continuous β := (h4 _).inner h3
    have h7 : Continuous γ := (h4 _).inner h2
    have h8 : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp
      (f := fun a => ((z a).re, (z a).im)) (by
        dsimp only [z]
        fun_prop)
    refine Continuous.add (continuous_iff_continuousAt.2 fun a => ?_)
      (hα.continuous.comp continuous_fst)
    exact (Complex.continuousAt_arg (hz a)).comp h8.continuousAt
  · have h1 : ∀ {K : SpaceKnot} {N : ℝ → Space}, IsSeifertNormal K N → ∀ θ,
        torusPoint K N (a.1 + 2 * Real.pi) θ = torusPoint K N a.1 θ := fun h θ =>
      (h.torusPoint_eq_iff.2 ⟨1, 0, by simp, by simp⟩).symm
    have h2 : V (a.1 + 2 * Real.pi) = V a.1 := by
      simpa [torusPoint] using congrArg Prod.snd (h1 h' (Real.pi / 2))
    simp only [z, r, β, γ, v, h1 h₁, h2, h'.periodic a.1, hαp a.1]
  · simp only [z, Real.sin_add_two_pi, Real.cos_add_two_pi]
  · rw [← add_assoc, ← hαN]
    have h1 : v a.1 a.2 = ‖z a‖ • (torusPoint K₀ N a.1 (a.2 + (z a).arg)).2 := by
      have h2 : ⟪v a.1 a.2, unitTangent K₀ a.1⟫ = 0 := by
        simp only [v, hv]
        rw [ContinuousLinearMap.adjoint_inner_left, unitTangent, map_smul, ← deriv_eq_fderiv hK,
          real_inner_smul_right, h₁.inner_torusPoint, mul_zero]
      have h3 : ⟪v a.1 a.2, N a.1⟫ = r a.1 * Real.cos a.2 + β a.1 * Real.sin a.2 := by
        rw [hv1, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      have h4 : ⟪v a.1 a.2, V a.1⟫ = γ a.1 * Real.sin a.2 := by
        rw [hv1, inner_add_left, real_inner_smul_left, real_inner_smul_left, (hv0 a.1).2,
          real_inner_smul_left, (inner_self_cross _ _).2]
        ring
      have h5 := Complex.norm_mul_cos_arg (z a)
      have h6 := Complex.norm_mul_sin_arg (z a)
      have h7 := Real.sin_sq_add_cos_sq a.2
      rw [eq_smul_add_smul_of_inner_eq_zero (isUnitPair_unitTangent h' a.1) h2, torusPoint,
        smul_add, smul_smul, smul_smul, Real.cos_add, Real.sin_add]
      refine congrArg₂ (fun x y => x • N a.1 + y • V a.1) (h3.trans ?_) (h4.trans ?_)
      · simp only [z] at h5 h6 ⊢
        linear_combination -Real.cos a.2 * h5 + Real.sin a.2 * h6 -
          (r a.1 * Real.cos a.2 + β a.1 * Real.sin a.2) * h7
      · simp only [z] at h5 h6 ⊢
        linear_combination -Real.sin a.2 * h5 - Real.cos a.2 * h6 - γ a.1 * Real.sin a.2 * h7
    have h2 : ‖v a.1 a.2‖ = ‖z a‖ := by
      rw [h1, norm_smul, norm_norm, torusPoint, norm_tangent (isUnitPair_unitTangent h' a.1),
        mul_one]
    refine Prod.ext ?_ ?_
    · simp only [unitCovector, hv]
      rfl
    · show ‖v a.1 a.2‖⁻¹ • v a.1 a.2 = _
      rw [h2, h1, smul_smul,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (Complex.slitPlane_ne_zero (hz a))), one_smul]

/-- The lengths of the covectors do not matter for the directions of their lifts. -/
theorem unitCovector_cotangentLift {x : Phase} (hx : x.2 ≠ 0) :
    unitCovector (cotangentLift φ.symm (unitCovector x)) =
      unitCovector (cotangentLift φ.symm x) := by
  show unitCovector (cotangentLift φ.symm (scaleFibre ‖x.2‖⁻¹ x)) = _
  rw [cotangentLift_scaleFibre, unitCovector_scaleFibre (inv_pos.2 (norm_pos_iff.2 hx))]

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- Two frames whose vectors are near each other agree up to a small turn and a sign. -/
theorem re_star_mul_ne_zero {f g : sphere (0 : ℍ[ℝ]) 1} (h₁ : 2 < ‖(adPair g).1 + (adPair f).1‖ ^ 2)
    (h₂ : 2 < ‖(adPair g).2 + (adPair f).2‖ ^ 2) : (star (f : ℍ[ℝ]) * g).re ≠ 0 := by
  have key (j : ℍ[ℝ]) (j₀ : j.re = 0) (j₁ : j.imI = 0) (j₂ : j.imJ = 1) (j₃ : j.imK = 0) :
      ‖(g : ℍ[ℝ]) * j * star (g : ℍ[ℝ]) + f * j * star (f : ℍ[ℝ])‖ ^ 2 =
        4 * ((star (f : ℍ[ℝ]) * g).re ^ 2 + (star (f : ℍ[ℝ]) * g).imJ ^ 2) := by
    calc _ = ‖star (f : ℍ[ℝ]) * (g * j * star (g : ℍ[ℝ]) + f * j * star (f : ℍ[ℝ])) * g‖ ^ 2 := by
          rw [norm_mul, norm_mul, Quaternion.norm_star, norm_eq_of_mem_sphere,
            norm_eq_of_mem_sphere, one_mul, mul_one]
      _ = ‖star (f : ℍ[ℝ]) * g * j * (star (g : ℍ[ℝ]) * g) +
          star (f : ℍ[ℝ]) * f * j * (star (f : ℍ[ℝ]) * g)‖ ^ 2 := by
        congr 2
        noncomm_ring
      _ = _ := by
        rw [star_mul_sphere, star_mul_sphere, mul_one, one_mul, sq,
          ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [j₀, j₁, j₂, j₃]
        ring
  rw [norm_adPair_add] at h₁
  have h3 : 2 < 4 * ((star (f : ℍ[ℝ]) * g).re ^ 2 + (star (f : ℍ[ℝ]) * g).imJ ^ 2) :=
    h₂.trans_eq (key _ rfl rfl rfl rfl)
  have h4 : ‖star (f : ℍ[ℝ]) * g‖ * ‖star (f : ℍ[ℝ]) * g‖ = 1 := by
    rw [norm_mul, Quaternion.norm_star, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere]
    norm_num
  rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def'] at h4
  intro h5
  rw [h5] at h₁ h3 h4
  linarith [sq_nonneg (star (f : ℍ[ℝ]) * g).imK]

/-- Frames that are turned by one angle differ by one quaternion, up to the turn. -/
theorem star_mul_halfTurn (f g : sphere (0 : ℍ[ℝ]) 1) (t : ℝ) :
    (star ((f * halfTurn t : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) *
        (g * halfTurn t : sphere (0 : ℍ[ℝ]) 1)).re = (star (f : ℍ[ℝ]) * g).re ∧
      (star ((f * halfTurn t : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) *
        (g * halfTurn t : sphere (0 : ℍ[ℝ]) 1)).imI = (star (f : ℍ[ℝ]) * g).imI := by
  have e : star ((f * halfTurn t : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) *
      (g * halfTurn t : sphere (0 : ℍ[ℝ]) 1) =
        star (halfTurn t : ℍ[ℝ]) * (star (f : ℍ[ℝ]) * g * halfTurn t) := by
    show star ((f : ℍ[ℝ]) * halfTurn t) * ((g : ℍ[ℝ]) * halfTurn t) = _
    rw [star_mul]
    simp only [mul_assoc]
  have key (r k : ℍ[ℝ]) (h : r.re ^ 2 + r.imI ^ 2 = 1) (hj : r.imJ = 0) (hk : r.imK = 0) :
      (star r * (k * r)).re = k.re ∧ (star r * (k * r)).imI = k.imI := by
    constructor <;> simp [hj, hk]
    · linear_combination k.re * h
    · linear_combination k.imI * h
  rw [e]
  exact key _ _ (Real.cos_sq_add_sin_sq _) rfl rfl

/-- The sum of two unit vectors with nearly the same direction. -/
theorem two_lt_norm_imQuat_add {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : 9 / 10 ≤ ⟪u, v⟫) : 2 < ‖imQuat v + imQuat u‖ ^ 2 := by
  rw [← sub_neg_eq_add, ← imQuat_neg, ← dist_eq_norm, isometry_imQuat.dist_eq, dist_eq_norm,
    sub_neg_eq_add, norm_add_sq_real, hu, hv, real_inner_comm]
  linarith

/-- A continuous function whose real part has no zero has a continuous argument. -/
theorem exists_arg_of_re_ne_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {c : X → ℂ}
    (hc : Continuous c) (h : ∀ x, (c x).re ≠ 0) : ∃ δ : ℂ → ℝ, Continuous (fun x => δ (c x)) ∧
      ∀ x, ∃ r > 0, (c x).re = r * Real.cos (δ (c x)) ∧ (c x).im = r * Real.sin (δ (c x)) := by
  have h1 : (∀ x, 0 < (c x).re) ∨ ∀ x, (c x).re < 0 := by
    by_contra! ⟨⟨a, ha⟩, b, hb⟩
    obtain ⟨x, hx⟩ := mem_range_of_exists_le_of_exists_ge (Complex.continuous_re.comp hc)
      ⟨a, ha⟩ ⟨b, hb⟩
    exact h x hx
  rcases h1 with h1 | h1
  · exact ⟨Complex.arg, continuous_iff_continuousAt.2 fun x =>
      (Complex.continuousAt_arg (.inl (h1 x))).comp hc.continuousAt, fun x => ⟨‖c x‖,
        norm_pos_iff.2 fun h0 => h x (by rw [h0, Complex.zero_re]),
        (Complex.norm_mul_cos_arg _).symm, (Complex.norm_mul_sin_arg _).symm⟩⟩
  · refine ⟨fun z => (-z).arg + Real.pi, (continuous_iff_continuousAt.2 fun x =>
      (Complex.continuousAt_arg (.inl ?_)).comp hc.neg.continuousAt).add_const _, fun x => ⟨‖-c x‖,
        norm_pos_iff.2 fun h0 => h x (by rw [neg_eq_zero.1 h0, Complex.zero_re]), ?_, ?_⟩⟩
    · simpa using h1 x
    · rw [Real.cos_add_pi, mul_neg, Complex.norm_mul_cos_arg, Complex.neg_re, neg_neg]
    · rw [Real.sin_add_pi, mul_neg, Complex.norm_mul_sin_arg, Complex.neg_im, neg_neg]

namespace LinkCoordinates

variable {p₀ p₁ : Space} {S₀ : LinkCoordinates K₀ p₀} {S₁ : LinkCoordinates K₁ p₁}

variable (S₀ S₁) in
/-- The coordinates of the two tori correspond to each other. -/
theorem exists_coordinateMap (hK : ∀ s, φ (K₀ 0 s) = K₁ 0 s)
    (hφ : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) :
    ∃ g : (Fin 3 → ℝ) → Fin 3 → ℝ, Continuous g ∧ (∀ v n, g (v + turns n) = g v + turns n) ∧
      ∀ x q v, x ∈ conormalCone K₁ → (adPair q).1 = imQuat (direction x) →
        S₁.HasCoordinates x q v → S₀.HasCoordinates (cotangentLift φ.symm x) q (g v) := by
  obtain ⟨h, hh, hh1, hh2, hN⟩ := S₀.isSeifertNormal.exists_angleMap S₁.isSeifertNormal hK hφ
  let k : ℝ × ℝ → ℍ[ℝ] := fun a => star (S₀.frame (a.1, a.2 + h a) : ℍ[ℝ]) * S₁.frame a
  have hk : Continuous k := (continuous_subtype_val.comp (S₀.isTorusFrame.continuous.comp
    (by fun_prop))).star.mul (continuous_subtype_val.comp S₁.isTorusFrame.continuous)
  have hk0 : ∀ a, (k a).re ≠ 0 := fun a => by
    have h1 : ‖(torusPoint K₁ S₁.normal a.1 a.2).2‖ = 1 :=
      norm_tangent (isUnitPair_unitTangent S₁.isSeifertNormal a.1) _
    have h2 : ‖(torusPoint K₀ S₀.normal a.1 (a.2 + h a)).2‖ = 1 :=
      norm_tangent (isUnitPair_unitTangent S₀.isSeifertNormal a.1) _
    have h3 := le_inner_direction_cotangentLift hφ (x := torusPoint K₁ S₁.normal a.1 a.2)
      (norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero))
    rw [direction, h1, inv_one, one_smul, show direction _ = _ from congrArg Prod.snd (hN a)] at h3
    refine re_star_mul_ne_zero ?_ ?_
    · rw [S₀.isTorusFrame.adPair_eq, S₁.isTorusFrame.adPair_eq]
      exact two_lt_norm_imQuat_add h2 h1 (real_inner_comm (F := Space) _ _ ▸ h3)
    · rw [S₀.isTorusFrame.adPair_eq, S₁.isTorusFrame.adPair_eq]
      exact two_lt_norm_imQuat_add (isUnitPair_unitTangent S₀.isSeifertNormal a.1).1
        (isUnitPair_unitTangent S₁.isSeifertNormal a.1).1 (le_inner_unitTangent hK hφ a.1)
  have hk1 : ∀ a : ℝ × ℝ, k (a.1 + 2 * Real.pi, a.2) = k a := fun a => by
    have h1 := S₀.isTorusFrame.add_left (a.1, a.2 + h a)
    have h2 := S₁.isTorusFrame.add_left a
    simp only [k, hh1, h2] at h1 ⊢
    rw [h1]
    show star (-(_ : ℍ[ℝ])) * -(_ : ℍ[ℝ]) = _
    rw [star_neg, neg_mul_neg]
  have hk2 : ∀ a : ℝ × ℝ, k (a.1, a.2 + 2 * Real.pi) = k a := fun a => by
    have h1 := S₀.isTorusFrame.add_right (a.1, a.2 + h a)
    have h2 := S₁.isTorusFrame.add_right a
    simp only [k, hh2, h2, add_right_comm] at h1 ⊢
    rw [h1]
    show star (-(_ : ℍ[ℝ])) * -(_ : ℍ[ℝ]) = _
    rw [star_neg, neg_mul_neg]
  obtain ⟨δ, hδ, hδk⟩ := exists_arg_of_re_ne_zero
    (c := fun a => (⟨(k a).re, (k a).imI⟩ : ℂ)) (Complex.equivRealProdCLM.symm.continuous.comp
      ((Quaternion.continuous_re.comp hk).prodMk (Quaternion.continuous_imI.comp hk))) hk0
  let D : ℝ × ℝ → ℝ := fun a => δ ⟨(k a).re, (k a).imI⟩
  have hp : ∀ {f : ℝ × ℝ → ℝ}, (∀ a : ℝ × ℝ, f (a.1 + 2 * Real.pi, a.2) = f a) →
      (∀ a : ℝ × ℝ, f (a.1, a.2 + 2 * Real.pi) = f a) → ∀ (v : Fin 3 → ℝ) n,
        f ((v + turns n) 0, (v + turns n) 1) = f (v 0, v 1) := fun {f} h1 h2 v n => by
    have h3 := Function.Periodic.int_mul (f := fun s => f (s, (v + turns n) 1)) (c := 2 * Real.pi)
      (fun s => h1 (s, _)) (n 0) (v 0)
    have h4 := Function.Periodic.int_mul (f := fun t => f (v 0, t)) (c := 2 * Real.pi)
      (fun t => h2 (v 0, t)) (n 1) (v 1)
    rw [mul_comm] at h3 h4
    exact h3.trans h4
  refine ⟨fun v => ![v 0, v 1 + h (v 0, v 1), v 2 + D (v 0, v 1) - h (v 0, v 1) / 2], ?_,
    fun v n => ?_, fun x q v hx hq hv => ?_⟩
  · refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_apply 0
    · exact (continuous_apply 1).add (hh.comp (by fun_prop))
    · exact ((continuous_apply 2).add (hδ.comp (by fun_prop))).sub
        ((hh.comp (by fun_prop)).div_const 2)
  · simp only [hp hh1 hh2, hp (f := D) (fun a => by simp only [D, hk1])
      fun a => by simp only [D, hk2]]
    funext j
    fin_cases j <;> simp <;> ring
  · have hx1 : x.1 ≠ p₁ := fun h1 => by
      obtain ⟨-, s, hs, -⟩ := hx
      exact S₁.ne s (hs.trans h1)
    have hq0 := adPair_ne_neg q
    rw [hasCoordinates_iff hx1 (hq ▸ hq0), ← hq, ← (eq_nearestFrame_iff hq0).2 (by
      rw [star_mul_sphere]
      simp)] at hv
    obtain ⟨hv, rfl⟩ := hv
    refine .inr ⟨?_, ?_⟩
    · refine (hN (v 0, v 1)).symm.trans ?_
      rw [← unitCovector_cotangentLift hx.1, ← hv]
    · refine (isNearest_iff (T := S₀.frame (v 0, v 1 + h (v 0, v 1)) *
        halfTurn (v 0 + v 1 + 2 * v 2)) (t := D (v 0, v 1)) ?_).2 ?_
      · rw [mul_assoc, ← halfTurn_add, frameAt]
        congr 2
        simp
        ring
      · obtain ⟨h1, h2⟩ := star_mul_halfTurn (S₀.frame (v 0, v 1 + h (v 0, v 1)))
          (S₁.frame (v 0, v 1)) (v 0 + v 1 + 2 * v 2)
        rw [frameAt, h1, h2]
        exact hδk (v 0, v 1)

end LinkCoordinates

end KnotContact

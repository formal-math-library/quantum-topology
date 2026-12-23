/-
Pairs of unit quaternions up to conjugation.
-/
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion

/-!
# Pairs of unit quaternions

Two unit quaternions commute exactly when the spherical triangle formed by their real parts and
the real part of their product degenerates, and two pairs which do not commute are conjugate by
a unit quaternion as soon as these three real parts agree.

## Main results

* `Quaternion.commute_iff_triangle_eq`: commuting is equality in the triangle inequality.
* `Quaternion.exists_conj_pair`: the three real parts determine a pair up to conjugation.
* `Quaternion.eq_coe_re_of_commute`: the centraliser of a pair which does not commute is real.
-/

open Quaternion Real

noncomputable section

namespace Quaternion

/-- The square of the cross product of the imaginary parts, by the three real parts. -/
theorem triangle_defect (X Y : ℍ[ℝ]) (hX : normSq X = 1) (hY : normSq Y = 1) :
    1 + 2 * X.re * Y.re * (X * Y).re - X.re ^ 2 - Y.re ^ 2 - (X * Y).re ^ 2 =
      (X.imJ * Y.imK - X.imK * Y.imJ) ^ 2 + (X.imK * Y.imI - X.imI * Y.imK) ^ 2 +
        (X.imI * Y.imJ - X.imJ * Y.imI) ^ 2 := by
  rw [normSq_def'] at hX hY
  simp only [re_mul]
  linear_combination
    (-(Y.imI ^ 2 + Y.imJ ^ 2 + Y.imK ^ 2)) * hX + (-(1 - X.re ^ 2)) * hY

/-- Two unit quaternions commute exactly when their spherical triangle degenerates. -/
theorem commute_iff_triangle_eq {X Y : ℍ[ℝ]} (hX : normSq X = 1) (hY : normSq Y = 1) :
    Commute X Y ↔
      X.re ^ 2 + Y.re ^ 2 + (X * Y).re ^ 2 = 1 + 2 * X.re * Y.re * (X * Y).re := by
  have h := triangle_defect X Y hX hY
  constructor
  · intro hc
    have h1 := congrArg (·.imI) hc.eq
    have h2 := congrArg (·.imJ) hc.eq
    have h3 := congrArg (·.imK) hc.eq
    simp only [imI_mul, imJ_mul, imK_mul] at h1 h2 h3
    nlinarith
  · intro he
    have h1 : X.imJ * Y.imK - X.imK * Y.imJ = 0 := by nlinarith
    have h2 : X.imK * Y.imI - X.imI * Y.imK = 0 := by nlinarith
    have h3 : X.imI * Y.imJ - X.imJ * Y.imI = 0 := by nlinarith
    apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul]
    · ring
    · linear_combination 2 * h1
    · linear_combination 2 * h2
    · linear_combination 2 * h3

/-- The triangle inequality holds for any two unit quaternions. -/
theorem triangle_le {X Y : ℍ[ℝ]} (hX : normSq X = 1) (hY : normSq Y = 1) :
    X.re ^ 2 + Y.re ^ 2 + (X * Y).re ^ 2 ≤ 1 + 2 * X.re * Y.re * (X * Y).re := by
  have := triangle_defect X Y hX hY
  nlinarith

/-- The centraliser of two quaternions which do not commute consists of real quaternions. -/
theorem eq_coe_re_of_commute {H X Y : ℍ[ℝ]} (hXY : ¬ Commute X Y) (hX : Commute H X)
    (hY : Commute H Y) : H = (H.re : ℍ[ℝ]) := by
  have key : ∀ Z : ℍ[ℝ], Commute H Z → H.imJ * Z.imK = H.imK * Z.imJ ∧
      H.imK * Z.imI = H.imI * Z.imK ∧ H.imI * Z.imJ = H.imJ * Z.imI := by
    intro Z hZ
    have h1 := congrArg (·.imI) hZ.eq
    have h2 := congrArg (·.imJ) hZ.eq
    have h3 := congrArg (·.imK) hZ.eq
    simp only [imI_mul, imJ_mul, imK_mul] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a1, a2, a3⟩ := key X hX
  obtain ⟨b1, b2, b3⟩ := key Y hY
  by_contra hH
  have hne : H.imI ≠ 0 ∨ H.imJ ≠ 0 ∨ H.imK ≠ 0 := by
    by_contra! h
    apply hH
    apply Quaternion.ext <;> simp [h.1, h.2.1, h.2.2]
  apply hXY
  apply Quaternion.ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul]
  · ring
  all_goals
    rcases hne with h | h | h <;> apply mul_left_cancel₀ h <;> grobner

/-- A pure quaternion squares to minus its squared norm. -/
private theorem mul_self_of_re_eq_zero {x : ℍ[ℝ]} (hx : x.re = 0) :
    x * x = -((normSq x : ℝ) : ℍ[ℝ]) := by
  have h : normSq x = x.imI * x.imI + x.imJ * x.imJ + x.imK * x.imK := by
    rw [normSq_def', hx]; ring
  apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, h, hx] <;> ring

/-- A non-zero quaternion `g` with `g x = x' g` for two pure quaternions of equal norm; it
commutes with a pure quaternion which anticommutes with both. -/
private theorem exists_intertwine {x x' z : ℍ[ℝ]} (hx : x.re = 0) (hx' : x'.re = 0)
    (hn : normSq x' = normSq x) (hz : z ≠ 0) (hxz : x * z = -(z * x)) :
    ∃ g : ℍ[ℝ], g ≠ 0 ∧ g * x = x' * g ∧ (x' * z = -(z * x') → g * z = z * g) := by
  have hsx : x * x = -((normSq x : ℝ) : ℍ[ℝ]) := mul_self_of_re_eq_zero hx
  have hsx' : x' * x' = -((normSq x : ℝ) : ℍ[ℝ]) := by rw [mul_self_of_re_eq_zero hx', hn]
  by_cases hg : ((normSq x : ℝ) : ℍ[ℝ]) - x' * x = 0
  · refine ⟨z, hz, ?_, fun _ => rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have : x' = 0 := normSq_eq_zero.1 (by rw [hn, map_zero])
      simp [this]
    · have h : (x' + x) * x = 0 := by
        rw [add_mul, hsx, ← sub_eq_add_neg, ← neg_sub, hg, neg_zero]
      have : x' = -x := eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 h).resolve_right hx0)
      rw [this, neg_mul, hxz, neg_neg]
  · refine ⟨_, hg, ?_, fun hx'z => ?_⟩
    · have hc := coe_commutes (normSq x) x'
      rw [sub_mul, mul_sub, mul_assoc, hsx, ← mul_assoc x' x', hsx', mul_neg, neg_mul,
        sub_neg_eq_add, sub_neg_eq_add, ← hc, add_comm]
    · rw [sub_mul, mul_sub, mul_assoc, hxz, mul_neg, ← mul_assoc x', hx'z, neg_mul, neg_neg,
        mul_assoc, coe_commutes]

/-- Two pairs of unit quaternions which do not commute, with the same real parts and the same
real part of the product, are conjugate by a unit quaternion. -/
theorem exists_conj_pair {X Y X' Y' : ℍ[ℝ]} (hX : normSq X = 1) (hY : normSq Y = 1)
    (hX' : normSq X' = 1) (hY' : normSq Y' = 1) (hXY : ¬ Commute X Y)
    (ha : X'.re = X.re) (hb : Y'.re = Y.re) (hc : (X' * Y').re = (X * Y).re) :
    ∃ g : ℍ[ℝ], normSq g = 1 ∧ g * X * star g = X' ∧ g * Y * star g = Y' := by
  suffices H : ∃ g : ℍ[ℝ], g ≠ 0 ∧ g * X = X' * g ∧ g * Y = Y' * g by
    obtain ⟨g, hg, h1, h2⟩ := H
    have hpos : 0 < normSq g := lt_of_le_of_ne normSq_nonneg (Ne.symm (normSq_ne_zero.2 hg))
    set s := (√(normSq g))⁻¹
    have hs : normSq (s • g) = 1 := by
      rw [normSq_smul, inv_pow, sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    refine ⟨s • g, hs, ?_, ?_⟩
    · rw [smul_mul_assoc s g X, h1, ← mul_smul_comm, mul_assoc, Quaternion.self_mul_star, hs,
        coe_one, mul_one]
    · rw [smul_mul_assoc s g Y, h2, ← mul_smul_comm, mul_assoc, Quaternion.self_mul_star, hs,
        coe_one, mul_one]
  -- first match the imaginary parts of `X` and `X'`
  have him : normSq X'.im = normSq X.im := by
    rw [normSq_def'] at hX hX'
    simp [normSq_def']
    rw [ha] at hX'
    linarith
  obtain ⟨u, v, w, hu, hperp⟩ := exists_unit_orthogonal X.imI X.imJ X.imK
  obtain ⟨z, z0, z1, z2, z3⟩ : ∃ z : ℍ[ℝ], z.re = 0 ∧ z.imI = u ∧ z.imJ = v ∧ z.imK = w :=
    ⟨⟨0, u, v, w⟩, rfl, rfl, rfl, rfl⟩
  have hz : z ≠ 0 := by
    rintro rfl
    simp at z1 z2 z3
    simp [← z1, ← z2, ← z3] at hu
  have hxz : X.im * z = -(z * X.im) := by
    apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, z0, z1, z2, z3] <;>
      linarith
  obtain ⟨g₁, hg₁, h₁, -⟩ := exists_intertwine (re_im X) (re_im X') him hz hxz
  have hX1 : g₁ * X = X' * g₁ := by
    rw [← re_add_im X, ← re_add_im X', mul_add, add_mul, h₁, ha, coe_commutes]
  -- transport `Y` and turn about `X'`
  set Y₁ := g₁ * Y * g₁⁻¹ with hY₁
  have hYg : g₁ * Y = Y₁ * g₁ := by rw [hY₁, inv_mul_cancel_right₀ hg₁]
  have hconj : ∀ Z : ℍ[ℝ], (g₁ * Z * g₁⁻¹).re = Z.re := fun Z => by
    have hn : normSq g₁ ≠ 0 := normSq_ne_zero.2 hg₁
    rw [inv_def, mul_smul_comm, re_smul, smul_eq_mul]
    simp only [re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star]
    field_simp
    rw [normSq_def']
    ring
  have hY₁re : Y₁.re = Y'.re := by rw [hconj, hb]
  have hY₁n : normSq Y₁ = 1 := by
    rw [hY₁, map_mul, map_mul, hY, mul_one, map_inv₀, mul_inv_cancel₀ (normSq_ne_zero.2 hg₁)]
  have hc₁ : (X' * Y₁).re = (X' * Y').re := by
    rw [hc, ← hconj (X * Y), ← mul_assoc g₁, hX1, mul_assoc X', mul_assoc X']
  have hnc : ¬ Commute X' Y₁ := fun h => hXY <| by
    have := h.eq
    apply (commute_iff_triangle_eq hX hY).2
    have h' := (commute_iff_triangle_eq hX' hY₁n).1 h
    rwa [ha, hY₁re, hb, hc₁, hc] at h'
  clear hY₁
  set x := X'.im
  set r := normSq x
  set d := x.imI * Y'.imI + x.imJ * Y'.imJ + x.imK * Y'.imK with hd
  have hd₁ : x.imI * Y₁.imI + x.imJ * Y₁.imJ + x.imK * Y₁.imK = d := by
    simp only [re_mul, hY₁re] at hc₁
    simp only [hd, x, imI_im, imJ_im, imK_im]
    linarith
  have perp : ∀ Z : ℍ[ℝ], x.imI * Z.imI + x.imJ * Z.imJ + x.imK * Z.imK = d →
      (r • Z.im - d • x) * x = -(x * (r • Z.im - d • x)) := by
    intro Z hZ
    have hr : r = x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := by simp [r, x, normSq_def']
    apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, x] <;>
      simp [x] at hZ hr
    · linear_combination (-(2 * r)) * hZ - (2 * d) * hr
    all_goals ring
  have hx0 : x ≠ 0 := fun h => hnc <| by
    have : X' = (X'.re : ℍ[ℝ]) := by rw [← re_add_im X', show X'.im = 0 from h]; simp
    rw [this]
    exact coe_commute _ _
  have hU0 : r • Y₁.im - d • x ≠ 0 := fun h => hnc <| by
    have hr0 : r ≠ 0 := normSq_ne_zero.2 hx0
    have hy : Y₁.im = (r⁻¹ * d) • x := by
      rw [sub_eq_zero] at h
      rw [mul_smul, ← h, inv_smul_smul₀ hr0]
    rw [← re_add_im X', ← re_add_im Y₁, hy]
    exact ((coe_commute _ _).add_left ((coe_commute _ _).symm.add_right
      ((Commute.refl x).smul_right _)))
  have hn : normSq (r • Y'.im - d • x) = normSq (r • Y₁.im - d • x) := by
    rw [normSq_def'] at hY₁n hY'
    rw [hY₁re] at hY₁n
    simp [normSq_def', x] at hd₁ hd ⊢
    linear_combination r ^ 2 * hY' - r ^ 2 * hY₁n + (2 * r * d) * hd₁ + (2 * r * d) * hd
  obtain ⟨g₂, hg₂, h₂, h₂'⟩ := exists_intertwine (z := x) (x := r • Y₁.im - d • x)
    (x' := r • Y'.im - d • x) (by simp [x]) (by simp [x]) hn hx0 (perp Y₁ hd₁)
  have hgx := h₂' (perp Y' hd.symm)
  have hgX : g₂ * X' = X' * g₂ :=
    (show Commute g₂ X' from re_add_im X' ▸ (coe_commute _ _).symm.add_right hgx).eq
  have hgy : g₂ * Y₁.im = Y'.im * g₂ := by
    rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      hgx, sub_left_inj] at h₂
    exact smul_right_injective _ (normSq_ne_zero.2 hx0) h₂
  have hgY : g₂ * Y₁ = Y' * g₂ := by
    rw [← re_add_im Y₁, ← re_add_im Y', mul_add, add_mul, hgy, hY₁re, coe_commutes]
  refine ⟨g₂ * g₁, mul_ne_zero hg₂ hg₁, ?_, ?_⟩
  · rw [mul_assoc, hX1, ← mul_assoc, hgX, mul_assoc]
  · rw [mul_assoc, hYg, ← mul_assoc, hgY, mul_assoc]

end Quaternion

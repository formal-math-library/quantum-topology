/-
The sign of a transverse crossing of a framed Heegaard diagram.
-/
import Canon.Lemmas.Kuperberg.FramedCrossingSign

/-!
# The sign of a transverse crossing

Where two circles of a framed Heegaard diagram cross perpendicularly, in the coordinates of the
frame, the parity of an integer read from their rotations is the sign of the crossing. The same is
true for all transverse crossings, if the integer below the difference of the rotations is taken.

## Main results

* `AdditionalLemmas.SignOrder.crossing_sign_of_lt`: the sign of a crossing from the rotations.
-/

open Set Kuperberg
open scoped Manifold ContDiff Real

namespace AdditionalLemmas.SignOrder

/-- A vector of the plane, minus the part along another one, is perpendicular to it: its angle is a
quarter turn from that of the other vector, on the side of the first one. -/
theorem exists_isAngle_sub {x y x' y' a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x' y' b) {n : ℤ}
    (hn : (n : ℝ) < 2 * (a - b)) (hn' : 2 * (a - b) < n + 1) :
    ∃ κ : ℝ, IsAngle (x - κ * x') (y - κ * y') (b + (n + 1 / 2) / 2) := by
  obtain ⟨r, hr, rfl, rfl⟩ := ha.exists_pos_mul
  obtain ⟨r', hr', rfl, rfl⟩ := hb.exists_pos_mul
  set D := 2 * π * (a - b) with hD
  set B := 2 * π * b with hB
  have hA : 2 * π * a = D + B := by rw [hD, hB]; ring
  have hsin : 0 < (-1) ^ n * Real.sin D := by
    have h1 : Real.sin (D - n * π) = (-1) ^ n * Real.sin D := Real.sin_sub_int_mul_pi D n
    rw [← h1]
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_ <;> rw [hD] <;> nlinarith [Real.pi_pos]
  have hc : Real.cos (2 * π * (b + (n + 1 / 2) / 2)) = -((-1) ^ n * Real.sin B) := by
    rw [show 2 * π * (b + (n + 1 / 2) / 2) = B + π / 2 + n * π by rw [hB]; ring,
      Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, mul_neg]
  have hs : Real.sin (2 * π * (b + (n + 1 / 2) / 2)) = (-1) ^ n * Real.cos B := by
    rw [show 2 * π * (b + (n + 1 / 2) / 2) = B + π / 2 + n * π by rw [hB]; ring,
      Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two]
  have h1 := Real.sin_sq_add_cos_sq B
  refine ⟨r * Real.cos D / r', ?_⟩
  have hx : r * Real.cos (2 * π * a) - r * Real.cos D / r' * (r' * Real.cos B) =
      -(r * Real.sin D * Real.sin B) := by
    rw [hA, Real.cos_add]
    field_simp
    ring
  have hy : r * Real.sin (2 * π * a) - r * Real.cos D / r' * (r' * Real.sin B) =
      r * Real.sin D * Real.cos B := by
    rw [hA, Real.sin_add]
    field_simp
    ring
  rw [IsAngle, hx, hy, hc, hs]
  refine ⟨by ring, ?_⟩
  have h2 : -(r * Real.sin D * Real.sin B) * -((-1) ^ n * Real.sin B) +
      r * Real.sin D * Real.cos B * ((-1) ^ n * Real.cos B) = r * ((-1) ^ n * Real.sin D) := by
    linear_combination r * Real.sin D * (-1) ^ n * h1
  rw [h2]
  exact mul_pos hr hsin

/-- The sign of a crossing from the rotations of its two circles, in coordinates. Let `l` and `u` be
the velocities of the lower and of the upper circle and `N` the normal of the surface, and let
`r₁ l`, `r₂ u`, `w` have positive determinant, where `r₁ ≥ 0`, `ε r₂ ≥ 0` and `w` does not point to
the lower side. If the two velocities have the angles `ϑl` and `ϑu` against the projection of the
first coordinate direction and `2 (ϑl - ϑu)` lies between the integers `n` and `n + 1`, then
`ε = -1` when `n` is even and `ε = 1` when `n` is odd. -/
theorem sign_eq_of_lt {l₀ l₁ l₂ u₀ u₁ u₂ w₀ w₁ w₂ N₀ N₁ N₂ r₁ r₂ ϑl ϑu : ℝ} {ε : ℤˣ} {n : ℤ}
    (hdet : 0 < r₁ * r₂ * (l₀ * u₁ * w₂ - l₀ * w₁ * u₂ - u₀ * l₁ * w₂ + u₀ * w₁ * l₂ +
      w₀ * l₁ * u₂ - w₀ * u₁ * l₂))
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ ((ε : ℤ) : ℝ) * r₂)
    (hl : l₀ * N₀ + l₁ * N₁ + l₂ * N₂ = 0) (hu : u₀ * N₀ + u₁ * N₁ + u₂ * N₂ = 0)
    (hw : 0 ≤ w₀ * N₀ + w₁ * N₁ + w₂ * N₂) (hN : 0 < N₁ ^ 2 + N₂ ^ 2)
    (hal : IsAngle (l₀ * Real.sqrt (N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2)) (l₁ * N₂ - l₂ * N₁) ϑl)
    (hau : IsAngle (u₀ * Real.sqrt (N₀ ^ 2 + N₁ ^ 2 + N₂ ^ 2)) (u₁ * N₂ - u₂ * N₁) ϑu)
    (hn : (n : ℝ) < 2 * (ϑl - ϑu)) (hn' : 2 * (ϑl - ϑu) < n + 1) :
    ε = if Even n then -1 else 1 := by
  obtain ⟨κ, hκ⟩ := exists_isAngle_sub hal hau hn hn'
  refine sign_eq_of_isAngle (l₀ := l₀ - κ * u₀) (l₁ := l₁ - κ * u₁) (l₂ := l₂ - κ * u₂)
    (ϑl := ϑu + (n + 1 / 2) / 2) (hdet.trans_eq ?_) hr₁ hr₂ ?_ hu hw hN ?_ hau ?_
  · ring
  · linear_combination hl - κ * hu
  · convert hκ using 1 <;> ring
  · ring

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The sign of a transverse crossing of a framed diagram.** Let the circles `a` and `b` on the
surface `h = 0` cross with sign `ε` at the point `a (exp (i s)) = b (exp (i u))`, and let `ϑa` and
`ϑb` be angles of their velocities there for the framing `F`. If `2 (ϑa - ϑb)` lies between the
integers `n` and `n + 1`, then `ε = -1` when `n` is even and `ε = 1` when `n` is odd. -/
theorem crossing_sign_of_lt {o : Manifold.Orientation I M}
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    (hF : Manifold.IsFraming o F) {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) {a b : Circle → M}
    (ha : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => a (Circle.exp s))
    (hb : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => b (Circle.exp s)) {s u ϑa ϑb ψ : ℝ} {ε : ℤˣ}
    (hc : Manifold3.IsHeegaardCrossing o {p | h p ≤ 0} {p | 0 ≤ h p} a b (Circle.exp s)
      (Circle.exp u) ε)
    (hϑa : IsAngle
      (frameVelocity F a s 0 * Real.sqrt (∑ i, frameGradient F h (a (Circle.exp s)) i ^ 2))
      (frameVelocity F a s 1 * frameGradient F h (a (Circle.exp s)) 2 -
        frameVelocity F a s 2 * frameGradient F h (a (Circle.exp s)) 1) ϑa)
    (hϑb : IsAngle
      (frameVelocity F b u 0 * Real.sqrt (∑ i, frameGradient F h (b (Circle.exp u)) i ^ 2))
      (frameVelocity F b u 1 * frameGradient F h (b (Circle.exp u)) 2 -
        frameVelocity F b u 2 * frameGradient F h (b (Circle.exp u)) 1) ϑb)
    (hψ : IsAngle (frameGradient F h (a (Circle.exp s)) 1) (frameGradient F h (a (Circle.exp s)) 2)
      ψ) {n : ℤ} (hn : (n : ℝ) < 2 * (ϑa - ϑb)) (hn' : 2 * (ϑa - ϑb) < n + 1) :
    ε = if Even n then -1 else 1 := by
  obtain ⟨-, hae, hbe, har, hbr, χ, hχs, hχi, hχo, hχa, hχb, hχ1, hχ2, hχx, hχy⟩ := hc
  rw [hχb.symm.trans hχa] at hϑb
  have hzero : ∀ {c : Circle → M}, range c ⊆ {p | h p ≤ 0} ∩ {p | 0 ≤ h p} → ∀ z, h (c z) = 0 :=
    fun hc z => le_antisymm (hc (mem_range_self z)).1 (hc (mem_range_self z)).2
  have hhm : ∀ p, MDifferentiableAt I 𝓘(ℝ, ℝ) h p := fun p => (hh p).mdifferentiableAt (by simp)
  have hta := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hhm _)
    ((ha s).mdifferentiableAt (by simp)) (hzero har)
  have htb := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F (hhm _)
    ((hb u).mdifferentiableAt (by simp)) (hzero hbr)
  rw [hχb.symm.trans hχa] at htb
  have hV : ∀ {v : EuclideanSpace ℝ (Fin 3)} {N : Fin 3 → ℝ} {r ϑ : ℝ},
      IsAngle (v 0 * r) (v 1 * N 2 - v 2 * N 1) ϑ → v ≠ 0 := fun {v N r ϑ} h1 h0 => by
    have h2 := h1.2
    rw [h0] at h2
    simp at h2
  obtain ⟨r₁, hr₁, e₁⟩ := exists_smul_frameVelocity F (κ := 1) 0 hχs hχi hae ha hχa (hV hϑa)
    fun x => by
      obtain ⟨θ, h1, h2, h3⟩ := hχx x
      exact ⟨θ, h1, by simpa using h2, by rw [← Manifold3.vec_eq_single_zero]; exact h3⟩
  obtain ⟨r₂, hr₂, e₂⟩ := exists_smul_frameVelocity F (κ := ((ε : ℤ) : ℝ)) 1 hχs hχi hbe hb hχb
    (hV hϑb) fun y => by
      obtain ⟨θ, h1, h2, h3⟩ := hχy y
      exact ⟨θ, h1, h2, by rw [← Manifold3.vec_eq_single_one]; exact h3⟩
  have hw := sum_symm_mfderiv_mul_frameGradient_nonneg F (hhm _)
    ((hχs 0).mdifferentiableAt (by simp)) hχ1 hχ2
  have hdet := det_symm_mfderiv_pos hF (hχo 0)
  obtain ⟨W, hW⟩ : ∃ W : EuclideanSpace ℝ (Fin 3), W =
      (F (χ 0)).symm (mfderiv (𝓡 3) I χ 0 (EuclideanSpace.single 2 (1 : ℝ))) := ⟨_, rfl⟩
  rw [← hW, hχa] at hw
  have hfun : (fun j => (F (χ 0)).symm (mfderiv (𝓡 3) I χ 0
      (EuclideanSpace.single j (1 : ℝ)))) =
      ![r₁ • frameVelocity F a s, r₂ • frameVelocity F b u, W] := by
    funext j
    fin_cases j
    · exact e₁
    · exact e₂
    · exact hW.symm
  rw [hfun, Module.Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul] at hdet
  rw [Fin.sum_univ_three] at hϑa hϑb hta htb hw
  refine sign_eq_of_lt (r₁ := r₁) (r₂ := r₂) ?_ (by simpa using hr₁) hr₂ hta htb hw ?_ hϑa hϑb hn
    hn'
  · linarith
  · obtain ⟨ρ, hρ, h1, h2⟩ := hψ.exists_pos_mul
    rw [h1, h2]
    nlinarith [mul_pos hρ hρ, Real.sin_sq_add_cos_sq (2 * π * ψ)]

end AdditionalLemmas.SignOrder

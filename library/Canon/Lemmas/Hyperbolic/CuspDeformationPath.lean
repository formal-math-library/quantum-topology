/-
The model deformation of a cusp as a family of hyperbolic structures with developing pairs.
-/
import Canon.Hyperbolic.ComplexLength
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Hyperbolic.CuspDeformation
import Canon.Lemmas.Hyperbolic.CuspDeformationTube
import Canon.Lemmas.Hyperbolic.CuspTube

/-!
# The model deformation of a cusp as a family of developing pairs

Let `S` be a complete hyperbolic structure whose group consists of horizontal translations
`(z, t) ↦ (z + c, t)`, such as the model of a rank two cusp. For a complex number `w` the map
`cuspDev w` and the homomorphism `cuspHol hΓ w` of `Canon.Lemmas.Hyperbolic.CuspDeformation` form
a developing pair, in which the translation by `c` has holonomy
`Z ↦ exp (w c) Z + (exp (w c) - 1) / w`.

* `Hyperbolic.DevelopingPair.cuspDeformation hΓ w`: this developing pair; it is the complete one
  for `w = 0`.
* `Hyperbolic.hasAxisLengths_moebius_cuspHolMatrix`: for `w ≠ 0` the holonomies of the
  translations by `a` and `b` preserve the geodesic from `-1 / w` to `∞`, along which they have
  the complex lengths `w a` and `w b`.
* `Hyperbolic.DevelopingPair.cuspCollar hΓ w σ`: the model deformation restricted to the
  complement of a collar of the cusp, the part below the height `1 / |σ|`. It has the holonomy
  of the model deformation, but its end is not developed onto a deleted neighbourhood of a
  geodesic: `Hyperbolic.image_cuspDev_squeeze_ne_thickening_diff`.
* `Hyperbolic.norm_smul_z_mul_t_eq_of_forall_int`: a Möbius transformation that keeps an orbit of
  the holonomy of a translation in a cone about the vertical geodesic over `0` carries the
  geodesic from `-1 / w` to `∞` onto that geodesic.
-/

noncomputable section

namespace Hyperbolic

open Complex ComplexConjugate Matrix Topology

/-! ### The holonomy matrices -/

/-- A shift after an axial map is the action of the matrix of a complex affine map. -/
theorem shift_axial_eq_affineMatrix_smul (u c : ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace.shift c (UpperHalfSpace.axial u p) = affineMatrix u c • p :=
  UpperHalfSpace.ext (by rw [affineMatrix_smul_z]; rfl) (by rw [affineMatrix_smul_t]; rfl)

/-- For `w ≠ 0` the holonomy of the translation by `c` in the model deformation of a cusp is, in
the coordinate that moves the geodesic from `-1 / w` to `∞` to the vertical geodesic from `0` to
`∞`, the axial map of complex length `w c`. -/
theorem moebius_cuspHolMatrix_smul_axial {w : ℂ} (hw : w ≠ 0) (c : ℂ) (p : UpperHalfSpace) :
    moebius (cuspHolMatrix w c) (affineMatrix 0 (-1 / w) • p) =
      affineMatrix 0 (-1 / w) • UpperHalfSpace.axial (w * c) p := by
  have h0 : UpperHalfSpace.axial (w * c) p = affineMatrix (w * c) 0 • p := by
    rw [← shift_axial_eq_affineMatrix_smul]
    exact UpperHalfSpace.ext (by simp [UpperHalfSpace.shift]) rfl
  rw [h0, ← mul_smul, ← cuspHolMatrix_mul_affineMatrix hw, mul_smul]
  rfl

/-- For `w ≠ 0` the holonomies of two translations in the model deformation of a cusp preserve
the geodesic from `-1 / w` to `∞`, along which they have complex lengths `w a` and `w b`. -/
theorem hasAxisLengths_moebius_cuspHolMatrix {w : ℂ} (hw : w ≠ 0) (a b : ℂ) :
    HasAxisLengths (moebius (cuspHolMatrix w a)) (moebius (cuspHolMatrix w b)) (w * a)
      (w * b) :=
  ⟨affineMatrix 0 (-1 / w), fun p =>
    ⟨moebius_cuspHolMatrix_smul_axial hw a p, moebius_cuspHolMatrix_smul_axial hw b p⟩⟩

/-- The holonomy of the translation by `c` in the model deformation of a cusp is trivial only if
`exp (w c) = 1`. -/
theorem exp_eq_one_of_moebius_cuspHolMatrix_eq_one {w c : ℂ}
    (h : moebius (cuspHolMatrix w c) = 1) : Complex.exp (w * c) = 1 := by
  have h1 := congrArg (fun f : UpperHalfSpace ≃ᵢ UpperHalfSpace =>
    (f (UpperHalfSpace.mk 1 1 one_pos)).z - (f (UpperHalfSpace.mk 0 1 one_pos)).z) h
  have e : ∀ p : UpperHalfSpace, moebius (cuspHolMatrix w c) p =
      affineMatrix (w * c) (c * expSlope (w * c)) • p := fun p => rfl
  simp only [e, affineMatrix_smul_z, UpperHalfSpace.mk_z] at h1
  simpa using h1

/-! ### Orbits of the holonomy in a cone about a geodesic -/

/-- The absolute value of the complex coordinate of the image of a point under a matrix of
`SL(2, ℂ)`, in terms of the height of the image. -/
theorem norm_smul_z_mul_t (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    ‖(g • p).z‖ * p.t = ‖(g 0 0 * p.z + g 0 1) * conj (g 1 0 * p.z + g 1 1) +
        g 0 0 * conj (g 1 0) * (p.t : ℂ) ^ 2‖ * (g • p).t := by
  have hD := HalfSpaceAux.den_pos (HalfSpaceAux.det_entries g) p.z p.t_pos
  rw [smul_z_eq, smul_t_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hD.le]
  field_simp

/-- The orbit of a point under the holonomy of the translation by `c` in the model deformation of
a cusp: the complex coordinate. -/
theorem cuspHolMatrix_smul_z_add {w : ℂ} (hw : w ≠ 0) (c : ℂ) (q : UpperHalfSpace) :
    (cuspHolMatrix w c • q).z + 1 / w = Complex.exp (w * c) * (q.z + 1 / w) := by
  rw [cuspHolMatrix, affineMatrix_smul_z]
  have h := mul_expSlope (w * c)
  field_simp
  linear_combination h

/-- The orbit of a point under the holonomy of the translation by `c` in the model deformation of
a cusp: the height. -/
theorem cuspHolMatrix_smul_t (w c : ℂ) (q : UpperHalfSpace) :
    (cuspHolMatrix w c • q).t = ‖Complex.exp (w * c)‖ * q.t := by
  rw [cuspHolMatrix, affineMatrix_smul_t, Complex.norm_exp]


/-- Two estimates for the numerator `(α V + B) conj (γ V + D) + α conj γ s²`. -/
theorem norm_numerator_estimates (α B γ D V : ℂ) (s : ℝ) :
    ‖α * conj γ‖ * (‖V‖ ^ 2 + s ^ 2) ≤
        ‖(α * V + B) * conj (γ * V + D) + α * conj γ * (s : ℂ) ^ 2‖ +
          ‖V‖ * (‖α‖ * ‖D‖ + ‖B‖ * ‖γ‖) + ‖B‖ * ‖D‖ ∧
      ‖B‖ * ‖D‖ ≤ ‖(α * V + B) * conj (γ * V + D) + α * conj γ * (s : ℂ) ^ 2‖ +
          ‖α * conj γ‖ * (‖V‖ ^ 2 + s ^ 2) + ‖V‖ * (‖α‖ * ‖D‖ + ‖B‖ * ‖γ‖) := by
  set T1 : ℂ := α * conj γ * ((‖V‖ ^ 2 + s ^ 2 : ℝ) : ℂ) with hT1
  set T2 : ℂ := α * V * conj D + B * conj γ * conj V with hT2
  set T3 : ℂ := B * conj D with hT3
  have hVV : V * conj V = (‖V‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hsum : (α * V + B) * conj (γ * V + D) + α * conj γ * (s : ℂ) ^ 2 = T1 + T2 + T3 := by
    rw [hT1, hT2, hT3, map_add, map_mul]
    push_cast
    rw [← hVV]
    ring
  have h1 : ‖T1‖ = ‖α * conj γ‖ * (‖V‖ ^ 2 + s ^ 2) := by
    rw [hT1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ‖T2‖ ≤ ‖V‖ * (‖α‖ * ‖D‖ + ‖B‖ * ‖γ‖) := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj,
      RCLike.norm_conj]
    ring
  have h3 : ‖T3‖ = ‖B‖ * ‖D‖ := by
    rw [hT3, norm_mul, RCLike.norm_conj]
  rw [hsum, ← h1, ← h3]
  constructor
  · have e : T1 = (T1 + T2 + T3) - T2 - T3 := by ring
    calc ‖T1‖ = ‖(T1 + T2 + T3) - T2 - T3‖ := by rw [← e]
      _ ≤ ‖T1 + T2 + T3‖ + ‖T2‖ + ‖T3‖ := (norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith
  · have e : T3 = (T1 + T2 + T3) - T1 - T2 := by ring
    calc ‖T3‖ = ‖(T1 + T2 + T3) - T1 - T2‖ := by rw [← e]
      _ ≤ ‖T1 + T2 + T3‖ + ‖T1‖ + ‖T2‖ := (norm_sub_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ _ := by linarith

/-- Multiples of a nonzero real number are unbounded above. -/
theorem exists_int_le_mul {ρ : ℝ} (hρ : ρ ≠ 0) (x : ℝ) : ∃ n : ℤ, x ≤ n * ρ := by
  rcases lt_or_gt_of_ne hρ with h | h
  · refine ⟨⌊x / ρ⌋, ?_⟩
    have h1 : (⌊x / ρ⌋ : ℝ) ≤ x / ρ := Int.floor_le _
    have h2 := mul_le_mul_of_nonpos_right h1 h.le
    rwa [div_mul_cancel₀ _ hρ] at h2
  · refine ⟨⌈x / ρ⌉, ?_⟩
    have h1 : x / ρ ≤ (⌈x / ρ⌉ : ℝ) := Int.le_ceil _
    have h2 := mul_le_mul_of_nonneg_right h1 h.le
    rwa [div_mul_cancel₀ _ hρ] at h2

/-- Powers of `exp ρ`, `ρ ≠ 0`, with integer exponents are arbitrarily large. -/
theorem exists_int_le_exp_mul {ρ : ℝ} (hρ : ρ ≠ 0) (L : ℝ) :
    ∃ n : ℤ, L ≤ Real.exp (n * ρ) ∧ 1 ≤ Real.exp (n * ρ) := by
  obtain ⟨n, hn⟩ := exists_int_le_mul hρ (max L 0)
  have h1 := Real.add_one_le_exp ((n : ℝ) * ρ)
  have h2 := le_max_left L 0
  have h3 := le_max_right L 0
  exact ⟨n, by linarith, by linarith⟩

/-- Powers of `exp ρ`, `ρ ≠ 0`, with integer exponents are arbitrarily small. -/
theorem exists_int_exp_mul_le {ρ : ℝ} (hρ : ρ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℤ, Real.exp (n * ρ) ≤ ε ∧ Real.exp (n * ρ) ≤ 1 := by
  obtain ⟨n, hn, hn1⟩ := exists_int_le_exp_mul hρ (1 / ε)
  refine ⟨-n, ?_, ?_⟩
  · rw [Int.cast_neg, neg_mul, Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) hε]
    simpa using hn
  · rw [Int.cast_neg, neg_mul, Real.exp_neg]
    exact inv_le_one_of_one_le₀ hn1

/-- The entries of a matrix of `SL(2, ℂ)` that keeps the orbit of a point under the holonomy of a
translation in a cone about the vertical geodesic over `0`. -/
theorem norm_numerator_eq_of_forall_int {α β γ δ w c : ℂ} (hdet : α * δ - β * γ = 1)
    (hc : (w * c).re ≠ 0) (Z : ℂ) {T : ℝ} (hT : 0 < T) {K : ℝ}
    (hK : ∀ n : ℤ,
      ‖(α * (Complex.exp (w * (n * c)) * (Z + 1 / w) - 1 / w) + β) *
          conj (γ * (Complex.exp (w * (n * c)) * (Z + 1 / w) - 1 / w) + δ) +
        α * conj γ * ((‖Complex.exp (w * (n * c))‖ * T : ℝ) : ℂ) ^ 2‖ <
        K * (‖Complex.exp (w * (n * c))‖ * T)) (z : ℂ) (t : ℝ) :
    ‖(α * z + β) * conj (γ * z + δ) + α * conj γ * (t : ℂ) ^ 2‖ = ‖z + 1 / w‖ := by
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = β - α / w := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = δ - γ / w := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℂ, U = Z + 1 / w := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (w * c).re := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖α * conj γ‖ := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ‖U‖ ^ 2 + T ^ 2 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = ‖U‖ * (‖α‖ * ‖D‖ + ‖B‖ * ‖γ‖) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ‖B‖ * ‖D‖ := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; positivity
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hρ0 : ρ ≠ 0 := by rw [hρ]; exact hc
  have key : ∀ n : ℤ, A * (Real.exp (n * ρ) ^ 2 * E) <
        K * (Real.exp (n * ρ) * T) + Real.exp (n * ρ) * F + G ∧
      G < K * (Real.exp (n * ρ) * T) + A * (Real.exp (n * ρ) ^ 2 * E) +
        Real.exp (n * ρ) * F := by
    intro n
    have hm : ‖Complex.exp (w * (n * c))‖ = Real.exp (n * ρ) := by
      rw [Complex.norm_exp, hρ]
      congr 1
      have : w * ((n : ℂ) * c) = ((n : ℝ) : ℂ) * (w * c) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    have h1 := hK n
    rw [hm, ← hU] at h1
    have e1 : α * (Complex.exp (w * (n * c)) * U - 1 / w) + β =
        α * (Complex.exp (w * (n * c)) * U) + B := by rw [hB]; ring
    have e2 : γ * (Complex.exp (w * (n * c)) * U - 1 / w) + δ =
        γ * (Complex.exp (w * (n * c)) * U) + D := by rw [hD]; ring
    rw [e1, e2] at h1
    obtain ⟨h2, h3⟩ := norm_numerator_estimates α B γ D (Complex.exp (w * (n * c)) * U)
      (Real.exp (n * ρ) * T)
    have hV : ‖Complex.exp (w * (n * c)) * U‖ = Real.exp (n * ρ) * ‖U‖ := by rw [norm_mul, hm]
    rw [hV, ← hA, ← hG] at h2 h3
    have e3 : (Real.exp (n * ρ) * ‖U‖) ^ 2 + (Real.exp (n * ρ) * T) ^ 2 =
        Real.exp (n * ρ) ^ 2 * E := by rw [hE]; ring
    have e4 : Real.exp (n * ρ) * ‖U‖ * (‖α‖ * ‖D‖ + ‖B‖ * ‖γ‖) = Real.exp (n * ρ) * F := by
      rw [hF]; ring
    rw [e3, e4] at h2 h3
    exact ⟨by linarith, by linarith⟩
  -- the first coefficient vanishes
  have hA' : A = 0 := by
    by_contra hne
    have hApos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hne)
    obtain ⟨n, hn, hn1⟩ := exists_int_le_exp_mul hρ0 ((|K| * T + F + G) / (A * E) + 1)
    have h1 := (key n).1
    have hAE : 0 < A * E := mul_pos hApos hE0
    have h2 : |K| * T + F + G < A * E * Real.exp (n * ρ) := by
      have h3 : (|K| * T + F + G) / (A * E) < Real.exp (n * ρ) := by linarith
      rwa [div_lt_iff₀' hAE] at h3
    have h4 : K ≤ |K| := le_abs_self K
    have hm0 : 0 < Real.exp (n * ρ) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left hn1 hG0, mul_le_mul_of_nonneg_right h4
      (mul_pos hm0 hT).le, mul_lt_mul_of_pos_left h2 hm0]
  -- the last coefficient vanishes
  have hG' : G = 0 := by
    by_contra hne
    have hGpos : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hne)
    have hden : 0 < |K| * T + F + 1 := by positivity
    obtain ⟨n, hn, hn1⟩ := exists_int_exp_mul_le hρ0 (div_pos hGpos hden)
    have h1 := (key n).2
    rw [hA', zero_mul, add_zero] at h1
    have h2 : Real.exp (n * ρ) * (|K| * T + F + 1) ≤ G := by
      rwa [le_div_iff₀ hden] at hn
    have h4 : K ≤ |K| := le_abs_self K
    have hm0 : 0 < Real.exp (n * ρ) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_right h4 (mul_pos hm0 hT).le]
  have hαγ : α = 0 ∨ γ = 0 := by
    rw [hA'] at hA
    have := norm_eq_zero.1 hA.symm
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr ((map_eq_zero _).1 h)
  have hBD : B = 0 ∨ D = 0 := by
    rw [hG'] at hG
    rcases mul_eq_zero.1 hG.symm with h | h
    · exact Or.inl (norm_eq_zero.1 h)
    · exact Or.inr (norm_eq_zero.1 h)
  rcases hαγ with h0 | h0
  · -- `α = 0`
    subst h0
    have hβγ : β * γ = -1 := by linear_combination -hdet
    have hB0 : B ≠ 0 := by
      rw [hB, zero_div, sub_zero]
      rintro rfl
      simp at hβγ
    have hD0 : D = 0 := hBD.resolve_left hB0
    have hδ : δ = γ / w := by rw [hD] at hD0; exact sub_eq_zero.1 hD0
    have e : (0 * z + β) * conj (γ * z + δ) + 0 * conj γ * (t : ℂ) ^ 2 =
        β * conj γ * conj (z + 1 / w) := by
      have e' : γ * z + γ / w = γ * (z + 1 / w) := by ring
      rw [hδ, e', map_mul]
      ring
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, ← norm_mul, hβγ, norm_neg,
      norm_one, one_mul]
  · -- `γ = 0`
    subst h0
    have hαδ : α * δ = 1 := by linear_combination hdet
    have hD0 : D ≠ 0 := by
      rw [hD, zero_div, sub_zero]
      rintro rfl
      simp at hαδ
    have hB0 : B = 0 := hBD.resolve_right hD0
    have hβ : β = α / w := by rw [hB] at hB0; exact sub_eq_zero.1 hB0
    have e : (α * z + β) * conj (0 * z + δ) + α * conj 0 * (t : ℂ) ^ 2 =
        α * conj δ * (z + 1 / w) := by
      rw [hβ, map_zero, zero_mul, zero_add]
      ring
    rw [e, norm_mul, norm_mul, RCLike.norm_conj, ← norm_mul, hαδ, norm_one, one_mul]


/-- If the images under a matrix `h` of `SL(2, ℂ)` of the orbit of a point under the holonomy of
the translation by `c`, where `re (w c) ≠ 0`, lie in a cone `|z| < K t` about the vertical
geodesic over `0`, then `h` carries the geodesic from `-1 / w` to `∞` onto the vertical geodesic
over `0`: the ratio `|z| / t` of `h • p` is the ratio `|z + 1 / w| / t` of `p`. -/
theorem norm_smul_z_mul_t_eq_of_forall_int {w c : ℂ} (hw : w ≠ 0) (hc : (w * c).re ≠ 0)
    (h : SpecialLinearGroup (Fin 2) ℂ) (q : UpperHalfSpace) {K : ℝ}
    (hK : ∀ n : ℤ, ‖(h • cuspHolMatrix w (n * c) • q).z‖ <
      K * (h • cuspHolMatrix w (n * c) • q).t) (p : UpperHalfSpace) :
    ‖(h • p).z‖ * p.t = ‖p.z + 1 / w‖ * (h • p).t := by
  rw [norm_smul_z_mul_t]
  congr 1
  refine norm_numerator_eq_of_forall_int (HalfSpaceAux.det_entries h) hc q.z q.t_pos (K := K)
    (fun n => ?_) p.z p.t
  have h1 := norm_smul_z_mul_t h (cuspHolMatrix w (n * c) • q)
  have h2 := hK n
  have hz : (cuspHolMatrix w (n * c) • q).z =
      Complex.exp (w * (n * c)) * (q.z + 1 / w) - 1 / w :=
    eq_sub_of_add_eq (cuspHolMatrix_smul_z_add hw _ q)
  have ht : (cuspHolMatrix w (n * c) • q).t = ‖Complex.exp (w * (n * c))‖ * q.t :=
    cuspHolMatrix_smul_t w _ q
  rw [hz, ht] at h1
  have hpos := (h • cuspHolMatrix w (n * c) • q).t_pos
  have hm : 0 < ‖Complex.exp (w * (n * c))‖ * q.t :=
    mul_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) q.t_pos
  refine lt_of_mul_lt_mul_right ?_ hpos.le
  rw [← h1]
  calc ‖(h • cuspHolMatrix w (n * c) • q).z‖ * (‖Complex.exp (w * (n * c))‖ * q.t)
      < K * (h • cuspHolMatrix w (n * c) • q).t * (‖Complex.exp (w * (n * c))‖ * q.t) :=
        mul_lt_mul_of_pos_right h2 hm
    _ = _ := by ring

/-! ### Squeezing the upper half-space below a horosphere -/

/-- The map `(z, t) ↦ (z, t / (1 + |σ| t))`, which squeezes the upper half-space onto the part
below the height `1 / |σ|`; for `σ = 0` it is the identity. -/
def UpperHalfSpace.squeeze (σ : ℝ) (p : UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk p.z (p.t / (1 + |σ| * p.t))
    (div_pos p.t_pos (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (abs_nonneg σ) p.t_pos.le)))

/-- For `σ = 0` the squeezing map is the identity. -/
theorem UpperHalfSpace.squeeze_zero (p : UpperHalfSpace) : UpperHalfSpace.squeeze 0 p = p :=
  UpperHalfSpace.ext rfl (by simp [UpperHalfSpace.squeeze])

/-- The image of the squeezing map lies below the height `1 / |σ|`. -/
theorem UpperHalfSpace.abs_mul_squeeze_t_lt (σ : ℝ) (p : UpperHalfSpace) :
    |σ| * (UpperHalfSpace.squeeze σ p).t < 1 := by
  have h1 : 0 < 1 + |σ| * p.t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg (abs_nonneg σ) p.t_pos.le)
  show |σ| * (p.t / (1 + |σ| * p.t)) < 1
  rw [← mul_div_assoc, div_lt_one h1]
  linarith

/-- The squeezing map commutes with horizontal translations. -/
theorem UpperHalfSpace.squeeze_mk_add (σ : ℝ) (c : ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace.squeeze σ (UpperHalfSpace.mk (p.z + c) p.t p.t_pos) =
      UpperHalfSpace.mk ((UpperHalfSpace.squeeze σ p).z + c) (UpperHalfSpace.squeeze σ p).t
        (UpperHalfSpace.squeeze σ p).t_pos :=
  UpperHalfSpace.ext rfl rfl

/-- The squeezing map depends continuously on the parameter and the point. -/
theorem UpperHalfSpace.continuous_uncurry_squeeze :
    Continuous fun q : ℝ × UpperHalfSpace => UpperHalfSpace.squeeze q.1 q.2 := by
  have hz : Continuous fun q : ℝ × UpperHalfSpace => q.2.z :=
    (continuous_fst.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  have ht : Continuous fun q : ℝ × UpperHalfSpace => q.2.t :=
    (continuous_snd.comp UpperHalfSpace.continuous_coords).comp continuous_snd
  rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
  refine Continuous.prodMk hz ?_
  show Continuous fun q : ℝ × UpperHalfSpace => q.2.t / (1 + |q.1| * q.2.t)
  exact ht.div (continuous_const.add ((continuous_abs.comp continuous_fst).mul ht)) fun q =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (abs_nonneg q.1) q.2.t_pos.le)).ne'

/-- The squeezing map is a local homeomorphism: it is the translation `(z, t) ↦ (z, t + |σ|)`
conjugated by the inversion `(z, t) ↦ (z, 1 / t)` of the heights. -/
theorem UpperHalfSpace.isLocalHomeomorph_squeeze (σ : ℝ) :
    IsLocalHomeomorph (UpperHalfSpace.squeeze σ) := by
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hJ : Continuous fun p : UpperHalfSpace =>
      UpperHalfSpace.mk p.z p.t⁻¹ (inv_pos.2 p.t_pos) := by
    rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
    exact Continuous.prodMk hz (ht.inv₀ fun p => p.t_pos.ne')
  let J : UpperHalfSpace ≃ₜ UpperHalfSpace :=
    { toFun := fun p => UpperHalfSpace.mk p.z p.t⁻¹ (inv_pos.2 p.t_pos)
      invFun := fun p => UpperHalfSpace.mk p.z p.t⁻¹ (inv_pos.2 p.t_pos)
      left_inv := fun p => UpperHalfSpace.ext rfl (inv_inv _)
      right_inv := fun p => UpperHalfSpace.ext rfl (inv_inv _)
      continuous_toFun := hJ
      continuous_invFun := hJ }
  let R : UpperHalfSpace → UpperHalfSpace := fun p =>
    UpperHalfSpace.mk p.z (p.t + |σ|) (add_pos_of_pos_of_nonneg p.t_pos (abs_nonneg σ))
  have hR : IsLocalHomeomorph R := by
    have hc : Continuous R := by
      rw [UpperHalfSpace.isOpenEmbedding_coords.isInducing.continuous_iff]
      exact Continuous.prodMk hz (ht.add continuous_const)
    have h1 : IsLocalHomeomorph (UpperHalfSpace.coords ∘ R) := by
      have h2 : UpperHalfSpace.coords ∘ R =
          ((Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight |σ|)) ∘ UpperHalfSpace.coords :=
        funext fun p => rfl
      rw [h2]
      exact (Homeomorph.isLocalHomeomorph _).comp
        UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph
    exact h1.of_comp UpperHalfSpace.isOpenEmbedding_coords.isLocalHomeomorph hc
  have h : UpperHalfSpace.squeeze σ = J ∘ R ∘ J := funext fun p => UpperHalfSpace.ext rfl (by
    have h1 := p.t_pos
    have h2 : 0 < 1 + |σ| * p.t :=
      add_pos_of_pos_of_nonneg one_pos (mul_nonneg (abs_nonneg σ) p.t_pos.le)
    show p.t / (1 + |σ| * p.t) = (p.t⁻¹ + |σ|)⁻¹
    field_simp)
  rw [h]
  exact J.isLocalHomeomorph.comp (hR.comp J.isLocalHomeomorph)

/-! ### The collar of a deformed cusp has no tube -/

/-- A set that is mapped onto itself by the translation by `c` contains, with each point, its
translates by the integer multiples of `c`. -/
theorem mk_add_intCast_mul_mem {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {c : ℂ}
    (hγ : ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)
    {N : Set UpperHalfSpace} (hN : γ '' N = N) {p : UpperHalfSpace} (hp : p ∈ N) (n : ℤ) :
    UpperHalfSpace.mk (p.z + n * c) p.t p.t_pos ∈ N := by
  induction n using Int.induction_on with
  | zero =>
    have h : UpperHalfSpace.mk (p.z + ((0 : ℤ) : ℂ) * c) p.t p.t_pos = p :=
      UpperHalfSpace.ext (by simp) rfl
    rw [h]
    exact hp
  | succ k ih =>
    have h1 : γ (UpperHalfSpace.mk (p.z + ((k : ℤ) : ℂ) * c) p.t p.t_pos) ∈ N :=
      hN ▸ Set.mem_image_of_mem γ ih
    rw [hγ] at h1
    have h : UpperHalfSpace.mk (p.z + (((k : ℤ) + 1 : ℤ) : ℂ) * c) p.t p.t_pos =
        UpperHalfSpace.mk ((UpperHalfSpace.mk (p.z + ((k : ℤ) : ℂ) * c) p.t p.t_pos).z + c)
          (UpperHalfSpace.mk (p.z + ((k : ℤ) : ℂ) * c) p.t p.t_pos).t
          (UpperHalfSpace.mk (p.z + ((k : ℤ) : ℂ) * c) p.t p.t_pos).t_pos :=
      UpperHalfSpace.ext (by simp only [UpperHalfSpace.mk_z]; push_cast; ring) rfl
    rw [h]
    exact h1
  | pred k ih =>
    rw [← hN] at ih
    obtain ⟨q, hq, hqe⟩ := ih
    rw [hγ] at hqe
    have hz : q.z + c = p.z + ((-(k : ℤ) : ℤ) : ℂ) * c := by
      have := congrArg UpperHalfSpace.z hqe
      simpa only [UpperHalfSpace.mk_z] using this
    have ht : q.t = p.t := by
      have := congrArg UpperHalfSpace.t hqe
      simpa only [UpperHalfSpace.mk_t] using this
    have h : UpperHalfSpace.mk (p.z + ((-(k : ℤ) - 1 : ℤ) : ℂ) * c) p.t p.t_pos = q :=
      UpperHalfSpace.ext (by
        simp only [UpperHalfSpace.mk_z]
        push_cast at hz ⊢
        linear_combination -hz) (by simp only [UpperHalfSpace.mk_t]; exact ht.symm)
    rw [h]
    exact hq

/-- The collar of a deformed cusp is not developed onto a deleted tube: if a nonempty set `N` is
invariant under the translations by the integer multiples of `c`, where `re (w c) ≠ 0`, then the
image of `N` under the developing map `cuspDev w` of the model deformation, preceded by the
squeezing of the upper half-space below the height `1 / |σ|`, `σ ≠ 0`, is not a deleted
neighbourhood of a geodesic. Indeed this image stays at distance at least `arsinh (|σ| / |w|)`
from the geodesic over `-1 / w`, which a geodesic with such a neighbourhood would have to be. -/
theorem image_cuspDev_squeeze_ne_thickening_diff {w c : ℂ} (hw : w ≠ 0) (hc : (w * c).re ≠ 0)
    {σ : ℝ} (hσ : σ ≠ 0) {N : Set UpperHalfSpace} (hne : N.Nonempty)
    (hN : ∀ p ∈ N, ∀ n : ℤ, UpperHalfSpace.mk (p.z + n * c) p.t p.t_pos ∈ N)
    (g : SpecialLinearGroup (Fin 2) ℂ) (r : ℝ) :
    (fun p => cuspDev w (UpperHalfSpace.squeeze σ p)) '' N ≠
      Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) \
        ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) := by
  intro heq
  obtain ⟨p₀, hp₀⟩ := hne
  have hr : 0 < r := by
    by_contra hr
    have h1 : cuspDev w (UpperHalfSpace.squeeze σ p₀) ∈
        (fun p => cuspDev w (UpperHalfSpace.squeeze σ p)) '' N := Set.mem_image_of_mem _ hp₀
    rw [heq, Metric.thickening_of_nonpos (not_lt.1 hr)] at h1
    exact h1.1
  have hcone : ∀ x ∈ Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}),
      ‖(g⁻¹ • x).z‖ < Real.sinh r * (g⁻¹ • x).t := by
    intro x hx
    rw [← mem_thickening_setOf_z_eq_zero_iff hr]
    rw [Metric.mem_thickening_iff] at hx ⊢
    obtain ⟨y, ⟨y', hy', rfl⟩, hd⟩ := hx
    refine ⟨y', hy', ?_⟩
    have h1 : dist (g⁻¹ • x) y' = dist x (g • y') := by
      rw [← dist_smul g (g⁻¹ • x) y', smul_inv_smul]
    rwa [h1]
  have horbit : ∀ n : ℤ,
      ‖(g⁻¹ • cuspHolMatrix w (n * c) • cuspDev w (UpperHalfSpace.squeeze σ p₀)).z‖ <
        Real.sinh r *
          (g⁻¹ • cuspHolMatrix w (n * c) • cuspDev w (UpperHalfSpace.squeeze σ p₀)).t := by
    intro n
    apply hcone
    have h1 : cuspDev w (UpperHalfSpace.squeeze σ
        (UpperHalfSpace.mk (p₀.z + n * c) p₀.t p₀.t_pos)) ∈
        (fun p => cuspDev w (UpperHalfSpace.squeeze σ p)) '' N :=
      Set.mem_image_of_mem _ (hN p₀ hp₀ n)
    rw [heq, UpperHalfSpace.squeeze_mk_add, cuspDev_shift] at h1
    exact h1.1
  have hratio := norm_smul_z_mul_t_eq_of_forall_int hw hc g⁻¹ _ horbit
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hσ' : 0 < |σ| := abs_pos.2 hσ
  have hsr : 0 < Real.sinh r := Real.sinh_pos_iff.2 hr
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < Real.sinh r ∧ ε * ‖w‖ < |σ| := by
    refine ⟨min (Real.sinh r) (|σ| / ‖w‖) / 2, by positivity, ?_, ?_⟩
    · have := min_le_left (Real.sinh r) (|σ| / ‖w‖)
      linarith
    · have h1 := min_le_right (Real.sinh r) (|σ| / ‖w‖)
      have h2 : min (Real.sinh r) (|σ| / ‖w‖) / 2 < |σ| / ‖w‖ := by
        have : 0 < |σ| / ‖w‖ := div_pos hσ' hw'
        linarith
      rwa [lt_div_iff₀ hw'] at h2
  have hy : g • UpperHalfSpace.mk (ε : ℂ) 1 one_pos ∈
      Metric.thickening r ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) \
        ((fun p : UpperHalfSpace => g • p) '' {p | p.z = 0}) := by
    refine ⟨?_, ?_⟩
    · have hy' : UpperHalfSpace.mk (ε : ℂ) 1 one_pos ∈
          Metric.thickening r {p : UpperHalfSpace | p.z = 0} := by
        rw [mem_thickening_setOf_z_eq_zero_iff hr, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t,
          Complex.norm_real, Real.norm_of_nonneg hε0.le, mul_one]
        exact hε1
      obtain ⟨y', hy'0, hd⟩ := Metric.mem_thickening_iff.1 hy'
      exact Metric.mem_thickening_iff.2 ⟨g • y', ⟨y', hy'0, rfl⟩, by rwa [dist_smul]⟩
    · rintro ⟨y', hy', he⟩
      have h1 : y' = UpperHalfSpace.mk (ε : ℂ) 1 one_pos := smul_left_cancel g he
      rw [h1] at hy'
      have h2 : (ε : ℂ) = 0 := hy'
      exact hε0.ne' (Complex.ofReal_eq_zero.1 h2)
  rw [← heq] at hy
  obtain ⟨p, -, hpe⟩ := hy
  have h1 := norm_mul_norm_cuspDev_z_add_mul_t hw (UpperHalfSpace.squeeze σ p)
  have h2 := UpperHalfSpace.abs_mul_squeeze_t_lt σ p
  have h3 := hratio (g • UpperHalfSpace.mk (ε : ℂ) 1 one_pos)
  rw [inv_smul_smul, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, Complex.norm_real,
    Real.norm_of_nonneg hε0.le, mul_one] at h3
  have hpe' : cuspDev w (UpperHalfSpace.squeeze σ p) =
      g • UpperHalfSpace.mk (ε : ℂ) 1 one_pos := hpe
  rw [← hpe'] at h3
  have hs := (UpperHalfSpace.squeeze σ p).t_pos
  have hX := (cuspDev w (UpperHalfSpace.squeeze σ p)).t_pos
  rw [← h3] at h1
  have h4 : ‖w‖ * ε * (UpperHalfSpace.squeeze σ p).t = 1 := by
    have h5 : (‖w‖ * ε * (UpperHalfSpace.squeeze σ p).t) *
        (cuspDev w (UpperHalfSpace.squeeze σ p)).t =
        1 * (cuspDev w (UpperHalfSpace.squeeze σ p)).t := by linarith
    exact mul_right_cancel₀ hX.ne' h5
  nlinarith [mul_lt_mul_of_pos_right hε2 hs]

/-- The horoball with the trivial coordinate is the set of the points of height greater than
one. -/
theorem horoball_one : horoball 1 = {p : UpperHalfSpace | 1 < p.t} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show 1 < ((1 : SpecialLinearGroup (Fin 2) ℂ) • p).t
    rw [one_smul]
    exact hp
  · exact fun hq => ⟨q, hq, one_smul _ _⟩

/-- If `m` and `l` are the horizontal translations by `a` and `b`, the element `m ^ x * l ^ y` of
a group of isometries that contains them is the horizontal translation by `x a + y b`. -/
theorem zpow_mul_zpow_apply_of_shift {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {m l : Γ}
    {a b : ℂ}
    (hm : ∀ p : UpperHalfSpace, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + a) p.t p.t_pos)
    (hl : ∀ p : UpperHalfSpace, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + b) p.t p.t_pos) (x y : ℤ) (p : UpperHalfSpace) :
    ((m ^ x * l ^ y : Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + (x * a + y * b)) p.t p.t_pos := by
  have hm' : (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation a :=
    IsometryEquiv.ext fun p => (hm p).trans (translation_apply a p).symm
  have hl' : (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) = translation b :=
    IsometryEquiv.ext fun p => (hl p).trans (translation_apply b p).symm
  rw [Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, hm', hl', translation_zpow,
    translation_zpow, ← translation_add, translation_apply]

namespace DevelopingPair

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- Structures developed by equal maps with equal holonomies are equal. -/
theorem ofDev_congr [T2Space X] [SecondCountableTopology X]
    {dev dev' : UpperHalfSpace → UpperHalfSpace}
    {hol hol' : S.Γ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h₁ : dev = dev') (h₂ : hol = hol')
    (hdev : IsLocalHomeomorph dev) (hdev' : IsLocalHomeomorph dev')
    (hequiv : ∀ (γ : S.Γ) (p : UpperHalfSpace),
      dev ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = hol γ (dev p))
    (hequiv' : ∀ (γ : S.Γ) (p : UpperHalfSpace),
      dev' ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = hol' γ (dev' p)) :
    ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance dev hol hdev hequiv =
      ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance dev' hol' hdev'
        hequiv' := by
  subst h₁
  subst h₂
  rfl

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, ∀ p : UpperHalfSpace,
  γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos)

/-- The model deformation of a cusp with parameter `w`, for a complete structure `S` whose group
consists of horizontal translations: the hyperbolic structure developed by `cuspDev w`, with the
holonomy `cuspHol hΓ w`, which sends the translation by `c` to the complex affine map
`Z ↦ exp (w c) Z + (exp (w c) - 1) / w`. -/
def cuspDeformation (w : ℂ) : DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance (cuspDev w) (cuspHol hΓ w)
    (isLocalHomeomorph_cuspDev w) (cuspDev_apply hΓ w)

/-- The holonomy of the translation by `c` in the model deformation with parameter `w`. -/
theorem cuspDeformation_hol (w : ℂ) (γ : S.Γ) {c : ℂ}
    (hc : ∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    (cuspDeformation hΓ w).hol γ = moebius (cuspHolMatrix w c) :=
  cuspHol_apply hΓ w γ hc

/-- For `w = 0` the model deformation is the complete structure. -/
theorem cuspDeformation_zero : cuspDeformation hΓ 0 = S.developingPair :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev_congr (funext cuspDev_zero) (cuspHol_zero hΓ) _ _ _ _

/-- A horizontal translation maps the horoball of the points of height greater than one onto
itself. -/
theorem image_setOf_one_lt_t_of_shift {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {c : ℂ}
    (hγ : ∀ p : UpperHalfSpace, γ p = UpperHalfSpace.mk (p.z + c) p.t p.t_pos) :
    γ '' {p | 1 < p.t} = {p | 1 < p.t} := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    show 1 < (γ p).t
    rw [hγ, UpperHalfSpace.mk_t]
    exact hp
  · intro hq
    refine ⟨UpperHalfSpace.mk (q.z - c) q.t q.t_pos, ?_, ?_⟩
    · show 1 < (UpperHalfSpace.mk (q.z - c) q.t q.t_pos).t
      rw [UpperHalfSpace.mk_t]
      exact hq
    · rw [hγ]
      exact UpperHalfSpace.ext (by rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, sub_add_cancel])
        (by rw [UpperHalfSpace.mk_t, UpperHalfSpace.mk_t])

/-- In the model deformation of a cusp with parameter `w ≠ 0`, the developing map sends the
horoball of the points of height greater than one onto the deleted neighbourhood of some radius,
which is `arsinh (1 / |w|)`, of the geodesic from `-1 / w` to `∞`, as a covering map. In the
coordinate `affineMatrix 0 (-1 / w)`, which moves the vertical geodesic from `0` to `∞` to this
geodesic, the complex coordinate of the developing map has a continuous logarithm `ζ`, which is
`w z - log √(1 + |w|² t²) - log w`; and every translation by `c` in the group has a holonomy of
complex length `w c` along the geodesic and adds `w c` to `ζ`. -/
theorem exists_lift_cuspDeformation {w : ℂ} (hw : w ≠ 0) :
    ∃ (r : ℝ) (ζ : UpperHalfSpace → ℂ),
      (cuspDeformation hΓ w).dev '' {p | 1 < p.t} =
        Metric.thickening r ((fun p => affineMatrix 0 (-1 / w) • p) '' {p | p.z = 0}) \
          ((fun p => affineMatrix 0 (-1 / w) • p) '' {p | p.z = 0}) ∧
      IsCoveringMapOn ({p : UpperHalfSpace | 1 < p.t}.domRestrict (cuspDeformation hΓ w).dev)
        ((cuspDeformation hΓ w).dev '' {p | 1 < p.t}) ∧
      Continuous ζ ∧
      (∀ p, ((affineMatrix 0 (-1 / w))⁻¹ • (cuspDeformation hΓ w).dev p).z = Complex.exp (ζ p)) ∧
      ∀ (γ : S.Γ) (c : ℂ), (∀ p : UpperHalfSpace, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
          UpperHalfSpace.mk (p.z + c) p.t p.t_pos) →
        (∀ p, (cuspDeformation hΓ w).hol γ (affineMatrix 0 (-1 / w) • p) =
          affineMatrix 0 (-1 / w) • UpperHalfSpace.axial (w * c) p) ∧
        ∀ p, ζ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + w * c := by
  have hr : ∀ p : UpperHalfSpace, 0 < √(1 + ‖w‖ ^ 2 * p.t ^ 2) := fun p =>
    Real.sqrt_pos.2 (by positivity)
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hζ : Continuous fun p : UpperHalfSpace =>
      w * p.z - ((Real.log √(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) : ℂ) - Complex.log w := by
    refine ((continuous_const.mul hz).sub (Complex.continuous_ofReal.comp ?_)).sub continuous_const
    exact Real.continuousOn_log.comp_continuous
      ((continuous_const.add (continuous_const.mul (ht.pow 2))).sqrt) fun p => (hr p).ne'
  refine ⟨Real.arsinh (1 / (‖w‖ * 1)),
    fun p => w * p.z - ((Real.log √(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) : ℂ) - Complex.log w,
    image_cuspDev_setOf_lt_t_eq_thickening_diff hw one_pos,
    isCoveringMapOn_domRestrict_cuspDev_image hw 1, hζ, fun p => ?_, fun γ c hc => ⟨fun p => ?_,
      fun p => ?_⟩⟩
  · show ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p).z = _
    have h1 : (affineMatrix 0 (-1 / w) • ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p)).z =
        (cuspDev w p).z := by rw [smul_inv_smul]
    rw [affineMatrix_smul_z, Complex.exp_zero, one_mul] at h1
    have h2 := mul_cuspDev_z_add_one w p
    have hr0 : ((√(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr p).ne'
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hw, ← Complex.ofReal_exp,
      Real.exp_log (hr p)]
    rw [eq_div_iff hr0] at h2
    have h3 : ((affineMatrix 0 (-1 / w))⁻¹ • cuspDev w p).z = (cuspDev w p).z + 1 / w := by
      linear_combination h1
    rw [eq_div_iff hw, eq_div_iff hr0, ← h2, h3]
    field_simp
  · rw [cuspDeformation_hol hΓ w γ hc]
    exact moebius_cuspHolMatrix_smul_axial hw c p
  · show w * ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p).z -
        ((Real.log √(1 + ‖w‖ ^ 2 * ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p).t ^ 2) : ℝ) : ℂ) -
        Complex.log w =
      w * p.z - ((Real.log √(1 + ‖w‖ ^ 2 * p.t ^ 2) : ℝ) : ℂ) - Complex.log w + w * c
    rw [hc, UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
    ring

/-- In the model deformation of a cusp with parameter `w ≠ 0`, the developing map sends the
horoball of the points of height greater than one, which the translations by `a` and `b` map onto
itself, onto the deleted neighbourhood of radius `arsinh (1 / |w|)` of the geodesic from `-1 / w`
to `∞`, as a covering map; the holonomies of the two translations have complex lengths `w a` and
`w b` along this geodesic, and these are the shifts of the continuous logarithm
`w z - log √(1 + |w|² t²) - log w` of the complex coordinate of the developing map about `-1 / w`
under the two translations. -/
theorem exists_tube_cuspDeformation {w a b : ℂ} {m l : S.Γ}
    (hm : ∀ p : UpperHalfSpace, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + a) p.t p.t_pos)
    (hl : ∀ p : UpperHalfSpace, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p =
      UpperHalfSpace.mk (p.z + b) p.t p.t_pos)
    (hw : w ≠ 0) :
    ∃ (g₁ g₂ g : SpecialLinearGroup (Fin 2) ℂ) (r : ℝ) (N : Set UpperHalfSpace)
      (ζ : UpperHalfSpace → ℂ),
      horoball g₂ ⊆ N ∧ N ⊆ horoball g₁ ∧
      (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N ∧
      (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' N = N ∧
      (cuspDeformation hΓ w).dev '' N =
        Metric.thickening r ((fun p => g • p) '' {p | p.z = 0}) \
          ((fun p => g • p) '' {p | p.z = 0}) ∧
      IsCoveringMapOn (N.domRestrict (cuspDeformation hΓ w).dev)
        ((cuspDeformation hΓ w).dev '' N) ∧
      (∀ p, (cuspDeformation hΓ w).hol m (g • p) = g • UpperHalfSpace.axial (w * a) p ∧
        (cuspDeformation hΓ w).hol l (g • p) = g • UpperHalfSpace.axial (w * b) p) ∧
      ContinuousOn ζ N ∧ (∀ p ∈ N, (g⁻¹ • (cuspDeformation hΓ w).dev p).z = Complex.exp (ζ p)) ∧
      ∀ p ∈ N, ζ ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + w * a ∧
        ζ ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = ζ p + w * b := by
  obtain ⟨r, ζ, h5, h6, hc, he, hs⟩ := exists_lift_cuspDeformation hΓ hw
  exact ⟨1, 1, affineMatrix 0 (-1 / w), r, {p | 1 < p.t}, ζ, horoball_one.le, horoball_one.ge,
    image_setOf_one_lt_t_of_shift hm, image_setOf_one_lt_t_of_shift hl, h5, h6,
    fun p => ⟨(hs m a hm).1 p, (hs l b hl).1 p⟩, hc.continuousOn, fun p _ => he p,
    fun p _ => ⟨(hs m a hm).2 p, (hs l b hl).2 p⟩⟩

/-! ### The collar of the model deformation -/

/-- The model deformation of a cusp with parameter `w`, restricted to the complement of a collar
of the cusp: the hyperbolic structure developed by `cuspDev w` after the squeezing of the upper
half-space below the height `1 / |σ|`, with the holonomy `cuspHol hΓ w` of the model
deformation. For `σ = 0` it is the model deformation. -/
def cuspCollar (w : ℂ) (σ : ℝ) : DevelopingPair S.homeomorph :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev S.homeomorph S.isQuotientCoveringMap_quotientMk inferInstance
    (fun p => cuspDev w (UpperHalfSpace.squeeze σ p)) (cuspHol hΓ w)
    ((isLocalHomeomorph_cuspDev w).comp (UpperHalfSpace.isLocalHomeomorph_squeeze σ))
    fun γ p => by
      obtain ⟨c, hc⟩ := hΓ γ γ.2
      have h := cuspDev_apply hΓ w γ (UpperHalfSpace.squeeze σ p)
      change cuspDev w (UpperHalfSpace.squeeze σ ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p)) = _
      rw [hc] at h ⊢
      rw [UpperHalfSpace.squeeze_mk_add]
      exact h

/-- The collar structure has the holonomy of the model deformation. -/
theorem cuspCollar_hol (w : ℂ) (σ : ℝ) :
    (cuspCollar hΓ w σ).hol = (cuspDeformation hΓ w).hol :=
  rfl

/-- For `σ = 0` the collar structure is the model deformation. -/
theorem cuspCollar_zero (w : ℂ) : cuspCollar hΓ w 0 = cuspDeformation hΓ w :=
  haveI := S.t2Space_and_secondCountableTopology.1
  haveI := S.t2Space_and_secondCountableTopology.2
  ofDev_congr (funext fun p => by rw [UpperHalfSpace.squeeze_zero]) rfl _ _ _ _

end DevelopingPair

end Hyperbolic

end

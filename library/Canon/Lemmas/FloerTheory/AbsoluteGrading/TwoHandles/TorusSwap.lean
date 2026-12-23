/-
A diffeomorphism of the square torus that exchanges the axes and is supported near them.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The exchange of the axes of a torus

Read on the plane modulo the lattice `2πℤ²`, the quarter turn exchanges the two families of
lattice lines.  Undone on a small disc about the centre of every square it is the identity modulo
the lattice there.  Squashes of each coordinate that depend on the other push everything off
these discs as close to the lines as wanted.  Conjugation gives an exchange that fixes the
origin and is the identity modulo the lattice off a thin neighbourhood of the lines.

## Main definitions

* `FloerTheory.AbsoluteGrading.squash`: the squash, with half tangents multiplied by a factor.
* `FloerTheory.AbsoluteGrading.IsLatticeVector`: the lattice.
* `FloerTheory.AbsoluteGrading.cross`: the neighbourhoods of the lines.

## Main results

* `FloerTheory.AbsoluteGrading.exists_torusSwap`: the exchange.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The angle whose half has `a` times the tangent of the half of `x`, on the same turn. -/
def squash (a x : ℝ) : ℝ :=
  x + 2 * Real.arctan ((a - 1) * (Real.sin (x / 2) * Real.cos (x / 2)) /
    (Real.cos (x / 2) ^ 2 + a * Real.sin (x / 2) ^ 2))

/-- The denominator of a squash by a positive factor is positive. -/
theorem squash_den_pos {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 < Real.cos (x / 2) ^ 2 + a * Real.sin (x / 2) ^ 2 := by
  rcases eq_or_ne (Real.sin (x / 2)) 0 with h | h
  · have := Real.sin_sq_add_cos_sq (x / 2)
    rw [h] at this ⊢
    nlinarith
  · have : 0 < a * Real.sin (x / 2) ^ 2 := by positivity
    positivity

/-- Squashes are smooth in factor and angle together. -/
theorem contDiff_squash {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ p, 0 < f p) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun p => squash (f p) (g p) := by
  have hs : ContDiff ℝ ∞ fun p => Real.sin (g p / 2) := (hg.div_const 2).sin
  have hc : ContDiff ℝ ∞ fun p => Real.cos (g p / 2) := (hg.div_const 2).cos
  exact hg.add (contDiff_const.mul (Real.contDiff_arctan.comp
    (((hf.sub contDiff_const).mul (hs.mul hc)).div ((hc.pow 2).add (hf.mul (hs.pow 2)))
      fun p => (squash_den_pos (hf0 p) (g p)).ne')))

/-- A squash keeps the multiples of a half turn. -/
theorem squash_int_mul_pi (a : ℝ) (m : ℤ) : squash a (m * π) = m * π := by
  have h : Real.sin ((m : ℝ) * π / 2) * Real.cos ((m : ℝ) * π / 2) = 0 := by
    have h2 := Real.sin_two_mul ((m : ℝ) * π / 2)
    rw [show 2 * ((m : ℝ) * π / 2) = m * π by ring, Real.sin_int_mul_pi] at h2
    linarith
  simp [squash, h]

/-- A squash commutes with whole turns. -/
theorem squash_add_turns (a x : ℝ) (m : ℤ) :
    squash a (x + m * (2 * π)) = squash a x + m * (2 * π) := by
  simp only [squash]
  rw [show (x + m * (2 * π)) / 2 = x / 2 + (m : ℤ) * π by ring, Real.sin_add_int_mul_pi,
    Real.cos_add_int_mul_pi]
  have h : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  rw [show ((-1 : ℝ) ^ m * Real.sin (x / 2)) * ((-1) ^ m * Real.cos (x / 2)) =
      Real.sin (x / 2) * Real.cos (x / 2) by rw [mul_mul_mul_comm, h, one_mul],
    mul_pow, mul_pow, sq ((-1 : ℝ) ^ m), h, one_mul, one_mul]
  ring

/-- The cosine and sine of the half of a squashed angle. -/
theorem squash_half {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Real.cos (squash a x / 2) * √(Real.cos (x / 2) ^ 2 + a ^ 2 * Real.sin (x / 2) ^ 2) =
        Real.cos (x / 2) ∧
      Real.sin (squash a x / 2) * √(Real.cos (x / 2) ^ 2 + a ^ 2 * Real.sin (x / 2) ^ 2) =
        a * Real.sin (x / 2) := by
  set s := Real.sin (x / 2) with hs
  set c := Real.cos (x / 2) with hc
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  set D := c ^ 2 + a * s ^ 2 with hD
  have hD0 : 0 < D := squash_den_pos ha x
  set N := (a - 1) * (s * c) with hN
  have hR : √(c ^ 2 + a ^ 2 * s ^ 2) = D * √(1 + (N / D) ^ 2) := by
    rw [show D * √(1 + (N / D) ^ 2) = √(D ^ 2 * (1 + (N / D) ^ 2)) by
      rw [Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD0.le],
      Real.sqrt_inj (by positivity) (by positivity)]
    field_simp
    simp only [hD, hN]
    linear_combination (-(c ^ 2 + a ^ 2 * s ^ 2)) * hsc
  have hq : √(1 + (N / D) ^ 2) ≠ 0 := by positivity
  rw [show squash a x / 2 = x / 2 + Real.arctan (N / D) by simp [squash, hN, hD, hs, hc]; ring,
    Real.cos_add, Real.sin_add, Real.cos_arctan, Real.sin_arctan, hR, ← hs, ← hc]
  constructor
  · field_simp
    simp only [hD, hN]
    linear_combination c * hsc
  · field_simp
    simp only [hD, hN]
    linear_combination a * s * hsc

/-- The squash by the inverse factor undoes a squash. -/
theorem squash_inv {a : ℝ} (ha : 0 < a) (x : ℝ) : squash a⁻¹ (squash a x) = x := by
  obtain ⟨hc, hs⟩ := squash_half ha x
  set R := √(Real.cos (x / 2) ^ 2 + a ^ 2 * Real.sin (x / 2) ^ 2)
  set c' := Real.cos (squash a x / 2)
  set s' := Real.sin (squash a x / 2)
  set s := Real.sin (x / 2)
  set c := Real.cos (x / 2)
  have hR : R ≠ 0 := fun h => by
    rw [h, mul_zero] at hc hs
    have := Real.sin_sq_add_cos_sq (x / 2)
    rcases mul_eq_zero.1 hs.symm with h' | h'
    · exact ha.ne' h'
    · rw [show Real.sin (x / 2) = 0 from h', show Real.cos (x / 2) = 0 from hc.symm] at this
      norm_num at this
  have hd := squash_den_pos ha x
  have hd' := squash_den_pos (inv_pos.2 ha) (squash a x)
  have e : (a⁻¹ - 1) * (s' * c') / (c' ^ 2 + a⁻¹ * s' ^ 2) =
      -((a - 1) * (s * c) / (c ^ 2 + a * s ^ 2)) := by
    have hc' : c' = c / R := by rw [eq_div_iff hR, hc]
    have hs' : s' = a * s / R := by rw [eq_div_iff hR, hs]
    rw [hc', hs']
    field_simp
    ring
  show squash a x + 2 * Real.arctan ((a⁻¹ - 1) * (s' * c') / (c' ^ 2 + a⁻¹ * s' ^ 2)) = x
  rw [e, Real.arctan_neg, squash]
  ring

/-- **The bound of a squash.**  Where the sine of the half of the squashed angle is not small the
cosine of the half of the angle is. -/
theorem squash_bound {a ε x : ℝ} (ha : 0 < a) (h : ε ≤ |Real.sin (squash a x / 2)|) (hε : 0 < ε) :
    ε ^ 2 * Real.cos (x / 2) ^ 2 ≤ a ^ 2 := by
  obtain ⟨-, hs⟩ := squash_half ha x
  set R2 := Real.cos (x / 2) ^ 2 + a ^ 2 * Real.sin (x / 2) ^ 2 with hR
  have h0 : 0 ≤ R2 := by positivity
  have e : Real.sin (squash a x / 2) ^ 2 * R2 = a ^ 2 * Real.sin (x / 2) ^ 2 := by
    rw [← mul_pow, ← hs, mul_pow, Real.sq_sqrt h0]
  have h1 : ε ^ 2 ≤ Real.sin (squash a x / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    gcongr
  have h2 := mul_le_mul_of_nonneg_right h1 h0
  rw [e, hR] at h2
  have h3 : a ^ 2 * Real.sin (x / 2) ^ 2 ≤ a ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg a) (Real.sin_sq_le_one _)
  nlinarith [mul_nonneg (sq_nonneg ε) (mul_nonneg (sq_nonneg a) (sq_nonneg (Real.sin (x / 2))))]

/-- The plane vector is in the lattice `2πℤ²`. -/
def IsLatticeVector (v : ℝ × ℝ) : Prop :=
  ∃ m n : ℤ, v = ((m : ℝ) * (2 * π), (n : ℝ) * (2 * π))

/-- The points near a lattice line. -/
def cross (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | |Real.sin (p.1 / 2)| < ε ∨ |Real.sin (p.2 / 2)| < ε}

/-- The factor of the squashes: small away from the lines. -/
def squashFactor (k y : ℝ) : ℝ :=
  (√(1 + k ^ 2 * Real.sin (y / 2) ^ 2))⁻¹

/-- It is positive. -/
theorem squashFactor_pos (k y : ℝ) : 0 < squashFactor k y := by
  unfold squashFactor
  positivity

/-- It is smooth. -/
theorem contDiff_squashFactor (k : ℝ) : ContDiff ℝ ∞ (squashFactor k) :=
  ((contDiff_const.add (contDiff_const.mul ((contDiff_id.div_const 2).sin.pow 2))).sqrt
    fun y => by positivity).inv fun y => by positivity

/-- It has a whole turn as period. -/
theorem squashFactor_add_turns (k y : ℝ) (m : ℤ) :
    squashFactor k (y + m * (2 * π)) = squashFactor k y := by
  have h : Real.sin ((y + m * (2 * π)) / 2) ^ 2 = Real.sin (y / 2) ^ 2 := by
    rw [show (y + m * (2 * π)) / 2 = y / 2 + (m : ℤ) * π by ring, Real.sin_add_int_mul_pi, sq, sq,
      mul_mul_mul_comm, ← mul_zpow, neg_mul_neg, one_mul, one_zpow, one_mul]
  rw [squashFactor, squashFactor, h]

/-- The square of the factor. -/
theorem squashFactor_sq (k y : ℝ) :
    squashFactor k y ^ 2 * (1 + k ^ 2 * Real.sin (y / 2) ^ 2) = 1 := by
  rw [squashFactor, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- The squash of the first coordinate by the factor of the second, as a diffeomorphism. -/
def squashFst (k : ℝ) : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun p := (squash (squashFactor k p.2) p.1, p.2)
  invFun p := (squash (squashFactor k p.2)⁻¹ p.1, p.2)
  left_inv p := Prod.ext (squash_inv (squashFactor_pos k p.2) p.1) rfl
  right_inv p := Prod.ext (by
    simpa using squash_inv (inv_pos.2 (squashFactor_pos k p.2)) p.1) rfl
  contMDiff_toFun := ((contDiff_squash ((contDiff_squashFactor k).comp contDiff_snd)
    (fun p => squashFactor_pos k p.2) contDiff_fst).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := ((contDiff_squash
    (((contDiff_squashFactor k).comp contDiff_snd).inv fun p => (squashFactor_pos k p.2).ne')
    (fun p => inv_pos.2 (squashFactor_pos k p.2)) contDiff_fst).prodMk contDiff_snd).contMDiff

/-- The exchange of the coordinates, as a diffeomorphism. -/
def coordSwap : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph

/-- The quarter turn of the plane, as a diffeomorphism. -/
def quarterTurn : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
    ((ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ))).toDiffeomorph

/-- The point relative to the centre of its square. -/
def cellPoint (p : ℝ × ℝ) : ℝ × ℝ :=
  (toIcoMod Real.two_pi_pos 0 p.1 - π, toIcoMod Real.two_pi_pos 0 p.2 - π)

/-- The cutoff of the undoing, of the squared distance from a centre. -/
def discCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 4, by norm_num, by norm_num⟩

/-- The rotation of a vector by a multiple of the cutoff of its squared length. -/
def discTurn (θ : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2)) * u.1 -
      Real.sin (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2)) * u.2,
    Real.sin (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2)) * u.1 +
      Real.cos (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2)) * u.2)

/-- It keeps the length. -/
theorem discTurn_sq (θ : ℝ) (u : ℝ × ℝ) :
    (discTurn θ u).1 ^ 2 + (discTurn θ u).2 ^ 2 = u.1 ^ 2 + u.2 ^ 2 := by
  simp only [discTurn]
  linear_combination (u.1 ^ 2 + u.2 ^ 2) *
    Real.sin_sq_add_cos_sq (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2))

/-- Outside the larger disc it is the identity. -/
theorem discTurn_of_le {u : ℝ × ℝ} (h : 4 ≤ u.1 ^ 2 + u.2 ^ 2) (θ : ℝ) : discTurn θ u = u := by
  have h0 : discCutoff (u.1 ^ 2 + u.2 ^ 2) = 0 := discCutoff.zero_of_le_dist <| by
    rw [Real.dist_eq, sub_zero]
    exact le_trans h (le_abs_self _)
  simp [discTurn, h0]

/-- The opposite angle turns back. -/
theorem discTurn_neg (θ : ℝ) (u : ℝ × ℝ) : discTurn (-θ) (discTurn θ u) = u := by
  conv_lhs => rw [discTurn]
  rw [discTurn_sq]
  have h := Real.sin_sq_add_cos_sq (θ * discCutoff (u.1 ^ 2 + u.2 ^ 2))
  simp only [neg_mul, Real.cos_neg, Real.sin_neg, discTurn]
  ext
  · linear_combination u.1 * h
  · linear_combination u.2 * h

/-- The turn about all centres. -/
def centreTurn (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  p + (discTurn θ (cellPoint p) - cellPoint p)

/-- Points at a lattice line are far from the centres. -/
theorem four_le_sq_cellPoint {p : ℝ × ℝ}
    (h : π - 1 ≤ |(cellPoint p).1| ∨ π - 1 ≤ |(cellPoint p).2|) :
    4 ≤ (cellPoint p).1 ^ 2 + (cellPoint p).2 ^ 2 := by
  have := Real.pi_gt_three
  rcases h with h | h
  · nlinarith [sq_abs (cellPoint p).1, sq_nonneg (cellPoint p).2]
  · nlinarith [sq_abs (cellPoint p).2, sq_nonneg (cellPoint p).1]

/-- The turn about the centres is smooth. -/
theorem contDiff_centreTurn (θ : ℝ) : ContDiff ℝ ∞ (centreTurn θ) := by
  have hd : ContDiff ℝ ∞ (discTurn θ) := by
    have h2 : ContDiff ℝ ∞ fun u : ℝ × ℝ => θ * discCutoff (u.1 ^ 2 + u.2 ^ 2) :=
      contDiff_const.mul (discCutoff.contDiff.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))
    exact ((h2.cos.mul contDiff_fst).sub (h2.sin.mul contDiff_snd)).prodMk
      ((h2.sin.mul contDiff_fst).add (h2.cos.mul contDiff_snd))
  rw [contDiff_iff_contDiffAt]
  intro p
  have key : ∀ x : ℝ, toIcoMod Real.two_pi_pos 0 x = 0 →
      ∀ᶠ y in 𝓝 x, π - 1 ≤ |toIcoMod Real.two_pi_pos 0 y - π| := by
    intro x hx
    set m := toIcoDiv Real.two_pi_pos 0 x
    have hxm : x = m * (2 * π) := by
      have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
      rw [hx, zero_add, zsmul_eq_mul] at this
      exact this.symm
    filter_upwards [Ioo_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith)]
      with y hy
    rcases le_or_gt x y with h | h
    · have e : toIcoMod Real.two_pi_pos 0 y = y - x := by
        rw [toIcoMod_eq_iff]
        exact ⟨⟨by linarith, by linarith [hy.2, Real.pi_gt_three]⟩, m,
          by rw [zsmul_eq_mul]; linarith⟩
      rw [e, abs_of_nonpos (by linarith [hy.2, Real.pi_gt_three])]
      linarith [hy.2]
    · have e : toIcoMod Real.two_pi_pos 0 y = y - x + 2 * π := by
        rw [toIcoMod_eq_iff]
        exact ⟨⟨by linarith [hy.1, Real.pi_gt_three], by linarith⟩, m - 1,
          by rw [zsmul_eq_mul]; push_cast; linarith⟩
      rw [e, abs_of_nonneg (by linarith [hy.1, Real.pi_gt_three])]
      linarith [hy.1]
  have cont : ∀ x : ℝ, toIcoMod Real.two_pi_pos 0 x ≠ 0 →
      ∀ᶠ y in 𝓝 x, toIcoMod Real.two_pi_pos 0 y =
        y - toIcoDiv Real.two_pi_pos 0 x * (2 * π) := by
    intro x hx
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos 0 x
    have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
    rw [zsmul_eq_mul] at h2
    have h0 : 0 < toIcoMod Real.two_pi_pos 0 x := h1.1.lt_of_ne (Ne.symm hx)
    filter_upwards [Ioo_mem_nhds
      (show (toIcoDiv Real.two_pi_pos 0 x : ℝ) * (2 * π) < x by linarith)
      (show x < (toIcoDiv Real.two_pi_pos 0 x : ℝ) * (2 * π) + 2 * π by linarith [h1.2])] with y hy
    rw [toIcoMod_eq_iff]
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, toIcoDiv Real.two_pi_pos 0 x,
      by rw [zsmul_eq_mul]; ring⟩
  by_cases h : toIcoMod Real.two_pi_pos 0 p.1 = 0 ∨ toIcoMod Real.two_pi_pos 0 p.2 = 0
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ q in 𝓝 p, π - 1 ≤ |(cellPoint q).1| ∨ π - 1 ≤ |(cellPoint q).2| := by
      rcases h with h | h
      · filter_upwards [continuous_fst.continuousAt.tendsto.eventually (key _ h)] with q hq
          using Or.inl hq
      · filter_upwards [continuous_snd.continuousAt.tendsto.eventually (key _ h)] with q hq
          using Or.inr hq
    filter_upwards [hev] with q hq
    simp [centreTurn, discTurn_of_le (four_le_sq_cellPoint hq)]
  · push Not at h
    set v : ℝ × ℝ := ((toIcoDiv Real.two_pi_pos 0 p.1 : ℝ) * (2 * π) + π,
      (toIcoDiv Real.two_pi_pos 0 p.2 : ℝ) * (2 * π) + π)
    have hsub : ContDiff ℝ ∞ fun q : ℝ × ℝ => q - v := contDiff_id.sub contDiff_const
    refine ((contDiff_id.add ((hd.comp hsub).sub hsub)).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually (cont _ h.1),
      continuous_snd.continuousAt.tendsto.eventually (cont _ h.2)] with q hq₁ hq₂
    have : cellPoint q = q - v := Prod.ext
      (by simp only [cellPoint, hq₁, v, Prod.fst_sub]; ring)
      (by simp only [cellPoint, hq₂, v, Prod.snd_sub]; ring)
    simp [centreTurn, this]

/-- The cell point does not change along the lattice. -/
theorem cellPoint_add {v : ℝ × ℝ} (hv : IsLatticeVector v) (p : ℝ × ℝ) :
    cellPoint (p + v) = cellPoint p := by
  obtain ⟨m, n, rfl⟩ := hv
  simp [cellPoint, ← zsmul_eq_mul]

/-- The cell point differs from the point by a centre. -/
theorem isLatticeVector_cellPoint (p : ℝ × ℝ) :
    IsLatticeVector (p - cellPoint p - (π, π)) := by
  refine ⟨toIcoDiv Real.two_pi_pos 0 p.1, toIcoDiv Real.two_pi_pos 0 p.2, Prod.ext ?_ ?_⟩
  · have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 p.1
    rw [zsmul_eq_mul] at this
    simp only [cellPoint, Prod.fst_sub]
    linarith
  · have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 p.2
    rw [zsmul_eq_mul] at this
    simp only [cellPoint, Prod.snd_sub]
    linarith

/-- The opposite angle turns back about the centres. -/
theorem centreTurn_neg (θ : ℝ) (p : ℝ × ℝ) : centreTurn (-θ) (centreTurn θ p) = p := by
  by_cases h : 4 ≤ (cellPoint p).1 ^ 2 + (cellPoint p).2 ^ 2
  · simp [centreTurn, discTurn_of_le h]
  have hlt : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = (cellPoint p).1 ^ 2 + (cellPoint p).2 ^ 2 →
      w.1 ∈ Ioo (-π) π ∧ w.2 ∈ Ioo (-π) π := fun w hw => by
    have := Real.pi_gt_three
    exact ⟨⟨by nlinarith [sq_nonneg w.2], by nlinarith [sq_nonneg w.2]⟩,
      ⟨by nlinarith [sq_nonneg w.1], by nlinarith [sq_nonneg w.1]⟩⟩
  obtain ⟨hw₁, hw₂⟩ := hlt _ (discTurn_sq θ (cellPoint p))
  set w := discTurn θ (cellPoint p)
  have e : cellPoint (centreTurn θ p) = w := by
    obtain ⟨m, n, hmn⟩ := isLatticeVector_cellPoint p
    have h1 := congrArg Prod.fst hmn
    have h2 := congrArg Prod.snd hmn
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2
    refine Prod.ext ?_ ?_
    · show toIcoMod Real.two_pi_pos 0 (p.1 + (w.1 - (cellPoint p).1)) - π = w.1
      rw [sub_eq_iff_eq_add, toIcoMod_eq_iff]
      exact ⟨⟨by linarith [hw₁.1], by linarith [hw₁.2]⟩, m, by rw [zsmul_eq_mul]; linarith⟩
    · show toIcoMod Real.two_pi_pos 0 (p.2 + (w.2 - (cellPoint p).2)) - π = w.2
      rw [sub_eq_iff_eq_add, toIcoMod_eq_iff]
      exact ⟨⟨by linarith [hw₂.1], by linarith [hw₂.2]⟩, n, by rw [zsmul_eq_mul]; linarith⟩
  conv_lhs => rw [centreTurn]
  rw [e, discTurn_neg, centreTurn]
  abel

/-- The turn about the centres as a diffeomorphism. -/
def centreTurnDiffeomorph (θ : ℝ) : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) where
  toFun := centreTurn θ
  invFun := centreTurn (-θ)
  left_inv := centreTurn_neg θ
  right_inv p := by simpa using centreTurn_neg (-θ) p
  contMDiff_toFun := (contDiff_centreTurn θ).contMDiff
  contMDiff_invFun := (contDiff_centreTurn (-θ)).contMDiff

/-- The points outside the unit discs about the centres. -/
def awayFromCentres : Set (ℝ × ℝ) :=
  {p | 1 ≤ (cellPoint p).1 ^ 2 + (cellPoint p).2 ^ 2}

/-- They form a closed set. -/
theorem isClosed_awayFromCentres : IsClosed awayFromCentres := by
  -- the open discs about the centres
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro p hp
  simp only [awayFromCentres, mem_compl_iff, mem_ofPred_eq, not_le] at hp
  have hint : ∀ q : ℝ × ℝ, |q.1| < π → |q.2| < π → ∀ v, IsLatticeVector v →
      cellPoint (q + v + (π, π)) = q := fun q h1 h2 v hv => by
    rw [show q + v + (π, π) = q + (π, π) + v by abel, cellPoint_add hv]
    rw [abs_lt] at h1 h2
    refine Prod.ext ?_ ?_ <;> simp only [cellPoint, Prod.fst_add, Prod.snd_add, sub_eq_iff_eq_add,
      toIcoMod_eq_self] <;> constructor <;> linarith
  set v := p - cellPoint p - (π, π)
  have hv : IsLatticeVector v := isLatticeVector_cellPoint p
  filter_upwards [(Metric.isOpen_ball (x := (0 : ℝ × ℝ)) (ε := π)).preimage
      ((continuous_id.sub (continuous_const (y := v))).sub (continuous_const (y := (π, π))))
      |>.mem_nhds (show p - v - (π, π) ∈ Metric.ball (0 : ℝ × ℝ) π by
        rw [show p - v - (π, π) = cellPoint p by simp only [v]; abel, mem_ball_zero_iff,
          Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff, abs_lt, abs_lt]
        have := Real.pi_gt_three
        exact ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩),
    ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).comp
      ((continuous_id.sub (continuous_const (y := v))).sub
        (continuous_const (y := (π, π))))).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (show ((p - v - (π, π)).1 ^ 2 + (p - v - (π, π)).2 ^ 2) < 1 by
        rwa [show p - v - (π, π) = cellPoint p by simp only [v]; abel])))] with q h1 h2
  simp only [mem_preimage, mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs,
    max_lt_iff] at h1
  simp only [mem_preimage, comp_apply, mem_Iio] at h2
  have := hint (q - v - (π, π)) h1.1 h1.2 v hv
  rw [show q - v - (π, π) + v + (π, π) = q by abel] at this
  simp only [awayFromCentres, mem_compl_iff, mem_ofPred_eq, not_le, this]
  exact h2

/-- Squashes in both coordinates in turn. -/
def squashBoth (k : ℝ) : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
  (squashFst k).trans ((coordSwap.trans (squashFst k)).trans coordSwap)

/-- The two squashes at a point. -/
theorem squashBoth_apply (k : ℝ) (p : ℝ × ℝ) :
    squashBoth k p = (squash (squashFactor k p.2) p.1,
      squash (squashFactor k (squash (squashFactor k p.2) p.1)) p.2) :=
  rfl

/-- **Strong squashes push the points away from the centres next to the lines.** -/
theorem exists_squashBoth_subset_cross {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℝ, squashBoth k '' awayFromCentres ⊆ cross ε := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, 2 ≤ k ^ 2 * ε ^ 4 ∧ 3 * π ^ 2 < k ^ 2 * ε ^ 4 * min 1 (ε ^ 2)⁻¹ := by
    have h4 : 0 < ε ^ 4 := by positivity
    have hm : 0 < min 1 (ε ^ 2)⁻¹ := lt_min one_pos (by positivity)
    refine ⟨√((3 * π ^ 2 + 2) / (ε ^ 4 * min 1 (ε ^ 2)⁻¹) + 2 / ε ^ 4), ?_, ?_⟩ <;>
      rw [Real.sq_sqrt (by positivity)]
    · rw [add_mul, div_mul_cancel₀ _ h4.ne']
      exact le_add_of_nonneg_left (by positivity)
    · rw [add_mul, add_mul]
      refine lt_add_of_lt_of_nonneg ?_ (by positivity)
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]
      linarith
  refine ⟨k, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  by_contra h
  simp only [cross, squashBoth_apply, mem_ofPred_eq, not_or, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  set x' := squash (squashFactor k p.2) p.1
  have b2 := squash_bound (squashFactor_pos k x') h2 hε
  have b1 := squash_bound (squashFactor_pos k p.2) h1 hε
  have e2 := squashFactor_sq k x'
  have e1 := squashFactor_sq k p.2
  have s1 : ε ^ 2 ≤ Real.sin (x' / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _)]
    gcongr
  have hy : k ^ 2 * ε ^ 4 * Real.cos (p.2 / 2) ^ 2 ≤ 1 := by
    have : k ^ 2 * ε ^ 2 * squashFactor k x' ^ 2 ≤ 1 := by
      refine le_trans ?_ (le_of_eq e2)
      nlinarith [mul_le_mul_of_nonneg_left s1
        (mul_nonneg (sq_nonneg k) (sq_nonneg (squashFactor k x'))),
        sq_nonneg (squashFactor k x')]
    nlinarith [mul_le_mul_of_nonneg_left b2 (show 0 ≤ k ^ 2 * ε ^ 2 by positivity)]
  have hsy : 1 / 2 ≤ Real.sin (p.2 / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq (p.2 / 2),
      mul_le_mul_of_nonneg_right hk.1 (sq_nonneg (Real.cos (p.2 / 2)))]
  have hx : k ^ 2 * ε ^ 2 * Real.cos (p.1 / 2) ^ 2 ≤ 2 := by
    have : k ^ 2 * squashFactor k p.2 ^ 2 ≤ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hsy
        (mul_nonneg (sq_nonneg k) (sq_nonneg (squashFactor k p.2))),
        sq_nonneg (squashFactor k p.2)]
    nlinarith [mul_le_mul_of_nonneg_left b1 (sq_nonneg k)]
  have hcell : ∀ x : ℝ, (toIcoMod Real.two_pi_pos 0 x - π) ^ 2 ≤
      π ^ 2 * Real.cos (x / 2) ^ 2 := by
    intro x
    have hm := toIcoMod_mem_Ico Real.two_pi_pos 0 x
    have he := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 x
    rw [zsmul_eq_mul] at he
    set w := toIcoMod Real.two_pi_pos 0 x - π
    have hc : Real.cos (x / 2) ^ 2 = Real.sin (w / 2) ^ 2 := by
      rw [show x / 2 = w / 2 + π / 2 + (toIcoDiv Real.two_pi_pos 0 x : ℤ) * π by
        simp only [w]; linarith, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two]
      rw [sq, mul_mul_mul_comm, ← mul_zpow, neg_mul_neg, one_mul, one_zpow]
      ring
    rw [hc, ← sq_abs w, ← sq_abs (Real.sin _), ← mul_pow]
    refine pow_le_pow_left₀ (abs_nonneg w) ?_ 2
    have hle : |w / 2| ≤ π / 2 := by
      rw [abs_le]
      constructor <;> simp only [w] <;> linarith [hm.1, hm.2]
    have := Real.mul_abs_le_abs_sin hle
    rw [abs_div, abs_two] at this
    have hp := Real.pi_pos
    field_simp at this
    linarith
  have hc1 := hcell p.1
  have hc2 := hcell p.2
  simp only [awayFromCentres, cellPoint, mem_ofPred_eq] at hp
  set C₁ := Real.cos (p.1 / 2) ^ 2
  set C₂ := Real.cos (p.2 / 2) ^ 2
  set m := min 1 (ε ^ 2)⁻¹
  have hm1 : m ≤ 1 := min_le_left _ _
  have hm2 : m * ε ^ 2 ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (by rw [one_div]; exact min_le_right _ _)
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have : k ^ 2 * ε ^ 4 * m * (C₁ + C₂) ≤ 3 := by
    have a1 : m * ε ^ 2 * (k ^ 2 * ε ^ 2 * C₁) ≤ 1 * 2 :=
      mul_le_mul hm2 hx (by positivity) zero_le_one
    have a2 : m * (k ^ 2 * ε ^ 4 * C₂) ≤ 1 * 1 :=
      mul_le_mul hm1 hy (by positivity) zero_le_one
    linarith
  have h5 : 1 ≤ π ^ 2 * (C₁ + C₂) := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ k ^ 2 * ε ^ 4 * m by positivity)
  nlinarith [hk.2, mul_le_mul_of_nonneg_left this (sq_nonneg π)]

/-- **The exchange.**  A diffeomorphism of the plane that commutes with the lattice up to the
quarter turn fixes the origin, exchanges the two families of lattice lines, and is the identity
modulo the lattice off a closed set of points as near the lines as wanted. -/
theorem exists_torusSwap {ε : ℝ} (hε : 0 < ε) :
    ∃ (E : (ℝ × ℝ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ)) (C : Set (ℝ × ℝ)),
      E 0 = 0 ∧
      (∀ p v, IsLatticeVector v → IsLatticeVector (E (p + v) - E p)) ∧
      (∀ p v, IsLatticeVector v → IsLatticeVector (E.symm (p + v) - E.symm p)) ∧
      (∀ p : ℝ × ℝ, (∃ m : ℤ, (E p).1 = m * (2 * π)) ↔ ∃ n : ℤ, p.2 = n * (2 * π)) ∧
      (∀ p : ℝ × ℝ, (∃ m : ℤ, (E p).2 = m * (2 * π)) ↔ ∃ n : ℤ, p.1 = n * (2 * π)) ∧
      IsClosed C ∧ C ⊆ cross ε ∧ ∀ p ∉ C, IsLatticeVector (E p - p) := by
  obtain ⟨k, hsub⟩ := exists_squashBoth_subset_cross hε
  have hκ := squashBoth_apply k
  generalize squashBoth k = κ at hκ hsub
  have hκadd : ∀ p v, IsLatticeVector v → κ (p + v) = κ p + v := by
    rintro p _ ⟨m, n, rfl⟩
    simp only [hκ, Prod.fst_add, Prod.snd_add, squashFactor_add_turns, squash_add_turns,
      Prod.mk_add_mk]
  have hκiadd : ∀ p v, IsLatticeVector v → κ.symm (p + v) = κ.symm p + v := fun p v hv =>
    κ.injective <| by
      show κ (κ.symm (p + v)) = κ (κ.symm p + v)
      rw [κ.apply_symm_apply, hκadd _ _ hv, κ.apply_symm_apply]
  have hline : ∀ (a x : ℝ), 0 < a → ((∃ m : ℤ, squash a x = m * (2 * π)) ↔
      ∃ m : ℤ, x = m * (2 * π)) := by
    have key : ∀ (a : ℝ) (m : ℤ), squash a (m * (2 * π)) = m * (2 * π) := fun a m => by
      simpa [mul_assoc, mul_comm, mul_left_comm] using squash_int_mul_pi a (m * 2)
    intro a x ha
    refine exists_congr fun m => ⟨fun h => ?_, fun h => h ▸ key a m⟩
    rw [← squash_inv ha x, h, key]
  have hκ1 : ∀ p : ℝ × ℝ, (∃ m : ℤ, (κ p).1 = m * (2 * π)) ↔ ∃ m : ℤ, p.1 = m * (2 * π) :=
    fun p => by rw [hκ]; exact hline _ _ (squashFactor_pos _ _)
  have hκ2 : ∀ p : ℝ × ℝ, (∃ m : ℤ, (κ p).2 = m * (2 * π)) ↔ ∃ m : ℤ, p.2 = m * (2 * π) :=
    fun p => by rw [hκ]; exact hline _ _ (squashFactor_pos _ _)
  -- the undone quarter turn
  set τ := centreTurnDiffeomorph (-(π / 2))
  have hτ : ∀ p, τ p = centreTurn (-(π / 2)) p := fun p => rfl
  have hτi : ∀ p, τ.symm p = centreTurn (-(-(π / 2))) p := fun p => rfl
  have hR : ∀ p : ℝ × ℝ, quarterTurn p = (-p.2, p.1) := fun p => rfl
  have hRi : ∀ p : ℝ × ℝ, quarterTurn.symm p = (p.2, -p.1) := fun p =>
    quarterTurn.injective (by
      show quarterTurn (quarterTurn.symm p) = quarterTurn (p.2, -p.1)
      rw [quarterTurn.apply_symm_apply, hR]; simp)
  have hτadd : ∀ (θ : ℝ) p v, IsLatticeVector v → centreTurn θ (p + v) = centreTurn θ p + v :=
    fun θ p v hv => by simp only [centreTurn, cellPoint_add hv]; abel
  have hzero : ∀ m : ℤ, toIcoMod Real.two_pi_pos 0 (m * (2 * π)) = 0 := fun m => by
    rw [toIcoMod_eq_iff]
    exact ⟨⟨le_rfl, by positivity⟩, m, by simp⟩
  have hfix : ∀ p : ℝ × ℝ, (∃ m : ℤ, p.1 = m * (2 * π)) ∨ (∃ m : ℤ, p.2 = m * (2 * π)) →
      τ p = p := by
    intro p h
    have h4 : 4 ≤ (cellPoint p).1 ^ 2 + (cellPoint p).2 ^ 2 := four_le_sq_cellPoint <| by
      rcases h with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact Or.inl (by simp [cellPoint, hm, hzero, abs_of_pos Real.pi_pos])
      · exact Or.inr (by simp [cellPoint, hm, hzero, abs_of_pos Real.pi_pos])
    simp [hτ, centreTurn, discTurn_of_le h4]
  have hτline : ∀ p : ℝ × ℝ, ((∃ m : ℤ, (τ p).1 = m * (2 * π)) ↔ ∃ m : ℤ, p.1 = m * (2 * π)) ∧
      ((∃ m : ℤ, (τ p).2 = m * (2 * π)) ↔ ∃ m : ℤ, p.2 = m * (2 * π)) := fun p => by
    refine ⟨⟨fun h => ?_, fun h => by rwa [hfix p (Or.inl h)]⟩,
      ⟨fun h => ?_, fun h => by rwa [hfix p (Or.inr h)]⟩⟩
    · have e : τ p = p := τ.injective (hfix _ (Or.inl h))
      rwa [e] at h
    · have e : τ p = p := τ.injective (hfix _ (Or.inr h))
      rwa [e] at h
  set E := ((κ.symm.trans τ).trans quarterTurn).trans κ
  have hE : ∀ p, E p = κ (quarterTurn (τ (κ.symm p))) := fun p => rfl
  have hEi : ∀ p, E.symm p = κ (τ.symm (quarterTurn.symm (κ.symm p))) := fun p => rfl
  have hRlat : ∀ {v : ℝ × ℝ}, IsLatticeVector v →
      IsLatticeVector (-v.2, v.1) ∧ IsLatticeVector (v.2, -v.1) := by
    rintro _ ⟨m, n, rfl⟩
    exact ⟨⟨-n, m, by simp⟩, ⟨n, -m, by simp⟩⟩
  refine ⟨E, κ '' awayFromCentres, ?_, fun p v hv => ?_,
    fun p v hv => ?_, fun p => ?_, fun p => ?_, ?_, ?_, fun p hp => ?_⟩
  · have h0 : κ 0 = 0 := by simp [hκ, squash]
    have h0' : κ.symm 0 = 0 := κ.injective (by
      show κ (κ.symm 0) = κ 0
      rw [κ.apply_symm_apply, h0])
    rw [hE, h0', hfix 0 (Or.inl ⟨0, by simp⟩), hR, Prod.fst_zero, Prod.snd_zero, neg_zero]
    exact h0
  · have e : E (p + v) = E p + (-v.2, v.1) := by
      simp only [hE, hκiadd _ _ hv, hτ, hτadd _ _ _ hv, hR, Prod.fst_add, Prod.snd_add, neg_add]
      exact hκadd (_, _) _ (hRlat hv).1
    rw [e, add_sub_cancel_left]
    exact (hRlat hv).1
  · have e : E.symm (p + v) = E.symm p + (v.2, -v.1) := by
      simp only [hEi, hτi, hκiadd _ _ hv, hRi, Prod.fst_add, Prod.snd_add, neg_add]
      rw [← Prod.mk_add_mk, hτadd _ _ _ (hRlat hv).2, hκadd _ _ (hRlat hv).2]
    rw [e, add_sub_cancel_left]
    exact (hRlat hv).2
  · rw [hE, hκ1, hR]
    refine Iff.trans ?_ ((hτline _).2.trans ((hκ2 _).symm.trans (by rw [κ.apply_symm_apply])))
    exact ⟨fun ⟨m, hm⟩ => ⟨-m, by simp only at hm ⊢; push_cast; linarith⟩,
      fun ⟨m, hm⟩ => ⟨-m, by simp only at hm ⊢; push_cast; linarith⟩⟩
  · rw [hE, hκ2, hR]
    exact (hτline _).1.trans ((hκ1 _).symm.trans (by rw [κ.apply_symm_apply]))
  · exact κ.toHomeomorph.isClosedMap _ isClosed_awayFromCentres
  · exact hsub
  · rw [hE]
    set q := κ.symm p
    have hq : (cellPoint q).1 ^ 2 + (cellPoint q).2 ^ 2 < 1 := by
      by_contra h
      exact hp ⟨q, not_lt.1 h, κ.apply_symm_apply p⟩
    have hone : discCutoff ((cellPoint q).1 ^ 2 + (cellPoint q).2 ^ 2) = 1 :=
      discCutoff.one_of_mem_closedBall (by
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, discCutoff]
        rw [abs_of_nonneg (by positivity)]
        exact hq.le)
    obtain ⟨m, n, hmn⟩ := isLatticeVector_cellPoint q
    have e1 := congrArg Prod.fst hmn
    have e2 := congrArg Prod.snd hmn
    simp only [Prod.fst_sub, Prod.snd_sub] at e1 e2
    have : IsLatticeVector (quarterTurn (τ q) - q) := by
      refine ⟨-n - 1 - m, m - n, ?_⟩
      rw [hR, hτ, centreTurn, discTurn, hone]
      simp only [mul_one, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      refine Prod.ext ?_ ?_ <;> simp <;> linarith
    set w := quarterTurn (τ q) - q
    rw [show quarterTurn (τ q) = q + w from (add_sub_cancel q _).symm, hκadd q w this,
      κ.apply_symm_apply, add_sub_cancel_left]
    exact this

end FloerTheory.AbsoluteGrading

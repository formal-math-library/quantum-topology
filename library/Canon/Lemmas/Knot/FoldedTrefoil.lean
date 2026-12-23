/-
The preimage of the trefoil curve under a fold of space: a knotted curve that bounds a disc in the
four-ball.
-/
import Canon.Lemmas.Knot.SeifertDisc
import Canon.Lemmas.Knot.SeifertIsotopy
import Canon.Lemmas.Knot.SpunDisc
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# A knotted curve that bounds a disc in the four-ball

The first coordinate of the trefoil curve `t ↦ ((2 + cos 3t) cos 2t, (2 + cos 3t) sin 2t, sin 3t)`
is a polynomial `X(cos t)`.  Put `x₀ = X(24 / 25) = 21894742 / 9765625`.  The plane `x = x₀` meets
the trefoil curve in the two points with `cos t = 24 / 25`, and the part of the curve in the
half-space `x ≤ x₀` is the arc `cos t ≤ 24 / 25`.

The fold `(u, y, z) ↦ (x₀ - u², y, z)` maps each of the half-spaces `u ≥ 0` and `u ≤ 0`
homeomorphically onto the half-space `x ≤ x₀`.  The preimage of the trefoil curve under the fold
is a smooth knot, the *folded trefoil* `Knot.foldedTrefoil`: a copy of the arc together with its
mirror image in the plane `u = 0`.  It has the parametrization
`s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))` for a smooth profile `P` with `P₀ > 0`, so by
`Knot.isSliceSurface_spunDisc` it bounds a smooth disc in the four-ball.

The folded trefoil is knotted.  The two loops of `Canon.Lemmas.Knot.TrefoilLoops` in the
complement of the trefoil curve, which do not commute up to homotopy, lie in the half-space
`x ≤ x₀`; the inverse of the fold on the half-space `u ≥ 0` lifts them to loops in the complement
of the folded trefoil, and the fold maps the lifts back.  Hence the lifts do not commute, whereas
the fundamental group of the complement of a plane circle is commutative.

## Main definitions and results

* `Knot.FoldedTrefoil.fold`, `Knot.FoldedTrefoil.curve`, `Knot.FoldedTrefoil.fold_curve`,
  `Knot.FoldedTrefoil.fold_mem_range_iff`: the fold, the curve, and the fact that the image of the
  curve is the preimage of the trefoil curve under the fold.
* `Knot.foldedTrefoil`: the knot.
* `Knot.isSliceSurface_foldedTrefoil`: it has a slice surface of genus zero.
* `Knot.FoldedTrefoil.exists_mul_ne_mul_fundamentalGroup_compl_range_curve`: the fundamental group
  of its complement is not commutative.
* `Knot.not_isotopic_foldedTrefoil_unknot`, `Knot.not_isotopic_foldedTrefoil_toSphere_unknot`: it
  is not isotopic to the unknot, in `ℝ³` and in the three-sphere.
* `Knot.not_isSeifertSurface_foldedTrefoil_disc`,
  `Knot.not_isSeifertSurface_foldedTrefoil_toSphere_disc`: it bounds no disc in `ℝ³` and no disc
  in the three-sphere.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Knot

namespace FoldedTrefoil

/-! ### The profile -/

/-- The position `x₀` of the plane along which the trefoil curve is cut: the value at `24 / 25`
of the polynomial `X(c) = (2 + 4c³ - 3c)(2c² - 1)`, the first coordinate of the trefoil curve as a
function of `c = cos t`. -/
def level : ℝ := 21894742 / 9765625

/-- The cosine of the parameter `t` of the trefoil curve as a function of `a = cos s`, where `s`
is the parameter of the folded curve: `cos (t / 2) = √(49 / 50) a`. -/
def cosT (a : ℝ) : ℝ := 49 / 25 * a ^ 2 - 1

/-- The sine of the parameter `t` of the trefoil curve as a function of `a = cos s`, where `s` is
the parameter of the folded curve: `cos (t / 2) = √(49 / 50) a`. -/
def sinT (a : ℝ) : ℝ := 2 * (√(49 / 50) * a) * √(1 - 49 / 50 * a ^ 2)

/-- The quartic `G` with `x₀ - X(c) = (24 / 25 - c) G(c)`. -/
def quartic (c : ℝ) : ℝ :=
  8 * c ^ 4 + 192 / 25 * c ^ 3 - 1642 / 625 * c ^ 2 + 23092 / 15625 * c + 1726083 / 390625

/-- The quartic is positive. -/
theorem quartic_pos (c : ℝ) : 0 < quartic c := by
  unfold quartic
  nlinarith [sq_nonneg (c ^ 2 + 12 / 25 * c - 1 / 2), sq_nonneg (c + 3 / 4)]

/-- The first coordinate `X(c)` of the trefoil curve is below the level `x₀` exactly for
`c < 24 / 25`: the difference is `(24 / 25 - c) G(c)`, with `G` positive. -/
theorem level_sub (c : ℝ) :
    level - (2 + (4 * c ^ 3 - 3 * c)) * (2 * c ^ 2 - 1) = (24 / 25 - c) * quartic c := by
  unfold level quartic
  ring

/-- The square of the constant `√(49 / 50)`. -/
theorem sqrt_sq_eq : √(49 / 50 : ℝ) ^ 2 = 49 / 50 := Real.sq_sqrt (by norm_num)

/-- The constant `√(49 / 50)` is positive. -/
theorem sqrt_pos : 0 < √(49 / 50 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The constant `√(49 / 50)` is less than one. -/
theorem sqrt_lt_one : √(49 / 50 : ℝ) < 1 := by
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The number `√(49 / 50) cos s` lies strictly between `-1` and `1`. -/
theorem sqrt_mul_cos_mem (s : ℝ) : √(49 / 50) * Real.cos s ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := sqrt_pos
  have h2 := sqrt_lt_one
  have h3 := Real.neg_one_le_cos s
  have h4 := Real.cos_le_one s
  constructor <;> nlinarith

/-- The profile of the folded curve: the curve `a ↦ (√(x₀ - x) / √(1 - a²), y, z)`, where
`(x, y, z)` is the point of the trefoil curve with parameter `t`, `cos (t / 2) = √(49 / 50) a`. -/
def profile (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[7 / 5 * √(quartic (cosT a)), (2 + (4 * cosT a ^ 3 - 3 * cosT a)) * (2 * sinT a * cosT a),
    sinT a * (4 * cosT a ^ 2 - 1)]

/-- The first coordinate of the profile. -/
theorem profile_apply_zero (a : ℝ) : profile a 0 = 7 / 5 * √(quartic (cosT a)) := rfl

/-- The second coordinate of the profile. -/
theorem profile_apply_one (a : ℝ) :
    profile a 1 = (2 + (4 * cosT a ^ 3 - 3 * cosT a)) * (2 * sinT a * cosT a) := rfl

/-- The third coordinate of the profile. -/
theorem profile_apply_two (a : ℝ) : profile a 2 = sinT a * (4 * cosT a ^ 2 - 1) := rfl

/-- The first coordinate of the profile is positive. -/
theorem profile_pos (a : ℝ) : 0 < profile a 0 := by
  rw [profile_apply_zero]
  have := Real.sqrt_pos.2 (quartic_pos (cosT a))
  positivity

/-- The function `cosT` is smooth. -/
theorem contDiff_cosT : ContDiff ℝ ∞ cosT := by
  unfold cosT
  fun_prop

/-- The function `sinT` is smooth on a neighbourhood of `[-1, 1]`. -/
theorem contDiffOn_sinT : ContDiffOn ℝ ∞ sinT (Ioo (-(101 / 100)) (101 / 100)) := by
  unfold sinT
  refine ContDiffOn.mul (by fun_prop) (ContDiffOn.sqrt (by fun_prop) ?_)
  intro a ha
  have : a ^ 2 < (101 / 100) ^ 2 := by nlinarith [ha.1, ha.2]
  nlinarith

/-- The profile is smooth on a neighbourhood of `[-1, 1]`. -/
theorem contDiffOn_profile : ContDiffOn ℝ ∞ profile (Ioo (-(101 / 100)) (101 / 100)) := by
  have hc : ContDiffOn ℝ ∞ cosT (Ioo (-(101 / 100)) (101 / 100)) := contDiff_cosT.contDiffOn
  have hs := contDiffOn_sinT
  rw [contDiffOn_euclidean]
  intro i
  fin_cases i
  · show ContDiffOn ℝ ∞ (fun a => 7 / 5 * √(quartic (cosT a))) _
    refine (ContDiff.mul contDiff_const (ContDiff.sqrt ?_ fun a => (quartic_pos _).ne')).contDiffOn
    unfold quartic cosT
    fun_prop
  · show ContDiffOn ℝ ∞
      (fun a => (2 + (4 * cosT a ^ 3 - 3 * cosT a)) * (2 * sinT a * cosT a)) _
    exact (contDiffOn_const.add ((contDiffOn_const.mul (hc.pow 3)).sub
      (contDiffOn_const.mul hc))).mul ((contDiffOn_const.mul hs).mul hc)
  · show ContDiffOn ℝ ∞ (fun a => sinT a * (4 * cosT a ^ 2 - 1)) _
    exact hs.mul ((contDiffOn_const.mul (hc.pow 2)).sub contDiffOn_const)

/-! ### The folded curve -/

/-- The folded curve `s ↦ (P₀(cos s) sin s, P₁(cos s), P₂(cos s))`, where `P` is the profile. -/
def curve (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[profile (Real.cos s) 0 * Real.sin s, profile (Real.cos s) 1, profile (Real.cos s) 2]

/-- The first coordinate of the folded curve. -/
theorem curve_apply_zero (s : ℝ) : curve s 0 = profile (Real.cos s) 0 * Real.sin s := rfl

/-- The second coordinate of the folded curve. -/
theorem curve_apply_one (s : ℝ) : curve s 1 = profile (Real.cos s) 1 := rfl

/-- The third coordinate of the folded curve. -/
theorem curve_apply_two (s : ℝ) : curve s 2 = profile (Real.cos s) 2 := rfl

/-- The parameter `t = 2 arccos (√(49 / 50) cos s)` of the point of the trefoil curve under the
point of the folded curve with parameter `s`. -/
def param (s : ℝ) : ℝ := 2 * Real.arccos (√(49 / 50) * Real.cos s)

/-- The cosine of the parameter of the trefoil curve. -/
theorem cos_param (s : ℝ) : Real.cos (param s) = cosT (Real.cos s) := by
  have hm := sqrt_mul_cos_mem s
  unfold param cosT
  rw [Real.cos_two_mul, Real.cos_arccos hm.1.le hm.2.le]
  linear_combination 2 * Real.cos s ^ 2 * sqrt_sq_eq

/-- The sine of the parameter of the trefoil curve. -/
theorem sin_param (s : ℝ) : Real.sin (param s) = sinT (Real.cos s) := by
  have hm := sqrt_mul_cos_mem s
  unfold param sinT
  rw [Real.sin_two_mul, Real.sin_arccos, Real.cos_arccos hm.1.le hm.2.le, mul_pow, sqrt_sq_eq]
  ring

/-- The parameter of the trefoil curve stays strictly between `0` and `2π`. -/
theorem param_mem (s : ℝ) : param s ∈ Ioo 0 (2 * Real.pi) := by
  have hm := sqrt_mul_cos_mem s
  have h1 := Real.arccos_pos.2 hm.2
  have h2 := Real.arccos_lt_pi.2 hm.1
  unfold param
  constructor <;> linarith

/-- The fold `(u, y, z) ↦ (x₀ - u², y, z)` of space along the plane `u = 0`. -/
def fold (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[level - p 0 ^ 2, p 1, p 2]

/-- The first coordinate of the fold. -/
theorem fold_apply_zero (p : EuclideanSpace ℝ (Fin 3)) : fold p 0 = level - p 0 ^ 2 := rfl

/-- The second coordinate of the fold. -/
theorem fold_apply_one (p : EuclideanSpace ℝ (Fin 3)) : fold p 1 = p 1 := rfl

/-- The third coordinate of the fold. -/
theorem fold_apply_two (p : EuclideanSpace ℝ (Fin 3)) : fold p 2 = p 2 := rfl

/-- **The fold maps the folded curve to the trefoil curve.** -/
theorem fold_curve (s : ℝ) : fold (curve s) = trefoilCurve (param s) := by
  have hc := cos_param s
  have hs := sin_param s
  have h1 := Real.sin_sq_add_cos_sq (param s)
  ext i
  fin_cases i
  · show level - (profile (Real.cos s) 0 * Real.sin s) ^ 2
      = (2 + Real.cos (3 * param s)) * Real.cos (2 * param s)
    rw [Real.cos_three_mul, Real.cos_two_mul, hc, profile_apply_zero, mul_pow, mul_pow,
      Real.sq_sqrt (quartic_pos _).le]
    have h2 := level_sub (cosT (Real.cos s))
    have h3 := Real.sin_sq_add_cos_sq s
    have h4 : 24 / 25 - cosT (Real.cos s) = 49 / 25 * Real.sin s ^ 2 := by
      unfold cosT
      linarith
    rw [h4] at h2
    linear_combination h2
  · show profile (Real.cos s) 1 = (2 + Real.cos (3 * param s)) * Real.sin (2 * param s)
    rw [Real.cos_three_mul, Real.sin_two_mul, hc, hs, profile_apply_one]
  · show profile (Real.cos s) 2 = Real.sin (3 * param s)
    rw [Real.sin_three_mul, profile_apply_two, ← hs, ← hc]
    linear_combination 4 * Real.sin (param s) * h1

/-- The folded curve is smooth. -/
theorem contDiff_curve : ContDiff ℝ ∞ curve := by
  have hP : ContDiff ℝ ∞ (fun s : ℝ => profile (Real.cos s)) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have hmem : Real.cos s ∈ Ioo (-(101 / 100 : ℝ)) (101 / 100) :=
      ⟨by linarith [Real.neg_one_le_cos s], by linarith [Real.cos_le_one s]⟩
    exact (contDiffOn_profile.contDiffAt (isOpen_Ioo.mem_nhds hmem)).comp s
      Real.contDiff_cos.contDiffAt
  have hi : ∀ j, ContDiff ℝ ∞ (fun s : ℝ => profile (Real.cos s) j) :=
    fun j => contDiff_euclidean.1 hP j
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (hi 0).mul Real.contDiff_sin
  · exact hi 1
  · exact hi 2

/-- The folded curve has period `2π`. -/
theorem periodic_curve : Function.Periodic curve (2 * Real.pi) := by
  intro s
  unfold curve
  rw [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The derivative of the parameter of the trefoil curve. -/
theorem hasDerivAt_param (s : ℝ) : HasDerivAt param
    (2 * (-(1 / √(1 - (√(49 / 50) * Real.cos s) ^ 2)) * (√(49 / 50) * -Real.sin s))) s := by
  have hm := sqrt_mul_cos_mem s
  have h1 : HasDerivAt (fun s => √(49 / 50) * Real.cos s) (√(49 / 50) * -Real.sin s) s :=
    (Real.hasDerivAt_cos s).const_mul _
  exact ((Real.hasDerivAt_arccos hm.1.ne' hm.2.ne).comp s h1).const_mul 2

/-- The velocity of the folded curve vanishes nowhere: where `sin s ≠ 0` the fold is a local
diffeomorphism and the trefoil curve is regular, and where `sin s = 0` the first coordinate has
velocity `± P₀(± 1)`. -/
theorem deriv_curve_ne_zero (s : ℝ) : deriv curve s ≠ 0 := by
  intro h0
  have hd : HasDerivAt curve 0 s := by
    have := ((contDiff_curve.differentiable (by simp)) s).hasDerivAt
    rwa [h0] at this
  have hcomp := hasDerivAt_euclidean_iff.1 hd
  -- the velocity of the folded curve vanishes at `s`
  have hfold : HasDerivAt (fun s => fold (curve s)) 0 s := by
    rw [hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · exact HasDerivAt.congr_deriv (((hcomp 0).pow 2).const_sub level) (by simp)
    · exact hcomp 1
    · exact hcomp 2
  have hchain := (hasDerivAt_trefoilCurve (param s)).scomp s (hasDerivAt_param s)
  have heq : (fun s => fold (curve s)) = trefoilCurve ∘ param := funext fold_curve
  rw [heq] at hfold
  have hz := hchain.unique hfold
  have hT := deriv_trefoilCurve_ne_zero (param s)
  rw [(hasDerivAt_trefoilCurve (param s)).deriv] at hT
  have hd0 := (smul_eq_zero.1 hz).resolve_right hT
  -- hence `sin s = 0`
  have hm := sqrt_mul_cos_mem s
  have hpos : 0 < √(1 - (√(49 / 50) * Real.cos s) ^ 2) := by
    apply Real.sqrt_pos.2
    nlinarith [hm.1, hm.2]
  have hsin : Real.sin s = 0 := by
    have h2 : √(49 / 50) * Real.sin s = 0 := by
      have e : 2 * (-(1 / √(1 - (√(49 / 50) * Real.cos s) ^ 2)) * (√(49 / 50) * -Real.sin s))
          = 2 / √(1 - (√(49 / 50) * Real.cos s) ^ 2) * (√(49 / 50) * Real.sin s) := by ring
      rw [e] at hd0
      exact (mul_eq_zero.1 hd0).resolve_left (by positivity)
    exact (mul_eq_zero.1 h2).resolve_left sqrt_pos.ne'
  -- but then the first coordinate has non-zero velocity
  have hmem : Real.cos s ∈ Ioo (-(101 / 100 : ℝ)) (101 / 100) :=
    ⟨by linarith [Real.neg_one_le_cos s], by linarith [Real.cos_le_one s]⟩
  have hprof : DifferentiableAt ℝ (fun a => profile a 0) (Real.cos s) :=
    (contDiffOn_euclidean.1 contDiffOn_profile 0).contDiffAt (isOpen_Ioo.mem_nhds hmem)
      |>.differentiableAt (by simp)
  have h1 : HasDerivAt (fun s => profile (Real.cos s) 0 * Real.sin s)
      (deriv (fun a => profile a 0) (Real.cos s) * -Real.sin s * Real.sin s
        + profile (Real.cos s) 0 * Real.cos s) s :=
    (hprof.hasDerivAt.comp s (Real.hasDerivAt_cos s)).mul (Real.hasDerivAt_sin s)
  have h2 := h1.unique (hcomp 0)
  rw [hsin] at h2
  have h3 : profile (Real.cos s) 0 * Real.cos s = 0 := by simpa using h2
  have hcos : Real.cos s ≠ 0 := by
    intro hc
    have := Real.sin_sq_add_cos_sq s
    rw [hsin, hc] at this
    norm_num at this
  exact (mul_ne_zero (profile_pos _).ne' hcos) h3

/-- The folded curve is injective modulo its period. -/
theorem curve_injective {s t : ℝ} (h : curve s = curve t) :
    ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hf : trefoilCurve (param s) = trefoilCurve (param t) := by
    rw [← fold_curve, ← fold_curve, h]
  obtain ⟨k, hk⟩ := trefoilCurve_injective hf
  have hs := param_mem s
  have ht := param_mem t
  have hk0 : k = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have habs : |param s - param t| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at habs
    nlinarith [Real.two_pi_pos]
  have hpar : Real.arccos (√(49 / 50) * Real.cos s) = Real.arccos (√(49 / 50) * Real.cos t) := by
    rw [hk0] at hk
    unfold param at hk
    simp only [Int.cast_zero, zero_mul] at hk
    linarith
  have hcos : Real.cos s = Real.cos t :=
    mul_left_cancel₀ sqrt_pos.ne' (Real.arccos_injOn
      ⟨(sqrt_mul_cos_mem s).1.le, (sqrt_mul_cos_mem s).2.le⟩
      ⟨(sqrt_mul_cos_mem t).1.le, (sqrt_mul_cos_mem t).2.le⟩ hpar)
  have hsin : Real.sin s = Real.sin t := by
    have h0 : curve s 0 = curve t 0 := by rw [h]
    rw [curve_apply_zero, curve_apply_zero, hcos] at h0
    exact mul_left_cancel₀ (profile_pos _).ne' h0
  exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcos hsin

/-! ### The image of the folded curve -/

/-- The function `sinT` is odd. -/
theorem sinT_neg (a : ℝ) : sinT (-a) = -sinT a := by
  unfold sinT
  rw [neg_sq]
  ring

/-- The function `cosT` is even. -/
theorem cosT_neg (a : ℝ) : cosT (-a) = cosT a := by
  unfold cosT
  rw [neg_sq]

/-- Every point of the unit circle with first coordinate at most `24 / 25` is
`(cosT a, sinT a)` for some `a` in `[-1, 1]`. -/
theorem exists_cosT_sinT {t : ℝ} (h : Real.cos t ≤ 24 / 25) :
    ∃ a ∈ Icc (-1 : ℝ) 1, cosT a = Real.cos t ∧ sinT a = Real.sin t := by
  have hc := Real.neg_one_le_cos t
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 5 / 7 * √(1 + Real.cos t) := ⟨_, rfl⟩
  have hsq : a₀ ^ 2 = 25 / 49 * (1 + Real.cos t) := by
    rw [ha₀, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have h0 : 0 ≤ a₀ := by
    rw [ha₀]
    positivity
  have h1 : a₀ ≤ 1 := by nlinarith
  have hcos : cosT a₀ = Real.cos t := by
    unfold cosT
    rw [hsq]
    ring
  have hsin : sinT a₀ = |Real.sin t| := by
    have hnn : 0 ≤ 1 - 49 / 50 * a₀ ^ 2 := by
      rw [hsq]
      linarith
    have e1 : sinT a₀ ^ 2 = Real.sin t ^ 2 := by
      have e : sinT a₀ ^ 2 = 4 * √(49 / 50) ^ 2 * a₀ ^ 2 * √(1 - 49 / 50 * a₀ ^ 2) ^ 2 := by
        unfold sinT
        ring
      rw [e, sqrt_sq_eq, Real.sq_sqrt hnn, hsq]
      have := Real.sin_sq_add_cos_sq t
      linear_combination (-1 : ℝ) * this
    have e2 : 0 ≤ sinT a₀ :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg sqrt_pos.le h0)) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq e2, e1, Real.sqrt_sq_eq_abs]
  rcases le_total 0 (Real.sin t) with hs | hs
  · exact ⟨a₀, ⟨by linarith, h1⟩, hcos, by rw [hsin, abs_of_nonneg hs]⟩
  · exact ⟨-a₀, ⟨by linarith, by linarith⟩, by rw [cosT_neg, hcos],
      by rw [sinT_neg, hsin, abs_of_nonpos hs, neg_neg]⟩

/-- A point that the fold maps to the trefoil curve lies on the folded curve. -/
theorem mem_range_curve_of_fold {p : EuclideanSpace ℝ (Fin 3)}
    (h : fold p ∈ range trefoilCurve) : p ∈ range curve := by
  obtain ⟨t, ht⟩ := h
  have h0 : level - p 0 ^ 2 = (2 + Real.cos (3 * t)) * Real.cos (2 * t) := by
    rw [← fold_apply_zero, ← ht]
    rfl
  have h1 : p 1 = (2 + Real.cos (3 * t)) * Real.sin (2 * t) := by
    rw [← fold_apply_one, ← ht]
    rfl
  have h2 : p 2 = Real.sin (3 * t) := by
    rw [← fold_apply_two, ← ht]
    rfl
  rw [Real.cos_three_mul, Real.cos_two_mul] at h0
  have hlev := level_sub (Real.cos t)
  have hq := quartic_pos (Real.cos t)
  have hct : Real.cos t ≤ 24 / 25 := by
    by_contra hlt
    push Not at hlt
    have : (24 / 25 - Real.cos t) * quartic (Real.cos t) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) hq
    nlinarith [sq_nonneg (p 0)]
  obtain ⟨a, ha, hca, hsa⟩ := exists_cosT_sinT hct
  have hp0 : p 0 ^ 2 = profile a 0 ^ 2 * (1 - a ^ 2) := by
    rw [profile_apply_zero, mul_pow, Real.sq_sqrt (quartic_pos _).le, hca]
    have hc : 49 / 25 * a ^ 2 - 1 = Real.cos t := hca
    linear_combination (-1 : ℝ) * h0 + hlev + quartic (Real.cos t) * hc
  have hsq1 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  obtain ⟨s, hcos, hs0⟩ : ∃ s, Real.cos s = a ∧ profile a 0 * Real.sin s = p 0 := by
    have e : (profile a 0 * √(1 - a ^ 2)) ^ 2 = p 0 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hsq1, hp0]
    have hnn : 0 ≤ profile a 0 * √(1 - a ^ 2) :=
      mul_nonneg (profile_pos a).le (Real.sqrt_nonneg _)
    rcases le_total 0 (p 0) with hp | hp
    · refine ⟨Real.arccos a, Real.cos_arccos ha.1 ha.2, ?_⟩
      rw [Real.sin_arccos]
      exact (sq_eq_sq₀ hnn hp).1 e
    · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha.1 ha.2], ?_⟩
      rw [Real.sin_neg, Real.sin_arccos, mul_neg]
      have : profile a 0 * √(1 - a ^ 2) = -p 0 :=
        (sq_eq_sq₀ hnn (by linarith)).1 (by rw [e]; ring)
      linarith
  refine ⟨s, ?_⟩
  ext i
  fin_cases i
  · show profile (Real.cos s) 0 * Real.sin s = p 0
    rw [hcos, hs0]
  · show profile (Real.cos s) 1 = p 1
    rw [hcos, profile_apply_one, hca, hsa, h1, Real.cos_three_mul, Real.sin_two_mul]
  · show profile (Real.cos s) 2 = p 2
    rw [hcos, profile_apply_two, hca, hsa, h2, Real.sin_three_mul]
    linear_combination 4 * Real.sin t * Real.sin_sq_add_cos_sq t

/-- **The image of the folded curve is the preimage of the trefoil curve under the fold.** -/
theorem fold_mem_range_iff {p : EuclideanSpace ℝ (Fin 3)} :
    fold p ∈ range trefoilCurve ↔ p ∈ range curve :=
  ⟨mem_range_curve_of_fold, by rintro ⟨s, rfl⟩; exact ⟨param s, (fold_curve s).symm⟩⟩

/-! ### The complement -/

/-- The inverse `(x, y, z) ↦ (√(x₀ - x), y, z)` of the fold on the half-space `u ≥ 0`. -/
def unfold (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(level - p 0), p 1, p 2]

/-- The fold undoes `unfold` on the half-space `x ≤ x₀`. -/
theorem fold_unfold {p : EuclideanSpace ℝ (Fin 3)} (h : p 0 ≤ level) : fold (unfold p) = p := by
  ext i
  fin_cases i
  · show level - √(level - p 0) ^ 2 = p 0
    rw [Real.sq_sqrt (by linarith)]
    ring
  · rfl
  · rfl

/-- The map `unfold` sends the points of the half-space `x ≤ x₀` off the trefoil curve to
points off the folded curve. -/
theorem unfold_not_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∉ range trefoilCurve)
    (h : p 0 ≤ level) : unfold p ∉ range curve := fun hmem => by
  have := fold_mem_range_iff.2 hmem
  rw [fold_unfold h] at this
  exact hp this

/-- The fold is continuous. -/
theorem continuous_fold : Continuous fold := by
  unfold fold
  fun_prop

/-- The map `unfold` is continuous. -/
theorem continuous_unfold : Continuous unfold := by
  unfold unfold
  fun_prop

/-- The fold, as a map of the complement of the folded curve to the complement of the trefoil
curve. -/
def foldCompl : C(↥(range curve)ᶜ, ↥(range trefoilCurve)ᶜ) where
  toFun q := ⟨fold q.1, fun h => q.2 (mem_range_curve_of_fold h)⟩
  continuous_toFun := (continuous_fold.comp continuous_subtype_val).subtype_mk _

/-- The lift by `unfold` of a path in the complement of the trefoil curve that stays in the
half-space `x ≤ x₀`: a path in the complement of the folded curve. -/
def liftPath {a b : ↥(range trefoilCurve)ᶜ} (γ : Path a b) (h : ∀ s, (γ s).1 0 ≤ level) :
    Path (X := ↥(range curve)ᶜ) ⟨unfold a.1, unfold_not_mem a.2 (by simpa using h 0)⟩
      ⟨unfold b.1, unfold_not_mem b.2 (by simpa using h 1)⟩ where
  toFun s := ⟨unfold (γ s).1, unfold_not_mem (γ s).2 (h s)⟩
  continuous_toFun :=
    (continuous_unfold.comp (continuous_subtype_val.comp γ.continuous)).subtype_mk _
  source' := by simp
  target' := by simp

/-- The fold maps the lift of a path back to the path. -/
theorem foldCompl_liftPath {a b : ↥(range trefoilCurve)ᶜ} (γ : Path a b)
    (h : ∀ s, (γ s).1 0 ≤ level) (s : unitInterval) : foldCompl (liftPath γ h s) = γ s :=
  Subtype.ext (fold_unfold (h s))

/-- The level `x₀` is greater than two. -/
theorem two_lt_level : 2 < level := by
  unfold level
  norm_num

/-- The loop around the outside of the torus stays in the half-space `x ≤ x₀`. -/
theorem betaPath_le (s : unitInterval) : (TrefoilComplement.betaPath s).1 0 ≤ level := by
  show TrefoilComplement.betaFun s 0 ≤ level
  rw [TrefoilComplement.betaFun, TrefoilComplement.pt_apply_zero]
  linarith [Real.cos_le_one (2 * Real.pi * s), two_lt_level]

/-- The loop through the core circle of the torus stays in the half-space `x ≤ x₀`. -/
theorem corePath_le (s : unitInterval) : (TrefoilComplement.corePath s).1 0 ≤ level := by
  have hmem : TrefoilComplement.corePath s ∈ range TrefoilComplement.corePath := mem_range_self s
  unfold TrefoilComplement.corePath at hmem
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at hmem
  have hg : ∀ u : unitInterval, (TrefoilComplement.gammaPath u).1 0 ≤ level := by
    intro u
    show TrefoilComplement.gammaFun u 0 ≤ level
    rw [TrefoilComplement.gammaFun, TrefoilComplement.pt_apply_zero]
    linarith [u.2.1, two_lt_level]
  rcases hmem with (⟨u, hu⟩ | ⟨u, hu⟩) | ⟨u, hu⟩
  · rw [show TrefoilComplement.corePath s = TrefoilComplement.gammaPath u from hu.symm]
    exact hg u
  · rw [show TrefoilComplement.corePath s = TrefoilComplement.alphaPath u from hu.symm]
    show TrefoilComplement.alphaFun u 0 ≤ level
    rw [TrefoilComplement.alphaFun, TrefoilComplement.pt_apply_zero]
    linarith [Real.neg_one_le_cos (2 * Real.pi * u), two_lt_level]
  · rw [show TrefoilComplement.corePath s = TrefoilComplement.gammaPath u from hu.symm]
    exact hg u

/-- Two loops in the complement of the trefoil curve that run through the points of the two
loops of `Canon.Lemmas.Knot.TrefoilLoops` do not commute up to homotopy. -/
theorem not_homotopic_trans_of_apply_eq {y : TrefoilComplement.Compl} (p q : Path y y)
    (hp : ∀ s, p s = TrefoilComplement.corePath s)
    (hq : ∀ s, q s = TrefoilComplement.betaPath s) :
    ¬ (p.trans q).Homotopic (q.trans p) := by
  have hy : y = TrefoilComplement.origin := by
    have := hp 0
    simpa using this
  subst hy
  have e1 : p = TrefoilComplement.corePath := Path.ext (funext hp)
  have e2 : q = TrefoilComplement.betaPath := Path.ext (funext hq)
  rw [e1, e2]
  exact TrefoilComplement.not_homotopic_core_beta

/-- **The fundamental group of the complement of the folded curve is not commutative.** -/
theorem exists_mul_ne_mul_fundamentalGroup_compl_range_curve :
    ∃ (x : ↥(range curve)ᶜ) (p q : FundamentalGroup ↥(range curve)ᶜ x), p * q ≠ q * p := by
  refine ⟨⟨unfold TrefoilComplement.origin.1,
    unfold_not_mem TrefoilComplement.origin.2 (by simpa using corePath_le 0)⟩, ?_⟩
  by_contra h
  push Not at h
  have hcomm := FundamentalGroup.mul_comm_iff_homotopic.1 h
    (liftPath TrefoilComplement.corePath corePath_le)
    (liftPath TrefoilComplement.betaPath betaPath_le)
  have hmap := hcomm.map foldCompl
  rw [Path.map_trans, Path.map_trans] at hmap
  exact not_homotopic_trans_of_apply_eq _ _ (foldCompl_liftPath _ corePath_le)
    (foldCompl_liftPath _ betaPath_le) hmap

end FoldedTrefoil

open FoldedTrefoil

/-! ### The knot -/

/-- The folded trefoil: the knot of `ℝ³` whose points `(u, y, z)` are those for which
`(x₀ - u², y, z)` lies on the trefoil curve, where `x₀ = 21894742 / 9765625`
(`Knot.carrier_foldedTrefoil_eq_preimage`).  It consists of a copy of the arc `x ≤ x₀` of the
trefoil curve and of the mirror image of this copy in the plane `u = 0`. -/
def foldedTrefoil : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Link.ofContDiff (fun _ => curve) (fun _ => contDiff_curve) (fun _ => periodic_curve)
    (fun _ => deriv_curve_ne_zero)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, curve_injective h⟩)

/-- The parametrization of the folded trefoil. -/
theorem foldedTrefoil_apply (i : Fin 1) (s : ℝ) : foldedTrefoil i s = curve s := rfl

/-- The image of the folded trefoil is the image of the folded curve. -/
theorem carrier_foldedTrefoil : foldedTrefoil.carrier = Set.range curve := by
  ext x
  simp only [Link.carrier, mem_iUnion, mem_range]
  exact ⟨fun ⟨_, t, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩

/-- The image of the folded trefoil is the preimage of the image of the left trefoil under the
fold `(u, y, z) ↦ (x₀ - u², y, z)`. -/
theorem carrier_foldedTrefoil_eq_preimage :
    foldedTrefoil.carrier =
      {p | !₂[21894742 / 9765625 - p 0 ^ 2, p 1, p 2] ∈ leftTrefoil.carrier} := by
  rw [carrier_foldedTrefoil, carrier_leftTrefoil_eq_range]
  ext p
  exact fold_mem_range_iff.symm

/-- **The folded trefoil bounds a disc in the four-ball.**  The image in the closed unit ball of
the disc swept by one half of the folded trefoil is a slice surface of genus zero. -/
theorem isSliceSurface_foldedTrefoil :
    IsSliceSurface foldedTrefoil.toSphere (halfSpaceToBall '' spunDisc profile) 0 :=
  isSliceSurface_spunDisc (r := 101 / 100) (by norm_num) contDiffOn_profile
    (fun a _ => profile_pos a) (fun _ => rfl)

/-- No homeomorphism of `ℝ³` maps the image of the folded trefoil onto the image of the unknot:
the two sets are not coarsely equivalent. -/
theorem not_coarseEquivalent_foldedTrefoil_unknot :
    ¬ CoarseEquivalent foldedTrefoil.carrier unknot.carrier := by
  rw [carrier_foldedTrefoil, carrier_unknot_eq_range]
  rintro ⟨φ, hφ⟩
  have h : φ '' (Set.range curve)ᶜ = (Set.range unknotCurve)ᶜ := by
    rw [Set.image_compl_eq φ.bijective, hφ]
  obtain ⟨x, p, q, hpq⟩ := exists_mul_ne_mul_fundamentalGroup_compl_range_curve
  exact hpq (FundamentalGroup.mul_comm_of_homeomorph
    ((φ.image (Set.range curve)ᶜ).trans (Homeomorph.setCongr h))
    mul_comm_fundamentalGroup_compl_range_unknotCurve x p q)

/-- **The folded trefoil is knotted.**  It is not isotopic to the unknot. -/
theorem not_isotopic_foldedTrefoil_unknot : ¬ foldedTrefoil.IsotopicB unknot := fun h =>
  not_coarseEquivalent_foldedTrefoil_unknot h.coarseEquivalent_carrier

/-- The folded trefoil of the three-sphere is not isotopic to the unknot of the three-sphere. -/
theorem not_isotopic_foldedTrefoil_toSphere_unknot :
    ¬ foldedTrefoil.toSphere.IsotopicB unknot.toSphere := fun h =>
  not_isotopic_foldedTrefoil_unknot (Link.isotopic_toSphere_iff.1 h)

/-- The folded trefoil bounds no disc in `ℝ³`: it has no Seifert surface of genus zero. -/
theorem not_isSeifertSurface_foldedTrefoil_disc :
    ¬ ∃ F, IsSeifertSurface foldedTrefoil F ∧ Surface.IsOfType F 0 1 0 := fun ⟨_, hF, h0⟩ =>
  not_coarseEquivalent_foldedTrefoil_unknot (hF.coarseEquivalent_unknot h0)

/-- The folded trefoil bounds no disc in the three-sphere: the knot of the three-sphere has no
Seifert surface of genus zero. -/
theorem not_isSeifertSurface_foldedTrefoil_toSphere_disc :
    ¬ ∃ G, IsSeifertSurface foldedTrefoil.toSphere G ∧ Surface.IsOfType G 0 1 0 :=
  fun ⟨_, hG, h0⟩ => by
    obtain ⟨k, F, hiso, hF, hF0⟩ := exists_isotopic_isSeifertSurface_of_toSphere hG h0
    obtain ⟨φ, hφ⟩ := hF.coarseEquivalent_unknot hF0
    obtain ⟨ψ, hψ⟩ := hiso.coarseEquivalent_carrier
    refine not_coarseEquivalent_foldedTrefoil_unknot ⟨ψ.trans φ, ?_⟩
    rw [← hφ, ← hψ, Set.image_image]
    rfl

end Knot

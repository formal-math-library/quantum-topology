/-
Bending a link of `ℝ³` onto a cylinder of large radius.
-/
import Canon.Braid.Closure
import Canon.Lemmas.Knot.AffineFamily
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Perturbation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bending a link onto a cylinder

The map that sends the point `(x, y, z)` of `ℝ³` to the point at the angle `κ x` around the third
coordinate axis, at the height `y` and at the radius `1 / κ + z` wraps the plane of the first two
coordinates around a cylinder of radius `1 / κ`.  For small `κ` it carries a link to an isotopic
link.

After the translation by `-(1 / κ, 0, 0)` the bent link is a small perturbation, in the `C^1`
sense, of the image of the link under the rotation `(x, y, z) ↦ (z, x, y)`; so the isotopy is made
of that rotation, of a small perturbation and of a translation.

## Main results

* `Knot.Link.exists_isotopic_cycleCoord`: a link of `ℝ³` is isotopic to its image under
  `(x, y, z) ↦ (z, x, y)`.
* `Knot.Link.exists_isotopic_bend`: a link of `ℝ³` is isotopic to its image on every cylinder of
  sufficiently large radius.
-/

open Real
open scoped Manifold ContDiff

namespace Knot

namespace Bend

/-- A continuous periodic real function is bounded. -/
theorem exists_abs_le_of_periodic {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hf : Continuous f)
    (hper : Function.Periodic f T) : ∃ C, ∀ t, |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun t => ?_⟩
  obtain ⟨n, hn⟩ := Perturbation.exists_int_sub_mul_mem_Ico hT t
  have h1 : f (t - n * T) = f t := hper.sub_int_mul_eq n
  rw [← h1, ← Real.norm_eq_abs]
  exact hC _ (Set.Ico_subset_Icc_self hn)

/-- The sine of `t` differs from `t` by at most `|t|³ / 6`. -/
theorem abs_sin_sub_self_le (t : ℝ) : |sin t - t| ≤ |t| ^ 3 / 6 := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 := Real.sin_lt (neg_pos.2 h)
    have h2 := Real.sin_gt_sub_cube (neg_pos.2 h)
    have h3 : 0 ≤ (-t) ^ 3 := pow_nonneg (neg_nonneg.2 h.le) 3
    rw [Real.sin_neg] at h1 h2
    rw [abs_of_neg h, abs_le]
    constructor <;> linarith
  · subst h
    simp
  · have h1 := Real.sin_lt h
    have h2 := Real.sin_gt_sub_cube h
    have h3 : 0 ≤ t ^ 3 := pow_nonneg h.le 3
    rw [abs_of_pos h, abs_le]
    constructor <;> linarith

/-- The cosine of `t` differs from `1` by at most `t² / 2`. -/
theorem abs_cos_sub_one_le (t : ℝ) : |cos t - 1| ≤ t ^ 2 / 2 := by
  rw [abs_le]
  constructor
  · linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  · linarith [Real.cos_le_one t, sq_nonneg t]

/-- The absolute value of a product is at most the product of bounds of the factors. -/
theorem abs_mul_le_mul {a b α β : ℝ} (ha : |a| ≤ α) (hb : |b| ≤ β) : |a * b| ≤ α * β := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

section Estimates

variable {κ M x z x' z' : ℝ}

/-- The two non-constant coordinates of the difference between the bent point and the rotated
point are of the order of `κ`. -/
theorem abs_bend_le (hκ : 0 < κ) (hM : 1 ≤ M) (hκM : κ * M ≤ 1) (hx : |x| ≤ M) (hz : |z| ≤ M) :
    |(1 / κ + z) * (cos (κ * x) - 1)| ≤ κ * M ^ 2 ∧
      |(1 / κ + z) * sin (κ * x) - x| ≤ 2 * (κ * M ^ 2) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hu0 : 0 ≤ κ * M := mul_nonneg hκ.le hM0
  have ht : |κ * x| ≤ κ * M := by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hx hκ.le
  have hc : |cos (κ * x) - 1| ≤ (κ * M) ^ 2 / 2 := by
    refine (abs_cos_sub_one_le _).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith
  have hd : |sin (κ * x) - κ * x| ≤ (κ * M) ^ 3 / 6 := by
    refine (abs_sin_sub_self_le _).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 3
    linarith
  have hκz : |κ * z| ≤ κ * M := by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hz hκ.le
  have hB : |1 + κ * z| ≤ 2 := by
    calc |1 + κ * z| ≤ |(1 : ℝ)| + |κ * z| := abs_add_le _ _
      _ ≤ 1 + κ * M := by rw [abs_one]; linarith
      _ ≤ 2 := by linarith
  constructor
  · have e : (1 / κ + z) * (cos (κ * x) - 1) = (1 + κ * z) * (cos (κ * x) - 1) / κ := by
      field_simp
    rw [e, abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
    calc |(1 + κ * z) * (cos (κ * x) - 1)| ≤ 2 * ((κ * M) ^ 2 / 2) := abs_mul_le_mul hB hc
      _ = κ * M ^ 2 * κ := by ring
  · have e : (1 / κ + z) * sin (κ * x) - x =
        (κ * z * (κ * x) + (1 + κ * z) * (sin (κ * x) - κ * x)) / κ := by
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hκ, div_le_iff₀ hκ]
    calc |κ * z * (κ * x) + (1 + κ * z) * (sin (κ * x) - κ * x)|
        ≤ |κ * z * (κ * x)| + |(1 + κ * z) * (sin (κ * x) - κ * x)| := abs_add_le _ _
      _ ≤ κ * M * (κ * M) + 2 * ((κ * M) ^ 3 / 6) :=
        add_le_add (abs_mul_le_mul hκz ht) (abs_mul_le_mul hB hd)
      _ ≤ 2 * (κ * M ^ 2) * κ := by
        nlinarith [mul_nonneg (sq_nonneg (κ * M)) (sub_nonneg.2 hκM), sq_nonneg (κ * M)]

/-- The derivatives of the two non-constant coordinates of the difference between the bent curve
and the rotated curve are of the order of `κ`. -/
theorem abs_bend_deriv_le (hκ : 0 < κ) (hM : 1 ≤ M) (hκM : κ * M ≤ 1) (hx : |x| ≤ M)
    (hz : |z| ≤ M) (hx' : |x'| ≤ M) (hz' : |z'| ≤ M) :
    |z' * (cos (κ * x) - 1) - (1 + κ * z) * sin (κ * x) * x'| ≤ 3 * (κ * M ^ 2) ∧
      |z' * sin (κ * x) + x' * (cos (κ * x) - 1) + κ * z * cos (κ * x) * x'|
        ≤ 3 * (κ * M ^ 2) := by
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hu0 : 0 ≤ κ * M := mul_nonneg hκ.le hM0
  have ht : |κ * x| ≤ κ * M := by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hx hκ.le
  have hc : |cos (κ * x) - 1| ≤ (κ * M) ^ 2 / 2 := by
    refine (abs_cos_sub_one_le _).trans ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith
  have hs : |sin (κ * x)| ≤ κ * M := Real.abs_sin_le_abs.trans ht
  have hcos : |cos (κ * x)| ≤ 1 := Real.abs_cos_le_one _
  have hκz : |κ * z| ≤ κ * M := by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hz hκ.le
  have hB : |1 + κ * z| ≤ 2 := by
    calc |1 + κ * z| ≤ |(1 : ℝ)| + |κ * z| := abs_add_le _ _
      _ ≤ 1 + κ * M := by rw [abs_one]; linarith
      _ ≤ 2 := by linarith
  have hMM : 0 ≤ M * (κ * M) := mul_nonneg hM0 hu0
  constructor
  · calc |z' * (cos (κ * x) - 1) - (1 + κ * z) * sin (κ * x) * x'|
        ≤ |z' * (cos (κ * x) - 1)| + |(1 + κ * z) * sin (κ * x) * x'| := abs_sub _ _
      _ ≤ M * ((κ * M) ^ 2 / 2) + 2 * (κ * M) * M :=
        add_le_add (abs_mul_le_mul hz' hc) (abs_mul_le_mul (abs_mul_le_mul hB hs) hx')
      _ ≤ 3 * (κ * M ^ 2) := by
        nlinarith [mul_nonneg hMM (sub_nonneg.2 hκM)]
  · calc |z' * sin (κ * x) + x' * (cos (κ * x) - 1) + κ * z * cos (κ * x) * x'|
        ≤ |z' * sin (κ * x) + x' * (cos (κ * x) - 1)| + |κ * z * cos (κ * x) * x'| :=
          abs_add_le _ _
      _ ≤ |z' * sin (κ * x)| + |x' * (cos (κ * x) - 1)| + |κ * z * cos (κ * x) * x'| :=
          add_le_add_left (abs_add_le _ _) _
      _ ≤ M * (κ * M) + M * ((κ * M) ^ 2 / 2) + κ * M * 1 * M :=
        add_le_add (add_le_add (abs_mul_le_mul hz' hs) (abs_mul_le_mul hx' hc))
          (abs_mul_le_mul (abs_mul_le_mul hκz hcos) hx')
      _ ≤ 3 * (κ * M ^ 2) := by
        nlinarith [mul_nonneg hMM (sub_nonneg.2 hκM)]

end Estimates

end Bend

namespace Link

open Bend

variable {l : ℕ}

/-- The cyclic permutation `(x, y, z) ↦ (z, x, y)` of the coordinates of `ℝ³`, a rotation about
the diagonal, as a continuous linear map. -/
noncomputable def cycleCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The coordinates of the image of a point under `Knot.Link.cycleCoord`. -/
theorem cycleCoord_apply (p : EuclideanSpace ℝ (Fin 3)) : cycleCoord p = !₂[p 2, p 0, p 1] := by
  ext i
  fin_cases i <;> simp [cycleCoord]

/-- Every map on the line through the identity and the cyclic permutation of the coordinates is
injective. -/
theorem injective_id_cycleCoord (u : ℝ) :
    Function.Injective
      ((1 - u) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + u • cycleCoord) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h0 : (1 - u) * v 0 + u * v 2 = 0 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) hv
    simpa [cycleCoord_apply] using h
  have h1 : (1 - u) * v 1 + u * v 0 = 0 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) hv
    simpa [cycleCoord_apply] using h
  have h2 : (1 - u) * v 2 + u * v 1 = 0 := by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) hv
    simpa [cycleCoord_apply] using h
  have hST : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + (v 0 * v 2 + v 1 * v 0 + v 2 * v 1) = 0 := by
    linear_combination (v 0 + v 2) * h0 + (v 1 + v 0) * h1 + (v 2 + v 1) * h2
  have hS : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg (v 0 + v 1 + v 2)]
  have e0 : v 0 = 0 := by
    have h : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  have e1 : v 1 = 0 := by
    have h : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  have e2 : v 2 = 0 := by
    have h : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    exact pow_eq_zero_iff two_ne_zero |>.1 h
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- A link of `ℝ³` is isotopic to its image under the rotation `(x, y, z) ↦ (z, x, y)`: the
straight line from the identity to this rotation consists of injective linear maps. -/
theorem exists_isotopic_cycleCoord
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l) :
    ∃ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
      (∀ k s, L₁ k s = !₂[L k s 2, L k s 0, L k s 1]) ∧ L.IsotopicB L₁ := by
  have hinj : Function.Injective cycleCoord := by
    have h := injective_id_cycleCoord 1
    simpa using h
  refine ⟨L.mapAffine cycleCoord hinj 0, fun k s => by simp [cycleCoord_apply], ?_⟩
  refine isotopic_of_linearFamily L L _
    (fun u => (1 - u) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + u • cycleCoord)
    (fun _ => 0) ?_ contDiff_const (fun u _ => injective_id_cycleCoord u) (fun i t => by simp)
    (fun i t => by simp)
  show ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
    (1 - p.1) • p.2 + p.1 • cycleCoord p.2
  exact ((contDiff_const.sub contDiff_fst).smul contDiff_snd).add
    (contDiff_fst.smul (cycleCoord.contDiff.comp contDiff_snd))

/-- The coordinates of the components of a link of `ℝ³`, and their derivatives, are bounded. -/
theorem exists_abs_coord_le
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l) (i : Fin 3) :
    ∃ C : ℝ, ∀ k s, |L k s i| ≤ C ∧ |deriv (fun s => L k s i) s| ≤ C := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  have hk : ∀ k, ∃ C : ℝ, ∀ s, |L k s i| ≤ C ∧ |deriv (fun s => L k s i) s| ≤ C := by
    intro k
    have hc : ContDiff ℝ ∞ fun s => L k s i := contDiff_euclidean.1 (L.contDiff k) i
    have hper : Function.Periodic (fun s => L k s i) (2 * π) := fun s => by
      show L k (s + 2 * π) i = L k s i
      rw [L.periodic k s]
    obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_periodic hT hc.continuous hper
    obtain ⟨C₂, hC₂⟩ := exists_abs_le_of_periodic hT (hc.continuous_deriv (by simp))
      (Perturbation.periodic_deriv hper)
    exact ⟨|C₁| + |C₂|, fun s =>
      ⟨(hC₁ s).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))),
        (hC₂ s).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩⟩
  choose C hC using hk
  refine ⟨∑ k, |C k|, fun k s => ?_⟩
  have h : C k ≤ ∑ k, |C k| :=
    (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  exact ⟨(hC k s).1.trans h, (hC k s).2.trans h⟩

/-- A vector of `ℝ³` with vanishing third coordinate has norm at most the sum of the absolute
values of the other two. -/
theorem norm_smul_single_add_le (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖
      ≤ |a| + |b| := by
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

open Braid.ClosedBraid in
/-- **Bending.**  A link of `ℝ³` is isotopic to its image on a cylinder of large radius
`1 / κ`: the point `(x, y, z)` goes to the point at the angle `κ x` around the third axis, at the
height `y` and at the radius `1 / κ + z`.  As `κ → 0` the bent link minus `(1 / κ, 0, 0)` tends,
with its derivative, to the image of the link under the rotation `(x, y, z) ↦ (z, x, y)`. -/
theorem exists_isotopic_bend
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l) :
    ∃ κ₀ > 0, ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∃ L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
        (∀ k s, L' k s = cyl (1 / κ + L k s 2, L k s 1) (κ * L k s 0)) ∧ L.IsotopicB L' := by
  obtain ⟨L₁, hL₁, hLL₁⟩ := L.exists_isotopic_cycleCoord
  obtain ⟨ε, hε, hpert⟩ := L₁.exists_pos_forall_isotopic_add
  obtain ⟨C₀, hC₀⟩ := L.exists_abs_coord_le 0
  obtain ⟨C₂, hC₂⟩ := L.exists_abs_coord_le 2
  set M : ℝ := 1 + |C₀| + |C₂| with hMdef
  have hM1 : 1 ≤ M := by
    have h0 := abs_nonneg C₀
    have h2 := abs_nonneg C₂
    linarith
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hC₀M : C₀ ≤ M := by
    have h0 := le_abs_self C₀
    have h2 := abs_nonneg C₂
    linarith
  have hC₂M : C₂ ≤ M := by
    have h0 := abs_nonneg C₀
    have h2 := le_abs_self C₂
    linarith
  refine ⟨min (1 / M) (ε / (6 * M ^ 2)), lt_min (by positivity) (by positivity),
    fun κ hκ hκ₀ => ?_⟩
  have hκM : κ * M ≤ 1 := by
    have h := hκ₀.trans (min_le_left _ _)
    rw [le_div_iff₀ hM0] at h
    exact h
  have hκε : 6 * (κ * M ^ 2) ≤ ε := by
    have h := hκ₀.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  -- the coordinate functions
  have hxc : ∀ k, ContDiff ℝ ∞ fun s => L k s 0 := fun k => contDiff_euclidean.1 (L.contDiff k) 0
  have hzc : ∀ k, ContDiff ℝ ∞ fun s => L k s 2 := fun k => contDiff_euclidean.1 (L.contDiff k) 2
  -- the perturbation
  set q : Fin l → ℝ → EuclideanSpace ℝ (Fin 3) := fun k s =>
    ((1 / κ + L k s 2) * (cos (κ * L k s 0) - 1)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      ((1 / κ + L k s 2) * sin (κ * L k s 0) - L k s 0) •
        EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hq
  have hq_smooth : ∀ k, ContDiff ℝ ∞ (q k) := by
    intro k
    have h1 : ContDiff ℝ ∞ fun s => (1 / κ + L k s 2) * (cos (κ * L k s 0) - 1) :=
      (contDiff_const.add (hzc k)).mul
        ((Real.contDiff_cos.comp (contDiff_const.mul (hxc k))).sub contDiff_const)
    have h2 : ContDiff ℝ ∞ fun s => (1 / κ + L k s 2) * sin (κ * L k s 0) - L k s 0 :=
      ((contDiff_const.add (hzc k)).mul
        (Real.contDiff_sin.comp (contDiff_const.mul (hxc k)))).sub (hxc k)
    exact (h1.smul contDiff_const).add (h2.smul contDiff_const)
  have hq_per : ∀ k, Function.Periodic (q k) (2 * π) := by
    intro k s
    simp only [hq, L.periodic k s]
  have hq_deriv : ∀ k s, HasDerivAt (q k)
      ((deriv (fun s => L k s 2) s * (cos (κ * L k s 0) - 1) -
          (1 + κ * L k s 2) * sin (κ * L k s 0) * deriv (fun s => L k s 0) s) •
            EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (deriv (fun s => L k s 2) s * sin (κ * L k s 0) +
          deriv (fun s => L k s 0) s * (cos (κ * L k s 0) - 1) +
          κ * L k s 2 * cos (κ * L k s 0) * deriv (fun s => L k s 0) s) •
            EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) s := by
    intro k s
    have hx : HasDerivAt (fun s => L k s 0) (deriv (fun s => L k s 0) s) s :=
      ((hxc k).differentiable (by simp) s).hasDerivAt
    have hz : HasDerivAt (fun s => L k s 2) (deriv (fun s => L k s 2) s) s :=
      ((hzc k).differentiable (by simp) s).hasDerivAt
    have h1 : HasDerivAt (fun s => (1 / κ + L k s 2) * (cos (κ * L k s 0) - 1))
        (deriv (fun s => L k s 2) s * (cos (κ * L k s 0) - 1) -
          (1 + κ * L k s 2) * sin (κ * L k s 0) * deriv (fun s => L k s 0) s) s := by
      have h := (hz.const_add (1 / κ)).mul (((hx.const_mul κ).cos).sub_const 1)
      refine h.congr_deriv ?_
      field_simp
      ring
    have h2 : HasDerivAt (fun s => (1 / κ + L k s 2) * sin (κ * L k s 0) - L k s 0)
        (deriv (fun s => L k s 2) s * sin (κ * L k s 0) +
          deriv (fun s => L k s 0) s * (cos (κ * L k s 0) - 1) +
          κ * L k s 2 * cos (κ * L k s 0) * deriv (fun s => L k s 0) s) s := by
      have h := ((hz.const_add (1 / κ)).mul ((hx.const_mul κ).sin)).sub hx
      refine h.congr_deriv ?_
      field_simp
      ring
    exact (h1.smul_const _).add (h2.smul_const _)
  have hb : ∀ k s, |L k s 0| ≤ M ∧ |L k s 2| ≤ M ∧ |deriv (fun s => L k s 0) s| ≤ M ∧
      |deriv (fun s => L k s 2) s| ≤ M := fun k s =>
    ⟨(hC₀ k s).1.trans hC₀M, (hC₂ k s).1.trans hC₂M, (hC₀ k s).2.trans hC₀M,
      (hC₂ k s).2.trans hC₂M⟩
  have hq_norm : ∀ k s, ‖q k s‖ ≤ ε := by
    intro k s
    obtain ⟨hx, hz, -, -⟩ := hb k s
    obtain ⟨h1, h2⟩ := abs_bend_le hκ hM1 hκM hx hz
    refine (norm_smul_single_add_le _ _).trans ?_
    have h3 : 0 ≤ κ * M ^ 2 := by positivity
    linarith
  have hq_dnorm : ∀ k s, ‖deriv (q k) s‖ ≤ ε := by
    intro k s
    obtain ⟨hx, hz, hx', hz'⟩ := hb k s
    obtain ⟨h1, h2⟩ := abs_bend_deriv_le hκ hM1 hκM hx hz hx' hz'
    rw [(hq_deriv k s).deriv]
    refine (norm_smul_single_add_le _ _).trans ?_
    linarith
  obtain ⟨L₂, hL₂, hL₁L₂⟩ := hpert q hq_smooth hq_per hq_norm hq_dnorm
  refine ⟨L₂.mapAffine (ContinuousLinearMap.id ℝ _) Function.injective_id !₂[1 / κ, 0, 0],
    fun k s => ?_,
    hLL₁.trans (hL₁L₂.trans (isotopic_of_translation !₂[1 / κ, 0, 0] fun i t => rfl))⟩
  change L₂ k s + !₂[1 / κ, 0, 0] = _
  rw [hL₂, hL₁]
  ext i
  fin_cases i <;> simp [cyl, hq]
  ring

end Link

end Knot

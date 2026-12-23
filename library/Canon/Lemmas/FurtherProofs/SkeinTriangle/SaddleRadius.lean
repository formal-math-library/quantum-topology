/-
The official saddles of a crossing over the symmetric matrices.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Saddles
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The size of the diagonals of the saddles

The surfaces of the changes of a crossing are given by equations in the coordinates of the ball.
They consist of the places and times at which a symmetric matrix has rank one, when its diagonal
has the right size.  On the surface of a change the size is a function of the distance from one
axis.  There the distance from the centre of the ball increases with the distance from the axis, so
it determines the size too.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isSaddleRadius`: a size of the diagonals exists.
-/

open Set Filter Topology
open scoped ContDiff
open InstantonFloer.CubeExample
open FurtherProofs.InstantonKnot.Circuit (coe_root root)

noncomputable section

namespace FurtherProofs.SkeinTriangle

private theorem monotone_bend : Monotone bend := fun u v h => by
  rcases le_or_gt u (1 / 4) with hu | hu
  · rw [bend_of_le hu]
    exact bend_nonneg v
  · exact mul_le_mul h (Real.smoothTransition.monotone (by linarith))
      (Real.smoothTransition.nonneg _) (by linarith)

private theorem add_bend_pos (s : ℝ) : 0 < s + bend (2 - s) := by
  rcases le_or_gt s (3 / 2) with h | h
  · rw [bend_of_ge (by linarith)]
    norm_num
  · linarith [bend_nonneg (2 - s)]

/-- Three times the squared distance from the centre on the surface of a change, where the time
function has the value `T` and the squared distance from the axis is a third of `s`. -/
private def distSq (T s : ℝ) : ℝ :=
  s + (s ^ 2 - T ^ 2 * bend (2 - s) ^ 2) / (2 * (s + bend (2 - s)))

private theorem contDiff_distSq : ContDiff ℝ ∞ fun p : ℝ × ℝ => distSq p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bend (2 - p.2) :=
    contDiff_bend.comp (contDiff_const.sub contDiff_snd)
  exact contDiff_snd.add (((contDiff_snd.pow 2).sub ((contDiff_fst.pow 2).mul (h1.pow 2))).div
    (contDiff_const.mul (contDiff_snd.add h1)) fun p => by
      have := add_bend_pos p.2
      positivity)

private theorem exists_hasDerivAt_distSq (T : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ d > 0, HasDerivAt (distSq T) d s := by
  have h1 : HasDerivAt (fun s => bend (2 - s)) (deriv bend (2 - s) * -1) s :=
    (contDiff_bend.differentiable (by simp) (2 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 2)
  have h2 : 0 ≤ deriv bend (2 - s) := monotone_bend.deriv_nonneg
  have h3 := add_bend_pos s
  have h4 := bend_nonneg (2 - s)
  have h5 := (hasDerivAt_id s).add ((((hasDerivAt_id s).pow 2).sub
    ((h1.pow 2).const_mul (T ^ 2))).div (((hasDerivAt_id s).add h1).const_mul 2) (by
      simpa using h3.ne'))
  have h6 : 0 < (2 * (s + bend (2 - s)) ^ 2 + s ^ 2 + 2 * s * bend (2 - s) +
      T ^ 2 * bend (2 - s) ^ 2 + deriv bend (2 - s) * (s ^ 2 + 2 * T ^ 2 * bend (2 - s) * s +
        T ^ 2 * bend (2 - s) ^ 2)) / (2 * (s + bend (2 - s)) ^ 2) := by
    positivity
  refine ⟨_, h6, h5.congr_deriv ?_⟩
  have h7 := h3.ne'
  simp
  field_simp
  ring

private theorem strictMonoOn_distSq (T : ℝ) : StrictMonoOn (distSq T) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (fun s hs => ?_) fun s hs => ?_
  · obtain ⟨d, -, h⟩ := exists_hasDerivAt_distSq T hs
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, hd, h⟩ := exists_hasDerivAt_distSq T (interior_subset hs)
    rwa [h.deriv]

private theorem distSq_of_ge (T : ℝ) {s : ℝ} (h : 7 / 4 ≤ s) : distSq T s = 3 / 2 * s := by
  have : s ≠ 0 := by linarith
  rw [distSq, bend_of_le (by linarith)]
  field_simp
  ring

private theorem distSq_neg (T : ℝ) {s : ℝ} (h : -1 < s) (h0 : s < 0) : distSq T s < 0 := by
  rw [distSq, bend_of_ge (by linarith), add_sub_cancel]
  nlinarith [sq_nonneg (T * (2 - s))]

/-- The distance from the centre determines that from the axis. -/
private theorem exists_place :
    ∃ S : ℝ × ℝ → ℝ, ∀ x, 0 ≤ x.2 → 0 ≤ S x ∧ distSq x.1 (S x) = x.2 := by
  have key : ∀ x : ℝ × ℝ, ∃ s, 0 ≤ x.2 → 0 ≤ s ∧ distSq x.1 s = x.2 := fun x => by
    rcases lt_or_ge x.2 0 with h | h
    · exact ⟨0, fun h' => absurd h' h.not_ge⟩
    have h0 : distSq x.1 0 ≤ x.2 := by
      rw [distSq, bend_of_ge (by norm_num)]
      nlinarith [sq_nonneg x.1]
    have h1 : x.2 ≤ distSq x.1 (7 / 4 + x.2) := by
      rw [distSq_of_ge _ (by linarith)]
      linarith
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ 7 / 4 + x.2)
      (contDiff_distSq.comp (contDiff_prodMk_right x.1)).continuous.continuousOn ⟨h0, h1⟩
    exact ⟨s, fun _ => ⟨hs.1, e⟩⟩
  choose S hS using key
  exact ⟨S, hS⟩

/-- The size of the diagonal where the squared distance from the axis is a third of `s`. -/
private def size (s : ℝ) : ℝ := shear s * bend (2 - s)

private theorem shear_sq_mul {s : ℝ} (h : 0 ≤ s) : shear s ^ 2 * (s + bend (2 - s)) = 2 := by
  rw [shear_sq h, div_mul_cancel₀ _ (add_bend_pos s).ne']

private theorem size_nonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ size s :=
  mul_nonneg (shear_pos h).le (bend_nonneg _)

private theorem antitoneOn_size : AntitoneOn size (Ici 0) := fun s hs s' hs' h => by
  have h1 := bend_nonneg (2 - s')
  have h2 : bend (2 - s') ≤ bend (2 - s) := monotone_bend (by linarith)
  have h3 := add_bend_pos s
  have h4 := add_bend_pos s'
  refine (pow_le_pow_iff_left₀ (size_nonneg hs') (size_nonneg hs) two_ne_zero).1 ?_
  rw [size, size, mul_pow, mul_pow, shear_sq hs, shear_sq hs', div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_le_div_iff₀ h4 h3]
  have h5 : bend (2 - s') ^ 2 * s ≤ bend (2 - s) ^ 2 * s' :=
    mul_le_mul (pow_le_pow_left₀ h1 h2 2) h hs (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg h1 (h1.trans h2))]

/-- The distance from the axis depends smoothly on that from the centre. -/
private theorem exists_contDiff_place {S : ℝ × ℝ → ℝ}
    (hS : ∀ x, 0 ≤ x.2 → 0 ≤ S x ∧ distSq x.1 (S x) = x.2) {x : ℝ × ℝ} (hx : 0 ≤ x.2) :
    ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ψ x = S x ∧ ∀ᶠ y in 𝓝 x, 0 ≤ y.2 → S y = ψ y := by
  obtain ⟨h0, h1⟩ := hS x hx
  obtain ⟨d, hd, h2⟩ := exists_hasDerivAt_distSq x.1 h0
  obtain ⟨ψ, ε, δ, hε, -, hδ, h3, h4, h5⟩ := ParametricMorse.exists_contDiff_implicit
    (Φ := fun p : (ℝ × ℝ) × ℝ => distSq p.1.1 p.2 - p.1.2) (p₀ := x) (y₀ := S x)
    ((contDiff_distSq.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)) (sub_eq_zero.2 h1)
    (by simpa using (h2.sub_const x.2).deriv.trans_ne hd.ne') one_pos
  refine ⟨ψ, h3, h4, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy hy0
  obtain ⟨h6, h7, -⟩ := h5 y hy
  have h8 : 0 ≤ ψ y := by
    by_contra h
    have := distSq_neg y.1 (s := ψ y) (by linarith [(abs_lt.1 h6).1]) (not_le.1 h)
    linarith
  exact (strictMonoOn_distSq y.1).injOn (hS y hy0).1 h8
    ((hS y hy0).2.trans (sub_eq_zero.1 h7).symm)

private theorem contDiffAt_size {s : ℝ} (h : 0 ≤ s) : ContDiffAt ℝ ∞ size s :=
  (contDiffAt_shear h).mul (contDiff_bend.comp (contDiff_const.sub contDiff_id)).contDiffAt

/-! ### The cone -/

/-- Coefficients of the three roots. -/
private theorem sum_root_eq_zero {A B C : ℝ} :
    (A : ℂ) * root 0 + B * root 1 + C * root 2 = 0 ↔ A = B ∧ B = C := by
  have h3 : √3 ≠ 0 := by positivity
  simp only [Complex.ext_iff, coe_root]
  simp
  constructor
  · rintro ⟨h1, h2⟩
    have h4 : √3 * (B - C) = 0 := by linarith
    have h5 := (mul_eq_zero.1 h4).resolve_left h3
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

private theorem mem_cone_two {h t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} :
    ((h * turnAxis 2 t : ℂ), q) ∈ cone ↔ ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧
      v 0 ^ 2 - v 2 ^ 2 = saddleTime t * h ∧ 2 * v 1 ^ 2 - v 0 ^ 2 - v 2 ^ 2 = h ∧
      q 0 = v 1 * v 2 ∧ q 1 = v 2 * v 0 ∧ q 2 = v 0 * v 1 := by
  refine exists_congr fun v => and_congr_right fun _ => ?_
  have h0 : (root 0 : ℂ) = 1 := by simp [coe_root]
  have h1 : (h : ℂ) * turnAxis 2 t = ∑ k, (v k : ℂ) ^ 2 * root k ↔
      ((v 0 ^ 2 - saddleTime t * h / 2 : ℝ) : ℂ) * root 0 + ((v 1 ^ 2 - h / 2 : ℝ) : ℂ) * root 1 +
        ((v 2 ^ 2 + saddleTime t * h / 2 : ℝ) : ℂ) * root 2 = 0 := by
    have h2 : turnAxis 2 t = root 0 * (root 1 + saddleTime t * (1 - root 2)) / 2 := rfl
    rw [h2, Fin.sum_univ_three, h0, eq_comm, ← sub_eq_zero]
    push_cast
    ring_nf
  have h3 : q = WithLp.toLp 2 (fun k => v (k + 1) * v (k + 2)) ↔
      q 0 = v 1 * v 2 ∧ q 1 = v 2 * v 0 ∧ q 2 = v 0 * v 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨h4, h5, h6⟩
      ext k
      fin_cases k
      exacts [h4, h5, h6]
  rw [Prod.ext_iff, h1, h3, sum_root_eq_zero]
  constructor
  · rintro ⟨⟨h4, h5⟩, h6⟩
    exact ⟨by linarith, by linarith, h6⟩
  · rintro ⟨h4, h5, h6⟩
    exact ⟨⟨by linarith, by linarith⟩, h6⟩

private theorem root_two_mul : (root 2 : ℂ) * root 1 = root 0 ∧ (root 2 : ℂ) * root 2 = root 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  constructor <;> apply Complex.ext <;> simp [coe_root] <;> linarith

/-- The cone is kept by a third of a turn. -/
private theorem thirdTurn_mem_cone {z : ℂ} {q : EuclideanSpace ℝ (Fin 3)} (h : (z, q) ∈ cone) :
    (root 2 * z, Knot.thirdTurn q) ∈ cone := by
  obtain ⟨v, hv, h1⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
  obtain ⟨h2, h3⟩ := root_two_mul
  refine ⟨Knot.thirdTurn v, (map_ne_zero_iff _ Knot.thirdTurn.injective).2 hv, Prod.ext ?_ ?_⟩
  · have h0 : (root 0 : ℂ) = 1 := by simp [coe_root]
    simp only [Fin.sum_univ_three, Knot.thirdTurn_apply]
    simp
    linear_combination (v 1 : ℂ) ^ 2 * h2 + (v 2 : ℂ) ^ 2 * h3 + (v 0 : ℂ) ^ 2 * root 2 * h0
  · ext k
    fin_cases k <;> simp [Knot.thirdTurn_apply]

/-- The surface of the change from the picture `2`. -/
private theorem saddleEquation_eq_zero_iff {S : ℝ × ℝ → ℝ}
    (hS : ∀ x, 0 ≤ x.2 → 0 ≤ S x ∧ distSq x.1 (S x) = x.2) (t : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    saddleEquation (t, q) = 0 ↔
      ((size (S (saddleTime t, ‖q‖ ^ 2)) * turnAxis 2 t : ℂ), q) ∈ cone := by
  rw [mem_cone_two, saddleEquation_eq_zero, planeEquation, levelEquation]
  obtain ⟨h0, h1⟩ := hS (saddleTime t, ‖q‖ ^ 2) (sq_nonneg _)
  have hs : radSq q = q 0 ^ 2 + q 2 ^ 2 := rfl
  have hn := norm_sq_eq_radSq q
  set T := saddleTime t
  constructor
  · rintro ⟨h2, h3⟩
    have h4 := shear_sq_mul (radSq_nonneg q)
    have h5 := add_bend_pos (radSq q)
    have h6 : distSq T (radSq q) = ‖q‖ ^ 2 := by
      have h7 : q 1 = q 0 * q 2 * shear (radSq q) := by linarith
      have h8 : T * bend (2 - radSq q) = q 2 ^ 2 - q 0 ^ 2 := by linarith
      rw [hn, distSq, add_right_inj, div_eq_iff (by positivity), ← mul_pow, h8, h7]
      linear_combination (radSq q + (q 0 ^ 2 + q 2 ^ 2)) * hs - 2 * q 0 ^ 2 * q 2 ^ 2 * h4
    have h7 : S (T, ‖q‖ ^ 2) = radSq q :=
      (strictMonoOn_distSq T).injOn h0 (radSq_nonneg q) (h1.trans h6.symm)
    obtain ⟨μ, h8, h9⟩ : ∃ μ > 0, shear (radSq q) = μ ^ 2 :=
      ⟨_, Real.sqrt_pos.2 (shear_pos (radSq_nonneg q)),
        (Real.sq_sqrt (shear_pos (radSq_nonneg q)).le).symm⟩
    rw [h7, size, h9]
    rw [h9] at h2 h4
    have h10 : 2 * μ⁻¹ ^ 2 = μ ^ 2 * (radSq q + bend (2 - radSq q)) := by
      rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (by positivity)]
      linear_combination -h4
    refine ⟨!₂[q 2 * μ, μ⁻¹, q 0 * μ], fun h => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simp [h8.ne'] at this
    · simp
      linear_combination μ ^ 2 * h3
    · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination h10 + μ ^ 2 * hs
    · simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
    · simp only [Matrix.cons_val, Matrix.cons_val_zero]
      linear_combination h2
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
  · rintro ⟨v, -, h2, h3, h4, h5, h6⟩
    have h7 := size_nonneg h0
    have h8 := shear_sq_mul h0
    have h9 := shear_pos h0
    have h10 := add_bend_pos (S (T, ‖q‖ ^ 2))
    rw [size] at h2 h3 h7
    dsimp only at h1
    rw [distSq] at h1
    set s := S (T, ‖q‖ ^ 2)
    set m := shear s
    set b := bend (2 - s)
    have h11 : (s ^ 2 - T ^ 2 * b ^ 2) / (2 * (s + b)) = m ^ 2 * (s ^ 2 - T ^ 2 * b ^ 2) / 4 := by
      rw [div_eq_iff (by positivity)]
      linear_combination -(s ^ 2 - T ^ 2 * b ^ 2) / 2 * h8
    rw [h11, hn, hs, h4, h5, h6] at h1
    have h12 : (v 0 ^ 2 + v 2 ^ 2 - m * s) *
        (3 / 4 * (v 0 ^ 2 + v 2 ^ 2 + m * s) + m * b / 2) = 0 := by
      linear_combination -h1 - s / 2 * h8 - (v 0 ^ 2 + v 2 ^ 2) / 2 * h3 +
        (v 0 ^ 2 - v 2 ^ 2 + T * (m * b)) / 4 * h2
    have h13 : v 0 ^ 2 + v 2 ^ 2 = m * s := by
      rcases mul_eq_zero.1 h12 with h | h
      · linarith
      · have := mul_nonneg h9.le h0
        linarith [sq_nonneg (v 0), sq_nonneg (v 2)]
    have h14 : m * v 1 ^ 2 = 1 := by
      linear_combination m / 2 * (h3 + h13) + h8 / 2
    have h15 : radSq q = s := by
      rw [hs, h4, h6]
      linear_combination v 1 ^ 2 * h13 + s * h14
    rw [h15]
    dsimp only
    rw [h4, h5, h6]
    constructor
    · linear_combination -v 0 * v 2 * h14
    · linear_combination v 1 ^ 2 * h2 + T * b * h14

private theorem thirdTurn_mem_cone_iff {z : ℂ} {q : EuclideanSpace ℝ (Fin 3)} :
    (root 2 * z, Knot.thirdTurn q) ∈ cone ↔ (z, q) ∈ cone := by
  refine ⟨fun h => ?_, thirdTurn_mem_cone⟩
  obtain ⟨h1, h2⟩ := root_two_mul
  have h0 : (root 0 : ℂ) = 1 := by simp [coe_root]
  convert thirdTurn_mem_cone (thirdTurn_mem_cone h) using 2
  · linear_combination -z * (h0 + h1 + root 2 * h2)
  · ext k
    fin_cases k <;> simp [Knot.thirdTurn_apply]

/-- The surfaces of the changes for the other pictures. -/
private theorem saddleMap_mem_cone {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} (j : ZMod 3) {t : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : h (t, Knot.saddleTurn j q) = h (t, q)) :
    saddleMap h j (t, Knot.saddleTurn j q) ∈ cone ↔ saddleMap h 2 (t, q) ∈ cone := by
  have h0 : (root 0 : ℂ) = 1 := by simp [coe_root]
  have e2 : turnAxis 2 t = root 0 * (root 1 + saddleTime t * (1 - root 2)) / 2 := rfl
  rw [saddleMap, saddleMap, hq]
  fin_cases j
  · have e : turnAxis 0 t = root 1 * (root 1 + saddleTime t * (1 - root 2)) / 2 := rfl
    refine Iff.trans ?_ (thirdTurn_mem_cone_iff.trans thirdTurn_mem_cone_iff)
    refine iff_of_eq (congrArg (· ∈ cone) (Prod.ext ?_ ?_))
    · show h (t, q) * turnAxis 0 t = _
      rw [e, e2, h0, ← root_two_mul.2]
      ring
    · exact ((congrArg Knot.thirdTurn (map_smul Knot.thirdTurn _ _)).trans
        (map_smul Knot.thirdTurn _ _)).symm
  · have e : turnAxis 1 t = root 2 * (root 1 + saddleTime t * (1 - root 2)) / 2 := rfl
    refine Iff.trans ?_ thirdTurn_mem_cone_iff
    refine iff_of_eq (congrArg (· ∈ cone) (Prod.ext ?_ ?_))
    · show h (t, q) * turnAxis 1 t = _
      rw [e, e2, h0]
      ring
    · exact (map_smul Knot.thirdTurn _ _).symm
  · rfl

/-- **The surfaces of the changes are the places and times where a matrix has rank one.** -/
theorem exists_isSaddleRadius : ∃ h, IsSaddleRadius h := by
  obtain ⟨S, hS⟩ := exists_place
  have hr : ∀ q : EuclideanSpace ℝ (Fin 3), 0 ≤ 3 * ‖q‖ ^ 2 := fun q => by positivity
  refine ⟨fun x => size (S (saddleTime x.1, 3 * ‖x.2‖ ^ 2)),
    contDiff_iff_contDiffAt.2 fun x => ?_, fun t q h => ?_, fun t q h => ?_, fun t q q' h => ?_,
    fun {t} q h => ?_, fun j x => ?_⟩
  · obtain ⟨ψ, h1, h2, h3⟩ := exists_contDiff_place hS (x := (saddleTime x.1, 3 * ‖x.2‖ ^ 2)) (hr _)
    have h4 : ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 3) =>
        (saddleTime x.1, 3 * ‖x.2‖ ^ 2) :=
      (contDiff_saddleTime.comp contDiff_fst).prodMk
        (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
    refine ((contDiffAt_size ((hS _ (hr _)).1.trans_eq h2.symm)).comp x
      (h1.comp h4).contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [h4.continuous.continuousAt.eventually h3] with y hy
    exact congrArg size (hy (hr _))
  · obtain ⟨h1, h2⟩ := hS (saddleTime t, 3 * ‖q‖ ^ 2) (hr q)
    dsimp only at h2 ⊢
    have h3 : S (saddleTime t, 3 * ‖q‖ ^ 2) < 7 / 4 := by
      by_contra h3
      rw [distSq_of_ge _ (not_lt.1 h3)] at h2
      linarith
    exact mul_pos (shear_pos h1) (mul_pos (by linarith)
      (Real.smoothTransition.pos_of_pos (by linarith)))
  · obtain ⟨h1, h2⟩ := hS (saddleTime t, 3 * ‖q‖ ^ 2) (hr q)
    dsimp only at h2 ⊢
    have h3 : 7 / 4 ≤ S (saddleTime t, 3 * ‖q‖ ^ 2) := by
      by_contra h3
      have := strictMonoOn_distSq (saddleTime t) h1 (by norm_num : (0 : ℝ) ≤ 7 / 4) (not_le.1 h3)
      rw [distSq_of_ge _ le_rfl] at this
      linarith
    rw [size, bend_of_le (by linarith), mul_zero]
  · obtain ⟨h1, h2⟩ := hS (saddleTime t, 3 * ‖q‖ ^ 2) (hr q)
    obtain ⟨h3, h4⟩ := hS (saddleTime t, 3 * ‖q'‖ ^ 2) (hr q')
    refine antitoneOn_size h1 h3 (((strictMonoOn_distSq (saddleTime t)).le_iff_le h1 h3).1 ?_)
    rw [h2, h4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q) h 2) (by norm_num)
  · have h1 : saddleTime t ^ 2 = saddleTime 0 ^ 2 := by
      rw [saddleTime_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      rcases h with h | h
      · rw [saddleTime_of_le h]
      · rw [saddleTime_of_ge h]
        norm_num
    obtain ⟨h2, h3⟩ := hS (saddleTime t, 3 * ‖q‖ ^ 2) (hr q)
    obtain ⟨h4, h5⟩ := hS (saddleTime 0, 3 * ‖q‖ ^ 2) (hr q)
    refine congrArg size ((strictMonoOn_distSq (saddleTime t)).injOn h2 h4 (h3.trans ?_))
    rw [distSq, ← h1] at h5
    exact h5.symm
  · obtain ⟨t, p⟩ := x
    obtain ⟨q, rfl⟩ := (Knot.saddleTurn j).surjective p
    rw [saddleMap_mem_cone j (by simp), turnEquation, ballEquation,
      LinearIsometryEquiv.symm_apply_apply, saddleEquation_eq_zero_iff hS, saddleMap, norm_smul]
    simp [mul_pow]

end FurtherProofs.SkeinTriangle

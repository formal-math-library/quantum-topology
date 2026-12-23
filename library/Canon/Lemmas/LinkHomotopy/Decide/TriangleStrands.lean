/-
Monotone polygonal strands closed along a triangle.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Planar
import Canon.Lemmas.LinkHomotopy.Decide.Torus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Monotone polygonal strands closed along a triangle

The triangle through `(-1, ±2)` and `(1, 0)` is unrolled by a parameter in `[-3, 3]`, equal to the
second coordinate on the vertical side.  Monotone polygonal strands, of which at most one moves
between consecutive levels, become closed polygons when the levels are put on decreasing
parameters, and these polygons are a configuration of the same class closed in the triangular
torus.

## Main definitions and results

* `LinkHomotopy.sideX`, `LinkHomotopy.sideY`, `LinkHomotopy.sideHeight`: the triangle.
* `LinkHomotopy.sidePoint`: the point of space of a point of the disc and a parameter.
* `LinkHomotopy.exists_triangleClosure_eq_closedPoly`: closed polygons as closed configurations.
-/

open Set Real Function AffineMap
open scoped unitInterval
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

/-! ### The triangle -/

/-- Minus the first coordinate of the triangle at a parameter. -/
def sideX (u : ℝ) : ℝ := min 1 (5 - 2 * |u|)

/-- The second coordinate of the triangle at a parameter. -/
def sideY (u : ℝ) : ℝ := max (min u (6 - 2 * u)) (-6 - 2 * u)

/-- The distance of the origin from the triangle at a parameter. -/
def sideRadius (u : ℝ) : ℝ := Real.sqrt (sideX u ^ 2 + sideY u ^ 2)

/-- The distance is positive. -/
theorem sideRadius_pos (u : ℝ) : 0 < sideRadius u := by
  refine Real.sqrt_pos.2 ?_
  by_contra h
  have hX : sideX u = 0 := by nlinarith [sq_nonneg (sideX u), sq_nonneg (sideY u)]
  have hY : sideY u = 0 := by nlinarith [sq_nonneg (sideX u), sq_nonneg (sideY u)]
  unfold sideX at hX
  unfold sideY at hY
  grind

/-- The angle from the negative axis, in absolute value. -/
def sideAngle (u : ℝ) : ℝ := Real.arccos (sideX u / sideRadius u)

/-- The height whose direction meets the triangle at a parameter. -/
def sideHeight (u : ℝ) : ℝ :=
  1 / 2 - (if 0 ≤ u then sideAngle u else -sideAngle u) / (2 * π)

/-- The height depends continuously on the parameter. -/
theorem continuous_sideHeight : Continuous sideHeight := by
  have ha : Continuous sideAngle := by
    refine Real.continuous_arccos.comp (Continuous.div (by unfold sideX; fun_prop) ?_
      fun u => (sideRadius_pos u).ne')
    unfold sideRadius sideX sideY
    fun_prop
  refine continuous_const.sub (Continuous.div_const ?_ _)
  refine Continuous.if_le ha ha.neg continuous_const continuous_id fun u hu => ?_
  subst hu
  norm_num [sideAngle, sideRadius, sideX, sideY]

/-- The triangle is the unit sphere of the gauge, and its second coordinate has the sign of the
parameter. -/
theorem side_gauge {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) :
    max (sideX u) (-sideX u + |sideY u|) = 1 ∧
      ((0 ≤ u → 0 ≤ sideY u) ∧ (u ≤ 0 → sideY u ≤ 0)) := by
  obtain ⟨h₁, h₂⟩ := hu
  unfold sideX sideY
  refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;> grind

/-- The direction of the height of a parameter. -/
theorem cos_sin_sideHeight {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) :
    Real.cos (2 * π * sideHeight u) = -(sideX u / sideRadius u) ∧
      Real.sin (2 * π * sideHeight u) = sideY u / sideRadius u := by
  have hr := sideRadius_pos u
  have hsq : sideRadius u ^ 2 = sideX u ^ 2 + sideY u ^ 2 := Real.sq_sqrt (by positivity)
  have hle : |sideX u / sideRadius u| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr, abs_le]
    constructor <;> nlinarith [sq_nonneg (sideY u)]
  have hc : Real.cos (sideAngle u) = sideX u / sideRadius u :=
    Real.cos_arccos (abs_le.1 hle).1 (abs_le.1 hle).2
  have hs : Real.sin (sideAngle u) = |sideY u| / sideRadius u := by
    have h1 : 1 - (sideX u / sideRadius u) ^ 2 = (sideY u / sideRadius u) ^ 2 := by
      field_simp
      linarith
    rw [sideAngle, Real.sin_arccos, h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
  have he : 2 * π * sideHeight u = π - if 0 ≤ u then sideAngle u else -sideAngle u := by
    rw [sideHeight]; field_simp
  rw [he, Real.cos_pi_sub, Real.sin_pi_sub]
  obtain ⟨hp, hn⟩ := (side_gauge hu).2
  split_ifs with h
  · rw [hc, hs, abs_of_nonneg (hp h)]
    exact ⟨rfl, rfl⟩
  · rw [Real.cos_neg, Real.sin_neg, hc, hs, abs_of_nonpos (hn (not_le.1 h).le)]
    exact ⟨rfl, by ring⟩

/-- The height lies in the unit interval. -/
theorem sideHeight_mem (u : ℝ) : sideHeight u ∈ Icc (0 : ℝ) 1 := by
  have h₀ := Real.arccos_nonneg (sideX u / sideRadius u)
  have h₁ := Real.arccos_le_pi (sideX u / sideRadius u)
  have hπ := Real.pi_pos
  have key : ∀ a, |a| ≤ π → 1 / 2 - a / (2 * π) ∈ Icc (0 : ℝ) 1 := fun a ha => by
    have := (abs_le.1 ha).1
    have := (abs_le.1 ha).2
    constructor
    · rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
    · rw [sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]; linarith
  refine key _ ?_
  split_ifs
  · exact abs_le.2 ⟨by simp only [sideAngle]; linarith, h₁⟩
  · exact abs_le.2 ⟨by simp only [sideAngle]; linarith, by simp only [sideAngle]; linarith⟩

/-- The heights of the ends. -/
theorem sideHeight_ends : sideHeight 3 = 0 ∧ sideHeight (-3) = 1 := by
  have hπ := Real.pi_ne_zero
  constructor <;> norm_num [sideHeight, sideAngle, sideRadius, sideX, sideY] <;> field_simp <;>
    norm_num

/-- The gauge at the height of a parameter. -/
theorem gauge_sideHeight {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) :
    gaugeMix 1 (sideHeight u) = (sideRadius u)⁻¹ := by
  have hr := sideRadius_pos u
  rw [gaugeMix, (cos_sin_sideHeight hu).1, (cos_sin_sideHeight hu).2, sub_self, zero_add, one_mul,
    gauge, abs_div, abs_of_pos hr, neg_neg, ← neg_div, ← add_div, max_div_div_right hr.le,
    (side_gauge hu).1, one_div]

/-- The parameters are separated by their heights. -/
theorem sideHeight_injOn : InjOn sideHeight (Icc (-3 : ℝ) 3) := by
  intro u hu v hv e
  have hr : sideRadius u = sideRadius v :=
    inv_injective ((gauge_sideHeight hu).symm.trans ((congrArg _ e).trans (gauge_sideHeight hv)))
  have h1 : sideX u = sideX v := by
    have h := (cos_sin_sideHeight hu).1
    rw [e, (cos_sin_sideHeight hv).1, hr, neg_inj, div_left_inj' (sideRadius_pos v).ne'] at h
    exact h.symm
  have h2 : sideY u = sideY v := by
    have h := (cos_sin_sideHeight hu).2
    rw [e, (cos_sin_sideHeight hv).2, hr, div_left_inj' (sideRadius_pos v).ne'] at h
    exact h.symm
  have hends : u = 3 ∧ v = -3 ∨ u = -3 ∧ v = 3 → False := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      simp [sideHeight_ends.1, sideHeight_ends.2] at e
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  unfold sideX at h1
  unfold sideY at h2
  grind

/-- The point of space over a point of the disc at a parameter of the triangle. -/
def sidePoint (z : ℂ) (u : ℝ) : ℝ × ℝ × ℝ :=
  (-((4 + z.re) * sideX u), (4 + z.re) * sideY u, z.im)

/-- The triangular torus at the height of a parameter. -/
theorem torusPoint_sideHeight {u : ℝ} (hu : u ∈ Icc (-3 : ℝ) 3) (z : ℂ) :
    torusPoint 1 z (sideHeight u) = sidePoint z u := by
  have hr := (sideRadius_pos u).ne'
  rw [torusPoint, gauge_sideHeight hu, (cos_sin_sideHeight hu).1, (cos_sin_sideHeight hu).2,
    sidePoint]
  simp only [Prod.mk.injEq, and_true]
  constructor <;> field_simp

/-- Two parameters on one side of the triangle. -/
def SameSide (a b : ℝ) : Prop :=
  (2 ≤ a ∧ 2 ≤ b ∧ a ≤ 3 ∧ b ≤ 3) ∨ (|a| ≤ 2 ∧ |b| ≤ 2) ∨ (a ≤ -2 ∧ b ≤ -2 ∧ -3 ≤ a ∧ -3 ≤ b)

/-- On one side, both coordinates are affine in the parameter. -/
theorem SameSide.exists_affine {a b : ℝ} (h : SameSide a b) :
    ∃ p q r s : ℝ, ∀ u, min a b ≤ u → u ≤ max a b →
      sideX u = p + q * u ∧ sideY u = r + s * u := by
  rcases h with h | h | h
  · refine ⟨5, -2, 6, -2, fun u hl hr => ?_⟩
    simp only [sideX, sideY]
    constructor <;> grind
  · refine ⟨1, 0, 0, 1, fun u hl hr => ?_⟩
    simp only [abs_le] at h
    simp only [sideX, sideY]
    constructor <;> grind
  · refine ⟨5, 2, -6, -2, fun u hl hr => ?_⟩
    simp only [sideX, sideY]
    constructor <;> grind

/-! ### Levels on parameters -/

variable {n M : ℕ} {p : Fin n ↪ openDisc} {e : Fin n → ℕ → ℂ} {S : ℕ → ℝ}

/-- The weight between no weight and the distance from the axis. -/
def sideWeight (s : ℝ) (z : ℂ) : ℝ := (1 - s) + s * (4 + z.re)

/-- The parameter of a polygonal strand at a time: the mean of the parameters of the levels
beside it, with the given weights. -/
def sideParam (M : ℕ) (v : ℕ → ℂ) (S : ℕ → ℝ) (s y : ℝ) : ℝ :=
  polyLine M (fun k => sideWeight s (v k) * S k) y / sideWeight s (polyLine M v y)

/-- The conditions on the parameters of the levels. -/
structure IsLevels (M : ℕ) (S : ℕ → ℝ) : Prop where
  first : S 0 = 3
  last : S M = -3
  anti : ∀ j k, j < k → k ≤ M → S k < S j
  sameSide : ∀ j < M, SameSide (S j) (S (j + 1))

/-- The levels have parameters of the triangle. -/
theorem IsLevels.mem (hS : IsLevels M S) {k : ℕ} (hk : k ≤ M) : S k ∈ Icc (-3 : ℝ) 3 := by
  constructor
  · rcases hk.lt_or_eq with h | rfl
    · exact hS.last ▸ (hS.anti k M h le_rfl).le
    · exact hS.last.ge
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · exact hS.first.le
    · exact hS.first ▸ (hS.anti 0 k h hk).le

/-- The weights are positive. -/
theorem sideWeight_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 < sideWeight s z := by
  have := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
  rw [sideWeight]
  nlinarith [hs.1, hs.2]

/-- The points of a planar configuration lie in the disc. -/
theorem IsPlanar.norm_le (h : IsPlanar p M e) {i : Fin n} {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ M) :
    ‖polyLine M (e i) y‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have : polyLine 0 (e i) y = e i 0 := by simp [polyLine]
    rw [this, h.left]
    exact mem_closedBall_zero_iff.1 (Metric.ball_subset_closedBall (centres_mem_ball p i))
  · have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have := h.mem i ⟨y / M, div_nonneg h₀ hM'.le, (div_le_one hM').2 h₁⟩
    rwa [mem_closedBall_zero_iff, planarPath_apply, mul_div_cancel₀ _ hM'.ne'] at this

/-- The parameter on an edge, with its extreme cases. -/
theorem sideParam_edge (hS : IsLevels M S) (h : IsPlanar p M e) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : Fin n) {j : ℕ} (hj : j < M) {y : ℝ} (h₁ : (j : ℝ) ≤ y) (h₂ : y ≤ j + 1) :
    (sideParam M (e i) S s y * sideWeight s (polyLine M (e i) y) =
        (1 - (y - j)) * (sideWeight s (e i j) * S j) +
          (y - j) * (sideWeight s (e i (j + 1)) * S (j + 1))) ∧
      S (j + 1) ≤ sideParam M (e i) S s y ∧ sideParam M (e i) S s y ≤ S j ∧
      (sideParam M (e i) S s y = S (j + 1) → y = j + 1) ∧
      (sideParam M (e i) S s y = S j → y = j) := by
  have hv : ∀ k ≤ M, ‖e i k‖ ≤ 1 := fun k hk => by
    have := h.norm_le (i := i) (y := k) (Nat.cast_nonneg k) (by exact_mod_cast hk)
    rcases hk.lt_or_eq with hlt | rfl
    · rw [polyLine_eq _ hlt le_rfl (by linarith)] at this
      simpa using this
    · rwa [polyLine_last] at this
  have hA := sideWeight_pos hs (hv j hj.le)
  have hB := sideWeight_pos hs (hv (j + 1) hj)
  have hlin : sideWeight s (polyLine M (e i) y) =
      (1 - (y - j)) * sideWeight s (e i j) + (y - j) * sideWeight s (e i (j + 1)) := by
    rw [polyLine_eq _ hj h₁ h₂, lineMap_apply_module]
    simp only [sideWeight, Complex.add_re, Complex.smul_re, smul_eq_mul]
    ring
  have hpos := sideWeight_pos hs
    (h.norm_le (i := i) (y := y) (le_trans (Nat.cast_nonneg j) h₁)
      (h₂.trans (by exact_mod_cast hj)))
  have hlt := hS.anti j (j + 1) j.lt_succ_self hj
  have e0 : sideParam M (e i) S s y * sideWeight s (polyLine M (e i) y) =
      (1 - (y - j)) * (sideWeight s (e i j) * S j) +
        (y - j) * (sideWeight s (e i (j + 1)) * S (j + 1)) := by
    rw [sideParam, div_mul_cancel₀ _ hpos.ne', polyLine_eq _ hj h₁ h₂, lineMap_apply_module]
    simp only [smul_eq_mul]
  set U := sideParam M (e i) S s y
  have ea : (U - S (j + 1)) * sideWeight s (polyLine M (e i) y) =
      (1 - (y - j)) * sideWeight s (e i j) * (S j - S (j + 1)) := by
    rw [sub_mul, e0, hlin]; ring
  have eb : (S j - U) * sideWeight s (polyLine M (e i) y) =
      (y - j) * sideWeight s (e i (j + 1)) * (S j - S (j + 1)) := by
    rw [sub_mul, e0, hlin]; ring
  have hb : 0 ≤ (1 - (y - j)) := by linarith
  have hc : 0 ≤ y - j := by linarith
  refine ⟨e0, ?_, ?_, fun hU => ?_, fun hU => ?_⟩
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_left ?_ hpos)
    rw [ea]
    exact mul_nonneg (mul_nonneg hb hA.le) (sub_nonneg.2 hlt.le)
  · refine sub_nonneg.1 (nonneg_of_mul_nonneg_left ?_ hpos)
    rw [eb]
    exact mul_nonneg (mul_nonneg hc hB.le) (sub_nonneg.2 hlt.le)
  · rw [hU, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at ea
    rcases ea with (ea | ea) | ea <;> linarith
  · rw [hU, sub_self, zero_mul, eq_comm, mul_eq_zero, mul_eq_zero] at eb
    rcases eb with (eb | eb) | eb <;> linarith

/-- The parameters stay on the triangle. -/
theorem sideParam_mem (hS : IsLevels M S) (h : IsPlanar p M e) (hM : M ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin n) {y : ℝ} (h₀ : 0 ≤ y) (h₁ : y ≤ M) :
    sideParam M (e i) S s y ∈ Icc (-3 : ℝ) 3 := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_edge hM h₀ h₁
  obtain ⟨-, hl, hu, -⟩ := sideParam_edge hS h hs i hj hj₁ hj₂
  exact ⟨(hS.mem hj).1.trans hl, hu.trans (hS.mem hj.le).2⟩

/-- Equal parameters come from equal times or from one edge. -/
theorem eq_or_edge_of_sideParam_eq (hS : IsLevels M S) (h : IsPlanar p M e) (hM : M ≠ 0) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {i i' : Fin n} {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) M)
    (hy' : y' ∈ Icc (0 : ℝ) M) (he : sideParam M (e i) S s y = sideParam M (e i') S s y') :
    y = y' ∨ ∃ j < M, y ∈ Icc (j : ℝ) (j + 1) ∧ y' ∈ Icc (j : ℝ) (j + 1) := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_edge hM hy.1 hy.2
  obtain ⟨k, hk, hk₁, hk₂⟩ := exists_edge hM hy'.1 hy'.2
  have key : ∀ {i i' : Fin n} {y y' : ℝ} {j k : ℕ}, j < k → k < M → (j : ℝ) ≤ y → y ≤ j + 1 →
      (k : ℝ) ≤ y' → y' ≤ k + 1 →
      sideParam M (e i) S s y = sideParam M (e i') S s y' → y = y' := by
    intro i i' y y' j k hjk hk a₁ a₂ b₁ b₂ he
    obtain ⟨-, hl, -, hl', -⟩ := sideParam_edge hS h hs i (hjk.trans hk) a₁ a₂
    obtain ⟨-, -, hu, -, hu'⟩ := sideParam_edge hS h hs i' hk b₁ b₂
    rcases (Nat.succ_le_of_lt hjk).lt_or_eq with hlt | heq
    · have := hS.anti (j + 1) k hlt hk.le
      linarith
    · subst heq
      rw [hl' (le_antisymm (he.le.trans hu) hl), hu' (le_antisymm hu (hl.trans he.le))]
      push_cast
      rfl
  rcases lt_trichotomy j k with hjk | rfl | hjk
  · exact Or.inl (key hjk hk hj₁ hj₂ hk₁ hk₂ he)
  · exact Or.inr ⟨j, hj, ⟨hj₁, hj₂⟩, hk₁, hk₂⟩
  · exact Or.inl (key hjk hj hk₁ hk₂ hj₁ hj₂ he.symm).symm

/-- Two strands of which one rests on each edge do not meet at equal parameters. -/
theorem polyLine_ne_of_sideParam_eq (hS : IsLevels M S) (h : IsPlanar p M e) (hM : M ≠ 0)
    (hrest : ∀ j < M, ∀ i i', i ≠ i' → e i (j + 1) = e i j ∨ e i' (j + 1) = e i' j) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {i i' : Fin n} (hii : i ≠ i') {y y' : ℝ} (hy : y ∈ Icc (0 : ℝ) M)
    (hy' : y' ∈ Icc (0 : ℝ) M) (he : sideParam M (e i) S s y = sideParam M (e i') S s y') :
    polyLine M (e i) y ≠ polyLine M (e i') y' := by
  have hne : ∀ x ∈ Icc (0 : ℝ) M, polyLine M (e i) x ≠ polyLine M (e i') x := fun x hx => by
    have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have := h.ne i i' hii ⟨x / M, div_nonneg hx.1 hM'.le, (div_le_one hM').2 hx.2⟩
    rwa [planarPath_apply, planarPath_apply, mul_div_cancel₀ _ hM'.ne'] at this
  rcases eq_or_edge_of_sideParam_eq hS h hM hs hy hy' he with rfl | ⟨j, hj, a, b⟩
  · exact hne y hy
  · have hconst : ∀ k, e k (j + 1) = e k j → ∀ x ∈ Icc (j : ℝ) (j + 1),
        polyLine M (e k) x = e k j := fun k hk x hx => by
      rw [polyLine_eq _ hj hx.1 hx.2, hk, lineMap_same_apply]
    rcases hrest j hj i i' hii with hk | hk
    · rw [hconst i hk y a, ← hconst i hk y' b]
      exact hne y' hy'
    · rw [hconst i' hk y' b, ← hconst i' hk y a]
      exact hne y hy

/-- Without weights the parameter separates times. -/
theorem sideParam_zero_injOn (hS : IsLevels M S) (h : IsPlanar p M e) (hM : M ≠ 0) (i : Fin n) :
    InjOn (sideParam M (e i) S 0) (Icc (0 : ℝ) M) := by
  intro y hy y' hy' he
  rcases eq_or_edge_of_sideParam_eq hS h hM (left_mem_Icc.2 zero_le_one) hy hy' he with
    e' | ⟨j, hj, a, b⟩
  · exact e'
  · have ea := (sideParam_edge hS h (left_mem_Icc.2 zero_le_one) i hj a.1 a.2).1
    have eb := (sideParam_edge hS h (left_mem_Icc.2 zero_le_one) i hj b.1 b.2).1
    simp only [sideWeight, sub_zero, zero_mul, add_zero, one_mul, mul_one, he] at ea eb
    have hlt := hS.anti j (j + 1) j.lt_succ_self hj
    by_contra hne
    exact hne (mul_right_cancel₀ (sub_ne_zero.2 hlt.ne) (by linarith))

/-- The point of space at the parameter runs along the straight edge. -/
theorem sidePoint_sideParam (hS : IsLevels M S) (h : IsPlanar p M e) (i : Fin n) {j : ℕ}
    (hj : j < M) {y : ℝ} (h₁ : (j : ℝ) ≤ y) (h₂ : y ≤ j + 1) :
    sidePoint (polyLine M (e i) y) (sideParam M (e i) S 1 y) =
      lineMap (sidePoint (e i j) (S j)) (sidePoint (e i (j + 1)) (S (j + 1))) (y - j) := by
  obtain ⟨p₀, q₀, r₀, s₀, haff⟩ := (hS.sameSide j hj).exists_affine
  obtain ⟨e0, hl, hu, -⟩ := sideParam_edge hS h (right_mem_Icc.2 zero_le_one) i hj h₁ h₂
  have hlt := hS.anti j (j + 1) j.lt_succ_self hj
  obtain ⟨ha1, ha2⟩ := haff (S j) (min_le_left _ _) (le_max_left _ _)
  obtain ⟨hb1, hb2⟩ := haff (S (j + 1)) (min_le_right _ _) (le_max_right _ _)
  obtain ⟨hu1, hu2⟩ := haff _ ((min_le_right _ _).trans hl) (hu.trans (le_max_left _ _))
  simp only [sideWeight, sub_self, zero_add, one_mul] at e0
  rw [polyLine_eq _ hj h₁ h₂, lineMap_apply_module] at e0 ⊢
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at e0
  rw [lineMap_apply_module]
  simp only [sidePoint, ha1, ha2, hb1, hb2, hu1, hu2, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Prod.mk.injEq, and_true]
  constructor
  · linear_combination (-q₀) * e0
  · linear_combination s₀ * e0

/-- **Closed polygons as closed configurations.**  Levels put on decreasing parameters of the
triangle make monotone polygonal strands closed polygons, which are a configuration of the same
class closed in the triangular torus. -/
theorem exists_triangleClosure_eq_closedPoly (hS : IsLevels M S) (h : IsPlanar p M e)
    (hrest : ∀ j < M, ∀ i i', i ≠ i' → e i (j + 1) = e i j ∨ e i' (j + 1) = e i' j) :
    ∃ c : Config (centres p), c.Homotopic (planarConfig h) ∧
      ∀ i, c.triangleClosure i = closedPoly M fun k => sidePoint (e i k) (S k) := by
  have hM : M ≠ 0 := fun h0 => by
    have := hS.first
    rw [show (0 : ℕ) = M from h0.symm, hS.last] at this
    norm_num at this
  have hM' : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hy : ∀ t : I, (M : ℝ) * t ∈ Icc (0 : ℝ) M := fun t =>
    ⟨mul_nonneg hM'.le t.2.1, mul_le_of_le_one_right hM'.le t.2.2⟩
  have hw : ∀ (s t : I) (i : Fin n), sideWeight s (polyLine M (e i) (M * t)) ≠ 0 := fun s t i =>
    (sideWeight_pos s.2 (h.norm_le (hy t).1 (hy t).2)).ne'
  have hcont : ∀ i, Continuous fun w : I × I => sideParam M (e i) S w.1 (M * w.2) := fun i => by
    unfold sideParam
    refine Continuous.div ?_ ?_ fun w => hw w.1 w.2 i
    · simp only [polyLine, sideWeight, smul_eq_mul]; fun_prop
    · simp only [polyLine, sideWeight]; fun_prop
  have hend : ∀ (s : I) i, sideParam M (e i) S s 0 = 3 ∧
      sideParam M (e i) S s M = -3 := fun s i => by
    have h0 := hw s 0 i
    have h1 := hw s 1 i
    simp only [Icc.coe_zero, mul_zero, Icc.coe_one, mul_one, polyLine_zero, polyLine_last] at h0 h1
    simp only [sideParam, polyLine_zero, polyLine_last, hS.first, hS.last]
    exact ⟨mul_div_cancel_left₀ _ h0, mul_div_cancel_left₀ _ h1⟩
  have hmem : ∀ (s : I) (t : I) i, sideParam M (e i) S s (M * t) ∈ Icc (-3 : ℝ) 3 := fun s t i =>
    sideParam_mem hS h hM s.2 i (hy t).1 (hy t).2
  have hin : ∀ (s : I) (t : I) i, t ≠ 0 → t ≠ 1 →
      sideHeight (sideParam M (e i) S s (M * t)) ∈ Ioo (0 : ℝ) 1 := fun s t i h0 h1 => by
    have hI := sideHeight_mem (sideParam M (e i) S s (M * t))
    obtain ⟨j, hj, hj₁, hj₂⟩ := exists_edge hM (hy t).1 (hy t).2
    obtain ⟨-, hl, hu, hl', hu'⟩ := sideParam_edge hS h s.2 i hj hj₁ hj₂
    refine ⟨hI.1.lt_of_ne fun e0 => h0 ?_, hI.2.lt_of_ne fun e1 => h1 ?_⟩
    · have e3 := sideHeight_injOn (hmem s t i) (by norm_num) (e0.symm.trans sideHeight_ends.1.symm)
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have := hu' (e3.trans hS.first.symm)
        rw [Nat.cast_zero, mul_eq_zero] at this
        exact Subtype.ext (this.resolve_left hM'.ne')
      · have := hS.anti 0 j hj0 hj.le
        linarith [hS.first]
    · have e3 := sideHeight_injOn (hmem s t i) (by norm_num) (e1.trans sideHeight_ends.2.symm)
      rcases (Nat.succ_le_of_lt hj).lt_or_eq with hlt | heq
      · have := hS.anti (j + 1) M hlt le_rfl
        linarith [hS.last]
      · subst heq
        have := hl' (e3.trans hS.last.symm)
        push_cast at this hM'
        exact Subtype.ext (by
          show (t : ℝ) = 1
          exact mul_left_cancel₀ hM'.ne' (by linarith))
  let C : I → Config (centres p) := fun s =>
    { path := fun i =>
        { toFun := fun t => (planarPath M (e i) t, sideHeight (sideParam M (e i) S s (M * t)))
          continuous_toFun := (planarPath M (e i)).continuous.prodMk (continuous_sideHeight.comp
            ((hcont i).comp (Continuous.prodMk_right s)))
          source' := by simp [h.path_zero i, (hend s i).1, sideHeight_ends.1]
          target' := by simp [h.path_one i, (hend s i).2, sideHeight_ends.2] }
      mem := fun i t => ⟨h.mem i t, sideHeight_mem _⟩
      height_mem := fun i t h0 h1 => hin s t i h0 h1
      path_ne := fun i i' hii t t' he => by
        obtain ⟨e1, e2⟩ := Prod.mk.inj he
        exact polyLine_ne_of_sideParam_eq hS h hM hrest s.2 hii (hy t) (hy t')
          (sideHeight_injOn (hmem s t i) (hmem s t' i') e2) e1 }
  have hC := Config.homotopic_of_family C fun i => ((planarPath M (e i)).continuous.comp
    continuous_snd).prodMk (continuous_sideHeight.comp (hcont i))
  refine ⟨C 1, hC.symm.trans ?_, fun i => funext fun θ => ?_⟩
  · -- without weights all strands have one strictly monotone height
    let φ : ℝ → ℝ := fun y => sideHeight (polyLine M S y)
    have hcommon : ∀ i (t : I),
        sideHeight (sideParam M (e i) S (0 : I) (M * t)) = φ (M * t) := fun i t => by
      simp only [φ, sideParam, sideWeight, Icc.coe_zero, sub_zero, zero_mul, add_zero, one_mul,
        div_one]
    let ψ : C(I, ℝ) := ⟨fun t => φ (M * t),
      continuous_sideHeight.comp ((continuous_polyLine M S).comp (by fun_prop))⟩
    have hψ0 : ψ 0 = 0 := by simp [ψ, φ, polyLine_zero, hS.first, sideHeight_ends.1]
    have hψ1 : ψ 1 = 1 := by simp [ψ, φ, polyLine_last, hS.last, sideHeight_ends.2]
    have hmono : ∀ {i : Fin n} (x : I) {t t' : I},
        (1 - (x : ℝ)) * ψ t + x * t = (1 - (x : ℝ)) * ψ t' + x * t' → t = t' := by
      intro i x t t' he
      have hinj : Injective ψ := fun a b hab => by
        have hab' : sideHeight (sideParam M (e i) S (0 : I) (M * a)) =
            sideHeight (sideParam M (e i) S (0 : I) (M * b)) := by
          rw [hcommon, hcommon]; exact hab
        exact Subtype.ext (mul_left_cancel₀ hM'.ne' (sideParam_zero_injOn hS h hM i (hy a) (hy b)
          (sideHeight_injOn (hmem 0 a i) (hmem 0 b i) hab')))
      have hs : StrictMono ψ := by
        rcases ψ.continuous.strictMono_of_inj hinj with hs | hs
        · exact hs
        · have := hs (show (0 : I) < 1 from zero_lt_one)
          rw [hψ0, hψ1] at this
          linarith
      have hlow : StrictMono ψ → ∀ {a b : I}, a < b →
          (1 - (x : ℝ)) * ψ a + x * a < (1 - (x : ℝ)) * ψ b + x * b := fun hs a b hab => by
        have hab' : (a : ℝ) < b := hab
        rcases x.2.1.eq_or_lt with h0 | h0
        · rw [← h0]
          simpa using hs hab
        · have := mul_lt_mul_of_pos_left hab' h0
          have := mul_le_mul_of_nonneg_left (hs hab).le (sub_nonneg.2 x.2.2)
          linarith
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (hlow hs hlt).ne he
      · exact (hlow hs hlt).ne' he
    let D : I → Config (centres p) := fun x =>
      { path := fun i =>
          { toFun := fun t => (planarPath M (e i) t, (1 - (x : ℝ)) * ψ t + x * t)
            continuous_toFun := by fun_prop
            source' := by simp [h.path_zero i, hψ0]
            target' := by simp [h.path_one i, hψ1] }
        mem := fun i t => ⟨h.mem i t, by
          have h0 : ψ t ∈ Icc (0 : ℝ) 1 := sideHeight_mem _
          simpa using convex_Icc (0 : ℝ) 1 h0 t.2 (sub_nonneg.2 x.2.2) x.2.1 (by ring)⟩
        height_mem := fun i t h0 h1 => by
          have hI : ψ t ∈ Ioo (0 : ℝ) 1 := by
            have := hin 0 t i h0 h1
            rw [hcommon i t] at this
            exact this
          have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 :=
            ⟨t.2.1.lt_of_ne fun e => h0 (Subtype.ext e.symm),
              t.2.2.lt_of_ne fun e => h1 (Subtype.ext e)⟩
          simpa using convex_Ioo (0 : ℝ) 1 hI ht (sub_nonneg.2 x.2.2) x.2.1 (by ring)
        path_ne := fun i i' hii t t' he => by
          obtain ⟨e1, e2⟩ := Prod.mk.inj he
          obtain rfl := hmono (i := i) x e2
          exact h.ne i i' hii t e1 }
    have hD := Config.homotopic_of_family D fun i =>
      (by fun_prop : Continuous fun w : I × I =>
        (planarPath M (e i) w.2, (1 - (w.1 : ℝ)) * ψ w.2 + w.1 * w.2))
    have e0 : D 0 = C 0 := Config.ext fun i t => Prod.ext rfl (by
      show (1 - ((0 : I) : ℝ)) * ψ t + ((0 : I) : ℝ) * t =
        sideHeight (sideParam M (e i) S (0 : I) (M * t))
      rw [hcommon i t, Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      rfl)
    have e1 : D 1 = planarConfig h := Config.ext fun i t => Prod.ext rfl (by
      show (1 - ((1 : I) : ℝ)) * ψ t + ((1 : I) : ℝ) * t = (t : ℝ)
      simp)
    rwa [e0, e1] at hD
  · let x : I := ⟨_, unitInterval.fract_mem (θ / (2 * π))⟩
    have hend' : sidePoint (e i M) (S M) = sidePoint (e i 0) (S 0) := by
      rw [h.left, h.right, hS.first, hS.last]
      norm_num [sidePoint, sideX, sideY]
    rw [closedPoly_eq_fract,
      closedPoly_mul_two_pi _ hM x.2.1 x.2.2,
      polyLine_congr (w := fun k => sidePoint (e i k) (S k)) (fun k hk => by
        rcases hk.lt_or_eq with hk | rfl
        · rw [Nat.mod_eq_of_lt hk]
        · rw [Nat.mod_self, hend'])]
    show torusPoint 1 ((C 1).curve i (x : ℝ)).1 ((C 1).curve i (x : ℝ)).2 = _
    rw [Config.curve_coe]
    show torusPoint 1 (planarPath M (e i) x) (sideHeight (sideParam M (e i) S (1 : I) (M * x))) = _
    rw [torusPoint_sideHeight (hmem 1 x i), planarPath_apply, Icc.coe_one, mul_comm (x : ℝ) (M : ℝ)]
    obtain ⟨j, hj, hj₁, hj₂⟩ := exists_edge hM (hy x).1 (hy x).2
    rw [sidePoint_sideParam hS h i hj hj₁ hj₂, polyLine_eq _ hj hj₁ hj₂]

end LinkHomotopy

end

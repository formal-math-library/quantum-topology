/-
The Maslov index of a rectangle in the symmetric square of the plane.
-/
import Canon.Lemmas.HeegaardFloer.VietaDiagonal

/-!
# A rectangle in the symmetric square of the plane

In `ℂ²`, the symmetric square of the plane by the sum and the product of a pair, take the
horizontal lines `Im w = 0`, `Im w = 1` as the first family of curves and the vertical lines
`Re w = 0`, `Re w = 1` as the second, as in a grid diagram.  The two tori meet in the two
unordered pairs of opposite corners of the unit square, `{0, 1 + i}` and `{1, i}`.

A Whitney disk from `{0, 1 + i}` to `{1, i}` is a disk whose domain is the unit square: one of
its two points runs along the lower side while the other runs along the upper side, and then
they run along the left and the right side.  Along its boundary the tangent vectors of the
lines are constant, and the discriminant `(P₀ - P₁)²` turns once around zero: the rotation of
the tangent planes of the tori comes from the factor `P₀ - P₁` of the determinant
`τ₀ τ₁ (P₀ - P₁)`, that is, from the derivative of the quotient map.  Every such disk has
Maslov index one: this is the Maslov index of an empty rectangle of a grid diagram.

## Main results

* `HeegaardFloer.SquareModel.torus_hLines_inter_torus_vLines`: the two generators.
* `HeegaardFloer.SquareModel.isCornerAngle_iff`: the corner angle at each of them is `π`.
* `HeegaardFloer.SquareModel.hasMaslovIndex_iff_one_of_isWhitneyDisk`: every Whitney disk from
  `{0, 1 + i}` to `{1, i}` has Maslov index one, and no other Maslov index.
* `HeegaardFloer.SquareModel.isWhitneyDisk_squareDisk`: such a disk.
-/

noncomputable section

namespace HeegaardFloer
namespace SquareModel

open scoped Real
open Complex Metric PlaneModel VietaModel

/-- The two horizontal lines `Im w = 0` and `Im w = 1`. -/
abbrev hLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 1}]

/-- The two vertical lines `Re w = 0` and `Re w = 1`. -/
abbrev vLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 0}, {w : ℂ | w.re = 1}]

/-- The argument of the square of `τ₀ τ₁ (P₀ - P₁)` along the torus of the two vertical lines,
as a function of the point of the symmetric square. -/
def angleV (x : Fin 2 → ℂ) : ℝ :=
  arg (disc x)

/-- A pair of points on the two horizontal lines. -/
theorem forall_mem_hLines_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ hLines k) ↔ (P 0).im = 0 ∧ (P 1).im = 1 := by
  simp [Fin.forall_fin_two]

/-- A pair of points on the two vertical lines. -/
theorem forall_mem_vLines_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ vLines k) ↔ (P 0).re = 0 ∧ (P 1).re = 1 := by
  simp [Fin.forall_fin_two]

/-- On the torus of the two horizontal lines, minus the discriminant is off the negative real
axis: the two points of the pair differ by a number of imaginary part `-1`. -/
theorem neg_disc_mem_slitPlane {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ hLines k) :
    -disc (vieta P) ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := forall_mem_hLines_iff.1 hP
  rw [disc_vieta]
  exact neg_sq_mem_slitPlane (by rw [sub_im, h0, h1]; norm_num)

/-- On the torus of the two vertical lines, the discriminant is off the negative real axis: the
two points of the pair differ by a number of real part `-1`. -/
theorem disc_mem_slitPlane {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ vLines k) :
    disc (vieta P) ∈ slitPlane := by
  obtain ⟨h0, h1⟩ := forall_mem_vLines_iff.1 hP
  rw [disc_vieta, show (P 0 - P 1) ^ 2 = (P 1 - P 0) ^ 2 by ring]
  exact sq_mem_slitPlane (by rw [sub_re, h0, h1]; norm_num)

/-- Along the torus of the two vertical lines, the square of `τ₀ τ₁ (P₀ - P₁)` is a
non-negative multiple of `exp (i angleV)`. -/
theorem sq_eq_angleV {P : Fin 2 → ℂ} (r₀ r₁ : ℝ) :
    ((r₀ : ℂ) * I * (r₁ * I) * (P 0 - P 1)) ^ 2 =
      (((r₀ * r₁) ^ 2 * ‖disc (vieta P)‖ : ℝ) : ℂ) *
        Complex.exp ((angleV (vieta P) : ℝ) * I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (disc (vieta P))
  rw [angleV]
  push_cast
  rw [mul_assoc _ (‖disc (vieta P)‖ : ℂ), h, disc_vieta]
  linear_combination (((r₀ : ℂ) * r₁) ^ 2 * (P 0 - P 1) ^ 2 * (I ^ 2 - 1)) * I_sq

/-- The function `angleα` is an angle function of the torus of the two horizontal lines. -/
theorem isTorusAngle_hLines : IsTorusAngle hLines angleα := by
  intro P hP
  obtain ⟨h0, h1⟩ := forall_mem_hLines_iff.1 hP
  have hslit := neg_disc_mem_slitPlane hP
  refine ⟨?_, fun τ hτ => ?_, ![1, 1], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ‖disc (vieta P)‖, ?_, ?_⟩
  · unfold angleα
    refine ContinuousAt.add ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun x => -disc x) (g := arg)
      (continuousAt_arg hslit) continuous_disc.neg.continuousAt
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists (c := 0) h0).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists (c := 1) h1).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
    rw [hr₀, hr₁, mul_one, mul_one]
    exact sq_eq_alpha r₀ r₁
  · exact (isTangentVector_horizontal_iff_exists (c := 0) h0).2 ⟨1, by simp⟩
  · exact (isTangentVector_horizontal_iff_exists (c := 1) h1).2 ⟨1, by simp⟩
  · have h0' : disc (vieta P) ≠ 0 := fun h => slitPlane_ne_zero hslit (by rw [h, neg_zero])
    exact norm_pos_iff.2 h0'
  · have := sq_eq_alpha (P := P) 1 1
    simpa using this

/-- The function `angleV` is an angle function of the torus of the two vertical lines. -/
theorem isTorusAngle_vLines : IsTorusAngle vLines angleV := by
  intro P hP
  obtain ⟨h0, h1⟩ := forall_mem_vLines_iff.1 hP
  have hslit := disc_mem_slitPlane hP
  refine ⟨?_, fun τ hτ => ?_, ![I, I], Fin.forall_fin_two.2 ⟨?_, ?_⟩, ‖disc (vieta P)‖, ?_, ?_⟩
  · exact ContinuousAt.comp (f := disc) (g := arg) (continuousAt_arg hslit)
      continuous_disc.continuousAt
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_vertical_iff_exists (c := 0) h0).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_vertical_iff_exists (c := 1) h1).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
    rw [hr₀, hr₁]
    exact sq_eq_angleV r₀ r₁
  · exact (isTangentVector_vertical_iff_exists (c := 0) h0).2 ⟨1, by simp⟩
  · exact (isTangentVector_vertical_iff_exists (c := 1) h1).2 ⟨1, by simp⟩
  · exact norm_pos_iff.2 (slitPlane_ne_zero hslit)
  · have := sq_eq_angleV (P := P) 1 1
    simpa using this

/-! ### The two generators and their corner angles -/

/-- The pair `e` of points is a pair of opposite corners of the unit square, the first on the
lower side: `(0, 1 + i)` or `(1, i)`. -/
def IsCornerPair (e : Fin 2 → ℂ) : Prop :=
  e = ![0, 1 + I] ∨ e = ![1, I]

/-- The first corner of a pair is on the lower side, the second on the upper side, and each is
on one of the two vertical lines. -/
theorem IsCornerPair.spec {e : Fin 2 → ℂ} (he : IsCornerPair e) :
    (e 0).im = 0 ∧ (e 1).im = 1 ∧ ∀ k, (e k).re = 0 ∨ (e k).re = 1 := by
  rcases he with rfl | rfl
  · exact ⟨by simp, by simp, Fin.forall_fin_two.2 ⟨Or.inl (by simp), Or.inr (by simp)⟩⟩
  · exact ⟨by simp, by simp, Fin.forall_fin_two.2 ⟨Or.inr (by simp), Or.inl (by simp)⟩⟩

/-- A pair of points on the two horizontal lines that is a pair of opposite corners, as an
unordered pair, is that pair of corners. -/
theorem eq_of_vieta_eq {e p : Fin 2 → ℂ} (he : IsCornerPair e)
    (hp : ∀ k, p k ∈ hLines k) (h : vieta p = vieta e) : p 0 = e 0 ∧ p 1 = e 1 := by
  rcases eq_or_eq_of_vieta_eq h with h1 | ⟨h1, -⟩
  · exact h1
  · exfalso
    have h2 := (forall_mem_hLines_iff.1 hp).1
    rw [h1, he.spec.2.1] at h2
    exact one_ne_zero h2

/-- At a point of one of the two vertical lines, the tangent vectors of their union are real
multiples of `i`. -/
theorem exists_eq_mul_I_of_isTangentVector {p τ : ℂ} (hp : p.re = 0 ∨ p.re = 1)
    (h : IsTangentVector (⋃ j, vLines j) p τ) : ∃ r : ℝ, τ = r * I := by
  have hc : ∀ c : ℝ, IsClosed {w : ℂ | w.re = c} := fun c =>
    isClosed_eq Complex.continuous_re continuous_const
  rcases hp with hp | hp
  · have hsub : (⋃ j, vLines j) ⊆ {w : ℂ | w.re = 0} ∪ {w : ℂ | w.re = 1} :=
      Set.iUnion_subset fun j => by
        fin_cases j
        · exact Set.subset_union_left
        · exact Set.subset_union_right
    refine (isTangentVector_vertical_iff_exists (c := 0) hp).1
      (isTangentVector_of_union (isTangentVector_mono hsub h) hp ?_)
    rw [(hc 1).closure_eq]
    intro h1
    have h2 : p.re = 1 := h1
    rw [hp] at h2
    exact zero_ne_one h2
  · have hsub : (⋃ j, vLines j) ⊆ {w : ℂ | w.re = 1} ∪ {w : ℂ | w.re = 0} :=
      Set.iUnion_subset fun j => by
        fin_cases j
        · exact Set.subset_union_right
        · exact Set.subset_union_left
    refine (isTangentVector_vertical_iff_exists (c := 1) hp).1
      (isTangentVector_of_union (isTangentVector_mono hsub h) hp ?_)
    rw [(hc 0).closure_eq]
    intro h1
    have h2 : p.re = 0 := h1
    rw [hp] at h2
    exact one_ne_zero h2

/-- At a point of one of the two vertical lines, `i` is a tangent vector of their union. -/
theorem isTangentVector_iUnion_vLines {p : ℂ} (hp : p.re = 0 ∨ p.re = 1) :
    IsTangentVector (⋃ j, vLines j) p I := by
  rcases hp with hp | hp
  · exact isTangentVector_mono (Set.subset_iUnion vLines 0)
      ((isTangentVector_vertical_iff_exists (c := 0) hp).2 ⟨1, by simp⟩)
  · exact isTangentVector_mono (Set.subset_iUnion vLines 1)
      ((isTangentVector_vertical_iff_exists (c := 1) hp).2 ⟨1, by simp⟩)

/-- At each of the two generators the corner angle is `π`: two right angles. -/
theorem isCornerAngle_iff {e : Fin 2 → ℂ} (he : IsCornerPair e) {Θ : ℝ} :
    IsCornerAngle vieta hLines vLines (vieta e) Θ ↔ Θ = π := by
  obtain ⟨h0, h1, hv⟩ := he.spec
  constructor
  · rintro ⟨p, ta, tb, hq, hk, rfl⟩
    obtain ⟨hp0, hp1⟩ := eq_of_vieta_eq he (fun k => (hk k).1) hq
    obtain ⟨-, hta0, hta0', htb0, htb0'⟩ := hk 0
    obtain ⟨-, hta1, hta1', htb1, htb1'⟩ := hk 1
    rw [hp0] at hta0 htb0
    rw [hp1] at hta1 htb1
    obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists (c := 0) h0).1 hta0
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists (c := 1) h1).1 hta1
    obtain ⟨s₀, hs₀⟩ := exists_eq_mul_I_of_isTangentVector (hv 0) htb0
    obtain ⟨s₁, hs₁⟩ := exists_eq_mul_I_of_isTangentVector (hv 1) htb1
    have hr₀' : r₀ ≠ 0 := by
      rintro rfl
      exact hta0' (by rw [hr₀]; simp)
    have hr₁' : r₁ ≠ 0 := by
      rintro rfl
      exact hta1' (by rw [hr₁]; simp)
    have hs₀' : s₀ ≠ 0 := by
      rintro rfl
      exact htb0' (by rw [hs₀]; simp)
    have hs₁' : s₁ ≠ 0 := by
      rintro rfl
      exact htb1' (by rw [hs₁]; simp)
    rw [Fin.sum_univ_two, hr₀, hr₁, hs₀, hs₁, lineAngle_real_mul (by simp) hr₀' hs₀',
      lineAngle_real_mul (by simp) hr₁' hs₁', lineAngle_one_I]
    ring
  · rintro rfl
    refine ⟨e, ![1, 1], ![I, I], rfl, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩
    · exact ⟨h0, (isTangentVector_horizontal_iff_exists (c := 0) h0).2 ⟨1, by simp⟩,
        one_ne_zero, isTangentVector_iUnion_vLines (hv 0), I_ne_zero⟩
    · exact ⟨h1, (isTangentVector_horizontal_iff_exists (c := 1) h1).2 ⟨1, by simp⟩,
        one_ne_zero, isTangentVector_iUnion_vLines (hv 1), I_ne_zero⟩
    · rw [Fin.sum_univ_two]
      change π = lineAngle 1 I + lineAngle 1 I
      rw [lineAngle_one_I]
      ring

/-- The discriminant of the pair `{0, 1 + i}` is `2i`. -/
theorem disc_vieta_straight : disc (vieta ![0, 1 + I]) = ((2 : ℝ) : ℂ) * I := by
  rw [disc_vieta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination I_sq

/-- The discriminant of the pair `{1, i}` is `-2i`. -/
theorem disc_vieta_crossed : disc (vieta ![1, I]) = ((2 : ℝ) : ℂ) * -I := by
  rw [disc_vieta]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  linear_combination I_sq

/-- At the generator `{0, 1 + i}` the two angle functions agree. -/
theorem angleV_sub_angleα_straight :
    angleV (vieta ![0, 1 + I]) - angleα (vieta ![0, 1 + I]) = 0 := by
  have h : -disc (vieta ![0, 1 + I]) = ((2 : ℝ) : ℂ) * -I := by
    rw [disc_vieta_straight]
    ring
  rw [angleV, angleα, h, disc_vieta_straight, Complex.arg_real_mul _ two_pos,
    Complex.arg_real_mul _ two_pos, Complex.arg_I, Complex.arg_neg_I]
  ring

/-- At the generator `{1, i}` the two angle functions differ by a full turn. -/
theorem angleV_sub_angleα_crossed :
    angleV (vieta ![1, I]) - angleα (vieta ![1, I]) = -(2 * π) := by
  have h : -disc (vieta ![1, I]) = ((2 : ℝ) : ℂ) * I := by
    rw [disc_vieta_crossed]
    ring
  rw [angleV, angleα, h, disc_vieta_crossed, Complex.arg_real_mul _ two_pos,
    Complex.arg_real_mul _ two_pos, Complex.arg_I, Complex.arg_neg_I]
  ring

/-! ### The Maslov index -/

/-- Along the boundary of a Whitney disk between the two tori, from a generator to a generator,
the disk has Maslov index `μ` exactly when `2π μ` is the difference of the values at the two
generators of the difference of the two angle functions, whatever the trivialisation. -/
theorem hasMaslovIndex_iff_of_isWhitneyDisk {ex ey : Fin 2 → ℂ} (hex : IsCornerPair ex)
    (hey : IsCornerPair ey) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta hLines) (torus.model vieta vLines) (vieta ex) (vieta ey) U)
    {μ : ℤ} :
    HasMaslovIndex vieta hLines vLines (vieta ex) (vieta ey) U μ ↔
      2 * π * μ = (angleV (vieta ex) - angleα (vieta ex)) -
        (angleV (vieta ey) - angleα (vieta ey)) := by
  rw [hasMaslovIndex_iff_of_isTorusAngle isTorusAngle_hLines isTorusAngle_vLines
    (fun Θ => isCornerAngle_iff hex) (fun Θ => isCornerAngle_iff hey) hU]
  constructor <;> intro h <;> linarith

/-- Every Whitney disk from `{0, 1 + i}` to `{1, i}` has Maslov index one, and no other Maslov
index. -/
theorem hasMaslovIndex_iff_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta hLines) (torus.model vieta vLines) (vieta ![0, 1 + I])
      (vieta ![1, I]) U) {μ : ℤ} :
    HasMaslovIndex vieta hLines vLines (vieta ![0, 1 + I]) (vieta ![1, I]) U μ ↔ μ = 1 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inr rfl) hU,
    angleV_sub_angleα_straight, angleV_sub_angleα_crossed]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) - 1) = 0 := by linarith
    have h3 : (μ : ℝ) - 1 = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · exact h4
    have h4 : (μ : ℝ) = 1 := by linarith
    exact_mod_cast h4
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk from `{1, i}` to `{0, 1 + i}` has Maslov index minus one, and no other
Maslov index. -/
theorem hasMaslovIndex_iff_neg_one_of_isWhitneyDisk {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta hLines) (torus.model vieta vLines) (vieta ![1, I])
      (vieta ![0, 1 + I]) U) {μ : ℤ} :
    HasMaslovIndex vieta hLines vLines (vieta ![1, I]) (vieta ![0, 1 + I]) U μ ↔ μ = -1 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk (Or.inr rfl) (Or.inl rfl) hU,
    angleV_sub_angleα_straight, angleV_sub_angleα_crossed]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : (2 * π) * ((μ : ℝ) + 1) = 0 := by linarith
    have h3 : (μ : ℝ) + 1 = 0 := by
      rcases mul_eq_zero.1 h2 with h4 | h4
      · linarith
      · exact h4
    have h4 : (μ : ℝ) = -1 := by linarith
    exact_mod_cast h4
  · rintro rfl
    push_cast
    ring

/-- Every Whitney disk from one of the two generators to itself has Maslov index zero, and no
other Maslov index. -/
theorem hasMaslovIndex_iff_zero_of_isWhitneyDisk {e : Fin 2 → ℂ} (he : IsCornerPair e)
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta hLines) (torus.model vieta vLines) (vieta e) (vieta e) U)
    {μ : ℤ} :
    HasMaslovIndex vieta hLines vLines (vieta e) (vieta e) U μ ↔ μ = 0 := by
  rw [hasMaslovIndex_iff_of_isWhitneyDisk he he hU, sub_self]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h3 : (μ : ℝ) = 0 := by
      rcases mul_eq_zero.1 h with h4 | h4
      · linarith
      · exact h4
    exact_mod_cast h3
  · rintro rfl
    push_cast
    ring

/-! ### The generators -/

/-- The two tori meet in exactly two points: the unordered pairs `{0, 1 + i}` and `{1, i}` of
opposite corners of the unit square. -/
theorem torus_hLines_inter_torus_vLines :
    torus.model vieta hLines ∩ torus.model vieta vLines = {vieta ![0, 1 + I], vieta ![1, I]} := by
  ext x
  constructor
  · rintro ⟨⟨P, hP, rfl⟩, Q, hQ, hPQ⟩
    obtain ⟨hP0, hP1⟩ := forall_mem_hLines_iff.1 hP
    obtain ⟨hQ0, hQ1⟩ := forall_mem_vLines_iff.1 hQ
    rcases eq_or_eq_of_vieta_eq hPQ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      have e0 : P 0 = 0 := Complex.ext (by rw [← h0]; simpa using hQ0) (by simpa using hP0)
      have e1 : P 1 = 1 + I := Complex.ext (by rw [← h1]; simpa using hQ1) (by simpa using hP1)
      have hP' : P = ![0, 1 + I] := by
        funext k
        fin_cases k
        · exact e0
        · exact e1
      rw [hP']
    · right
      have e0 : P 0 = 1 := Complex.ext (by rw [← h1]; simpa using hQ1) (by simpa using hP0)
      have e1 : P 1 = I := Complex.ext (by rw [← h0]; simpa using hQ0) (by simpa using hP1)
      have hP' : P = ![1, I] := by
        funext k
        fin_cases k
        · exact e0
        · exact e1
      rw [Set.mem_singleton_iff, hP']
  · rintro (rfl | rfl)
    · exact ⟨⟨![0, 1 + I], forall_mem_hLines_iff.2 (by simp), rfl⟩,
        ![0, 1 + I], forall_mem_vLines_iff.2 (by simp), rfl⟩
    · exact ⟨⟨![1, I], forall_mem_hLines_iff.2 (by simp), rfl⟩,
        ![I, 1], forall_mem_vLines_iff.2 (by simp), vieta_swap _ _⟩

/-! ### A disk whose domain is the unit square -/

/-- The second coordinate, the product of the pair, of a disk whose domain is the unit square:
for `z = x + i y` it is `x √(1 - y²) / 4 + i (1 + y) / 2`. -/
def squareProduct (z : ℂ) : ℂ :=
  ((z.re * √(1 - z.im ^ 2) / 4 : ℝ) : ℂ) + ((1 + z.im) / 2 : ℝ) * I

/-- The product coordinate is continuous. -/
theorem continuous_squareProduct : Continuous squareProduct := by
  unfold squareProduct
  fun_prop

/-- On the unit circle, to the right of the imaginary axis, the product coordinate is the
product of the points `m` of the lower side and `1 - m + i` of the upper side of the unit
square, for `m = (1 + y) / 2`. -/
theorem squareProduct_of_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ z.re) :
    squareProduct z = (((1 + z.im) / 2 : ℝ) : ℂ) * ((1 - (1 + z.im) / 2 : ℝ) + I) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    linarith
  have h2 : √(1 - z.im ^ 2) = z.re := by
    rw [show 1 - z.im ^ 2 = z.re ^ 2 by linarith, Real.sqrt_sq hre]
  rw [squareProduct, h2]
  apply Complex.ext
  · simp
    nlinarith
  · simp

/-- On the unit circle, to the left of the imaginary axis, the product coordinate is the
product of the points `i m` of the left side and `1 + i (1 - m)` of the right side of the unit
square, for `m = (1 + y) / 2`. -/
theorem squareProduct_of_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    squareProduct z =
      (I * ((1 + z.im) / 2 : ℝ)) * (1 + I * (1 - (1 + z.im) / 2 : ℝ)) := by
  have h1 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, normSq_apply] at this
    linarith
  have h2 : √(1 - z.im ^ 2) = -z.re := by
    rw [show 1 - z.im ^ 2 = (-z.re) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
  rw [squareProduct, h2]
  apply Complex.ext
  · simp
    nlinarith
  · simp

/-- A disk of the symmetric square whose domain is the unit square: the sum of its two points
is `1 + i` throughout, and their product is `x √(1 - y²) / 4 + i (1 + y) / 2` at `z = x + i y`.
Along the right half of the unit circle the two points run along the lower and the upper side
of the square, along the left half along its left and its right side. -/
def squareDisk : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ) :=
  ⟨fun z => ![1 + I, squareProduct z], continuous_pi fun k => by
    fin_cases k
    · exact continuous_const
    · exact continuous_squareProduct.comp continuous_subtype_val⟩

/-- The value of the disk at `z`. -/
theorem squareDisk_apply (z : closedBall (0 : ℂ) 1) :
    squareDisk z = ![1 + I, squareProduct z] :=
  rfl

/-- The disk is a Whitney disk from `{0, 1 + i}` to `{1, i}` between the torus of the two
horizontal lines and the torus of the two vertical lines. -/
theorem isWhitneyDisk_squareDisk :
    IsWhitneyDisk (torus.model vieta hLines) (torus.model vieta vLines) (vieta ![0, 1 + I]) (vieta ![1, I])
      squareDisk := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hn hre => ?_, fun z hn hre => ?_⟩
  · rw [squareDisk_apply, hz]
    funext k
    fin_cases k
    · simp [vieta]
    · simp [vieta, squareProduct]
  · rw [squareDisk_apply, hz]
    funext k
    fin_cases k
    · simp [vieta, add_comm]
    · simp [vieta, squareProduct]
  · refine ⟨![(((1 + (z : ℂ).im) / 2 : ℝ) : ℂ), ((1 - (1 + (z : ℂ).im) / 2 : ℝ) : ℂ) + I],
      forall_mem_hLines_iff.2 (by simp), ?_⟩
    rw [squareDisk_apply, squareProduct_of_re_nonneg hn hre]
    funext k
    fin_cases k
    · simp [vieta]
      ring
    · simp [vieta]
  · refine ⟨![I * (((1 + (z : ℂ).im) / 2 : ℝ) : ℂ),
      1 + I * ((1 - (1 + (z : ℂ).im) / 2 : ℝ) : ℂ)], forall_mem_vLines_iff.2 (by simp), ?_⟩
    rw [squareDisk_apply, squareProduct_of_re_nonpos hn hre]
    funext k
    fin_cases k
    · simp [vieta]
      ring
    · simp [vieta]

/-- The disk has Maslov index one, and no other Maslov index. -/
theorem hasMaslovIndex_squareDisk_iff {μ : ℤ} :
    HasMaslovIndex vieta hLines vLines (vieta ![0, 1 + I]) (vieta ![1, I]) squareDisk μ ↔
      μ = 1 :=
  hasMaslovIndex_iff_one_of_isWhitneyDisk isWhitneyDisk_squareDisk

end SquareModel

end HeegaardFloer

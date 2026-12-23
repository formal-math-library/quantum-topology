/-
Disks in the symmetric square of the plane that pass through the diagonal: the Maslov index of
a bigon with a point of the pair inside it.
-/
import Canon.Lemmas.HeegaardFloer.VietaModel

/-!
# Disks through the diagonal of the symmetric square of the plane

In the symmetric square `ℂ²` of the plane, given by the sum and the product of a pair, the
tangent planes of the torus of two curves are spanned by the images of the tangent vectors of
the curves under the derivative of the quotient map.  This derivative degenerates on the
diagonal, and the determinant that measures the rotation of the tangent planes contains the
factor `P₀ - P₁`, the difference of the two points of the pair.  Along the boundary of a disk
that passes through the diagonal this factor turns around zero, and each turn adds two to the
Maslov index.

The example treated: the lines `Im w = 0`, `Im w = 1 / 2` and the vertical diameter of the open
unit disk together with the unit circle without the point `-i`.  The point `i / 2` of the second
line and of the diameter lies inside the upper half disk, the bigon between the first line and
the circle.  The conformal map of the disk onto the half disk, together with the fixed point
`i / 2`, is a holomorphic disk from `{-1, i / 2}` to `{1, i / 2}`; at `-1 / 7` it passes
through the point `{i / 2, i / 2}` of the diagonal, and its Maslov index is `3`: the index `1`
of the bigon plus `2`.

## Main results

* `HeegaardFloer.VietaModel.boundaryAngle_sum_of_isTorusAngle`,
  `HeegaardFloer.VietaModel.hasMaslovIndex_iff_of_isTorusAngle`: the rotation of the tangent
  planes along the boundary and the Maslov index of a Whitney disk in the symmetric square
  between two tori with angle functions.
* `HeegaardFloer.VietaModel.hasMaslovIndex_inside_iff_three_of_isWhitneyDisk`: every Whitney
  disk from `{-1, i / 2}` to `{1, i / 2}` has Maslov index three and no other.
* `HeegaardFloer.VietaModel.isWhitneyDisk_pairDisk_bigonDisk_inside`,
  `HeegaardFloer.VietaModel.isHolomorphicDisk_pairDisk_bigonDisk_inside`,
  `HeegaardFloer.VietaModel.pairDisk_bigonDisk_inside_apply`: the holomorphic disk, and the
  point where it meets the diagonal.
-/

noncomputable section

namespace HeegaardFloer
namespace VietaModel

open scoped Manifold ContDiff Real Topology ComplexConjugate
open Complex Metric ModelDisk PlaneModel

/-! ### Angle functions on a torus -/

/-- The function `g` on the symmetric square is an *angle function* of the torus of the family
`c` of two curves: at every point of the torus, the image of a pair `P` of points of the curves,
it is continuous; for all tangent vectors `τ₀`, `τ₁` of the curves at `P` the square of
`τ₀ τ₁ (P₀ - P₁)` is a non-negative multiple of `exp (i g)`; and for some tangent vectors the
multiple is positive. -/
def IsTorusAngle (c : Fin 2 → Set ℂ) (g : (Fin 2 → ℂ) → ℝ) : Prop :=
  ∀ P : Fin 2 → ℂ, (∀ k, P k ∈ c k) → ContinuousAt g (vieta P) ∧
    (∀ τ : Fin 2 → ℂ, (∀ k, IsTangentVector (c k) (P k) (τ k)) →
      ∃ r : ℝ, 0 ≤ r ∧ (τ 0 * τ 1 * (P 0 - P 1)) ^ 2 = r * Complex.exp (g (vieta P) * I)) ∧
    ∃ τ : Fin 2 → ℂ, (∀ k, IsTangentVector (c k) (P k) (τ k)) ∧
      ∃ r : ℝ, 0 < r ∧ (τ 0 * τ 1 * (P 0 - P 1)) ^ 2 = r * Complex.exp (g (vieta P) * I)

/-- An angle function of a torus is continuous along every set of points of the boundary circle
that a disk of the symmetric square sends into the torus. -/
theorem continuousOn_of_isTorusAngle {c : Fin 2 → Set ℂ} {g : (Fin 2 → ℂ) → ℝ}
    (hc : IsTorusAngle c g) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)} {s : Set ℝ}
    (hU : ∀ t ∈ s, U (circlePt t) ∈ torus.model vieta c) :
    ContinuousOn (fun t => g (U (circlePt t))) s := by
  have hcont : Continuous fun t => U (circlePt t) := U.continuous.comp continuous_circlePt
  intro t ht
  obtain ⟨P, hP, hPt⟩ := hU t ht
  have h := (hc P hP).1
  rw [hPt] at h
  exact (ContinuousAt.comp (f := fun t => U (circlePt t)) (g := g) h
    hcont.continuousAt).continuousWithinAt

/-- Along the boundary of a Whitney disk of the symmetric square of the plane between two tori
with angle functions `gα` and `gβ`, the tangent planes of the tori turn, in any trivialisation,
by the increase of `gα - gβ` from the first end to the second: this is the sum of the increases
of the two boundary angles. -/
theorem boundaryAngle_sum_of_isTorusAngle {a b : Fin 2 → Set ℂ} {x y : Fin 2 → ℂ}
    {gα gβ : (Fin 2 → ℂ) → ℝ} (hα : IsTorusAngle a gα) (hβ : IsTorusAngle b gβ)
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta a) (torus.model vieta b) x y U)
    {Ψ : ℂ → (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ)} {ϑα ϑβ : ℝ → ℝ} (hΨ : IsTrivialization U Ψ)
    (hϑα : IsBoundaryAngle vieta a U Ψ (-(π / 2)) (π / 2) ϑα)
    (hϑβ : IsBoundaryAngle vieta b U Ψ (π / 2) (3 * π / 2) ϑβ) :
    (ϑα (π / 2) - ϑα (-(π / 2))) + (ϑβ (3 * π / 2) - ϑβ (π / 2)) =
      (gα y - gα x) + (gβ x - gβ y) := by
  obtain ⟨hUx, hUy, hUα, hUβ⟩ := hU
  have hgα : ContinuousOn (fun t => gα (U (circlePt t))) (Set.Icc (-(π / 2)) (π / 2)) :=
    continuousOn_of_isTorusAngle hα fun t ht =>
      hUα (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
  have hgβ : ContinuousOn (fun t => gβ (U (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) :=
    continuousOn_of_isTorusAngle hβ fun t ht =>
      hUβ (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
  have e1 : U (circlePt (-(π / 2))) = x := hUx _ coe_circlePt_neg_pi_div_two
  have e2 : U (circlePt (π / 2)) = y := hUy _ coe_circlePt_pi_div_two
  have e3 : U (circlePt (3 * π / 2)) = x := hUx _ coe_circlePt_three_pi_div_two
  have e : -(π / 2) + 2 * π = 3 * π / 2 := by ring
  have key := sub_add_sub_eq_zero_of_exp_eq (continuousOn_det hΨ)
    (fun z hz => det_ne_zero hΨ hz) 2 (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (ϑ₁ := fun t => ϑα t - gα (U (circlePt t))) (ϑ₂ := fun t => ϑβ t - gβ (U (circlePt t)))
    (hϑα.1.sub hgα) (by rw [e]; exact hϑβ.1.sub hgβ)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑα ht fun P τ hP hτ => by
      have h := (hα P fun k => (hτ k).1).2.1 τ fun k => (hτ k).2
      rwa [hP] at h)
    (fun t ht => exp_eq_of_isBoundaryAngle hϑβ (by rwa [e] at ht) fun P τ hP hτ => by
      have h := (hβ P fun k => (hτ k).1).2.1 τ fun k => (hτ k).2
      rwa [hP] at h)
  rw [e] at key
  simp only [e1, e2, e3] at key
  linarith

/-- The Maslov index of a Whitney disk of the symmetric square of the plane between two tori
with angle functions `gα` and `gβ`, from a point with the only corner angle `Θx` to a point with
the only corner angle `Θy`: the disk has Maslov index `μ` exactly when `2π μ` is the increase of
`gα - gβ` from the first point to the second plus `2 (Θy - Θx)`. -/
theorem hasMaslovIndex_iff_of_isTorusAngle {a b : Fin 2 → Set ℂ} {x y : Fin 2 → ℂ}
    {gα gβ : (Fin 2 → ℂ) → ℝ} {Θx Θy : ℝ} (hα : IsTorusAngle a gα) (hβ : IsTorusAngle b gβ)
    (hx : ∀ Θ, IsCornerAngle vieta a b x Θ ↔ Θ = Θx)
    (hy : ∀ Θ, IsCornerAngle vieta a b y Θ ↔ Θ = Θy)
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta a) (torus.model vieta b) x y U) {μ : ℤ} :
    HasMaslovIndex vieta a b x y U μ ↔
      2 * π * μ = (gα y - gα x) + (gβ x - gβ y) + 2 * (Θy - Θx) := by
  constructor
  · rintro ⟨Ψ, ϑα, ϑβ, Θx', Θy', hΨ, hϑα, hϑβ, hcx, hcy, hμ⟩
    rw [(hx _).1 hcx, (hy _).1 hcy, boundaryAngle_sum_of_isTorusAngle hα hβ hU hΨ hϑα hϑβ] at hμ
    exact hμ
  · intro h
    obtain ⟨hUx, hUy, hUα, hUβ⟩ := hU
    -- the pairs of points over the two boundary arcs
    have hPα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), ∃ P : Fin 2 → ℂ,
        (∀ k, P k ∈ a k) ∧ vieta P = U (circlePt t) := fun t ht =>
      hUα (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    have hPβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), ∃ P : Fin 2 → ℂ,
        (∀ k, P k ∈ b k) ∧ vieta P = U (circlePt t) := fun t ht =>
      hUβ (circlePt t) (norm_circlePt t) (by rw [re_circlePt]; exact cos_nonpos_of_mem ht)
    have hgα : ContinuousOn (fun t => gα (U (circlePt t))) (Set.Icc (-(π / 2)) (π / 2)) :=
      continuousOn_of_isTorusAngle hα hPα
    have hgβ : ContinuousOn (fun t => gβ (U (circlePt t))) (Set.Icc (π / 2) (3 * π / 2)) :=
      continuousOn_of_isTorusAngle hβ hPβ
    -- the ends
    have e1 : U (circlePt (-(π / 2))) = x := hUx _ coe_circlePt_neg_pi_div_two
    have e2 : U (circlePt (π / 2)) = y := hUy _ coe_circlePt_pi_div_two
    have e3 : U (circlePt (3 * π / 2)) = x := hUx _ coe_circlePt_three_pi_div_two
    choose! Pα hPα' using hPα
    choose! Pβ hPβ' using hPβ
    have hτα : ∀ t ∈ Set.Icc (-(π / 2)) (π / 2), ∃ τ : Fin 2 → ℂ,
        (∀ k, IsTangentVector (a k) (Pα t k) (τ k)) ∧ ∃ r : ℝ, 0 < r ∧
          (τ 0 * τ 1 * (Pα t 0 - Pα t 1)) ^ 2 =
            r * Complex.exp (gα (U (circlePt t)) * I) := by
      intro t ht
      obtain ⟨hP, hPt⟩ := hPα' t ht
      have h := (hα (Pα t) hP).2.2
      rwa [hPt] at h
    have hτβ : ∀ t ∈ Set.Icc (π / 2) (3 * π / 2), ∃ τ : Fin 2 → ℂ,
        (∀ k, IsTangentVector (b k) (Pβ t k) (τ k)) ∧ ∃ r : ℝ, 0 < r ∧
          (τ 0 * τ 1 * (Pβ t 0 - Pβ t 1)) ^ 2 =
            r * Complex.exp (gβ (U (circlePt t)) * I) := by
      intro t ht
      obtain ⟨hP, hPt⟩ := hPβ' t ht
      have h := (hβ (Pβ t) hP).2.2
      rwa [hPt] at h
    choose! τα hτα' using hτα
    choose! τβ hτβ' using hτβ
    refine hasMaslovIndex_of (Pα := Pα) (τα := τα) (Pβ := Pβ) (τβ := τβ) hgα hgβ
      (fun t ht => ⟨(hPα' t ht).2, fun k => ⟨(hPα' t ht).1 k, (hτα' t ht).1 k⟩, (hτα' t ht).2⟩)
      (fun t ht => ⟨(hPβ' t ht).2, fun k => ⟨(hPβ' t ht).1 k, (hτβ' t ht).1 k⟩, (hτβ' t ht).2⟩)
      ((hx Θx).2 rfl) ((hy Θy).2 rfl) ?_
    rw [e1, e2, e3]
    exact h

/-- A tangent vector of a subset at one of its points is a tangent vector of the intersection of
the subset with a neighbourhood of the point. -/
theorem isTangentVector_inter_of_mem_nhds {A O : Set ℂ} {p τ : ℂ} (h : IsTangentVector A p τ)
    (hp : p ∈ A) (hO : O ∈ 𝓝 p) : IsTangentVector (A ∩ O) p τ := by
  classical
  obtain ⟨γ, h0, hγ, hc, hd⟩ := h
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ O := by
    have hO' : O ∈ 𝓝 (γ 0) := by rwa [h0]
    exact hc hO'
  have heq : (fun t => if γ t ∈ O then γ t else p) =ᶠ[𝓝 0] γ := by
    filter_upwards [hev] with t ht
    rw [if_pos ht]
  refine ⟨fun t => if γ t ∈ O then γ t else p, ?_, fun t => ?_, ?_, ?_⟩
  · change (if γ 0 ∈ O then γ 0 else p) = p
    split_ifs
    · exact h0
    · rfl
  · change (if γ t ∈ O then γ t else p) ∈ A ∩ O
    split_ifs with hO'
    · exact ⟨hγ t, hO'⟩
    · exact ⟨hp, mem_of_mem_nhds hO⟩
  · exact hc.congr heq.symm
  · exact hd.congr_of_eventuallyEq heq

/-- The argument of the square of a number of the open right half plane is twice its
argument. -/
theorem arg_sq_of_re_pos {w : ℂ} (h : 0 < w.re) : arg (w ^ 2) = 2 * arg w := by
  have hw : w ≠ 0 := fun h0 => by simp [h0] at h
  have habs : |arg w| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h)
  rw [abs_lt] at habs
  rw [sq, Complex.arg_mul hw hw ⟨by linarith, by linarith⟩]
  ring

/-! ### A point inside the bigon: two horizontal lines, a diameter and the unit circle

The curves `a₀ = {Im = 0}`, `a₁ = {Im = 1 / 2}` and `b₀ =` the vertical diameter of the open
unit disk, `b₁ =` the unit circle without the point `-i`.  The point `i / 2`, where `a₁` meets
`b₀`, lies inside the upper half disk, the bigon between `a₀` and `b₁` with the corners `±1`.
A Whitney disk from `{-1, i / 2}` to `{1, i / 2}` whose first point sweeps the bigon, the second
staying at `i / 2`, passes through the diagonal of the symmetric square; there the derivative of
the quotient map degenerates, and the factor `P₀ - P₁` of the determinant turns once around
zero along the boundary.  So the Maslov index is `3`, not the index `1` of the bigon. -/

/-- The two horizontal lines `Im w = 0` and `Im w = 1 / 2`. -/
abbrev nearLines : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.im = 0}, {w : ℂ | w.im = 1 / 2}]

/-- The vertical diameter of the open unit disk and the unit circle without the point `-i`. -/
abbrev diameterCurves : Fin 2 → Set ℂ :=
  ![{w : ℂ | w.re = 0 ∧ ‖w‖ < 1}, {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I}]

/-- A pair of points on the two horizontal lines. -/
theorem forall_mem_nearLines_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ nearLines k) ↔ (P 0).im = 0 ∧ (P 1).im = 1 / 2 := by
  simp [Fin.forall_fin_two]

/-- A pair of points on the diameter and on the circle. -/
theorem forall_mem_diameterCurves_iff {P : Fin 2 → ℂ} :
    (∀ k, P k ∈ diameterCurves k) ↔
      ((P 0).re = 0 ∧ ‖P 0‖ < 1) ∧ P 1 ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  simp [Fin.forall_fin_two]

/-- The function `angleα` is an angle function of the torus of two different horizontal
lines. -/
theorem isTorusAngle_horizontal {c₀ c₁ : ℝ} (h : c₀ ≠ c₁) :
    IsTorusAngle ![{w : ℂ | w.im = c₀}, {w : ℂ | w.im = c₁}] angleα := by
  intro P hP
  have h0 : (P 0).im = c₀ := hP 0
  have h1 : (P 1).im = c₁ := hP 1
  have hslit : -disc (vieta P) ∈ slitPlane := by
    rw [disc_vieta]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact neg_sq_mem_slitPlane (by rw [sub_im, h0, h1]; linarith)
    · have h2 := neg_sq_mem_slitPlane (w := P 1 - P 0) (by rw [sub_im, h0, h1]; linarith)
      rwa [show (P 1 - P 0) ^ 2 = (P 0 - P 1) ^ 2 by ring] at h2
  refine ⟨?_, fun τ hτ => ?_, ![1, 1], fun k => ?_, ‖disc (vieta P)‖, ?_, ?_⟩
  · unfold angleα
    refine ContinuousAt.add ?_ continuousAt_const
    exact ContinuousAt.comp (f := fun x => -disc x) (g := arg)
      (continuousAt_arg hslit) continuous_disc.neg.continuousAt
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists h0).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists h1).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖disc (vieta P)‖, by positivity, ?_⟩
    rw [hr₀, hr₁, mul_one, mul_one]
    exact sq_eq_alpha r₀ r₁
  · fin_cases k
    · exact (isTangentVector_horizontal_iff_exists h0).2 ⟨1, by simp⟩
    · exact (isTangentVector_horizontal_iff_exists h1).2 ⟨1, by simp⟩
  · have h0' : disc (vieta P) ≠ 0 := fun h => slitPlane_ne_zero hslit (by rw [h, neg_zero])
    exact norm_pos_iff.2 h0'
  · have := sq_eq_alpha (P := P) 1 1
    simpa using this

/-- The function `angleα` is an angle function of the torus of the two horizontal lines. -/
theorem isTorusAngle_nearLines : IsTorusAngle nearLines angleα :=
  isTorusAngle_horizontal (by norm_num)

/-- For a pair with sum `s` and product `p`, one point on the imaginary axis inside the unit
circle and the other on the unit circle, the point on the circle is `s / (1 - conj p)`. -/
def outerRoot (x : Fin 2 → ℂ) : ℂ :=
  x 0 / (1 - conj (x 1))

/-- For a pair of a point inside the unit circle and a point on it, `1` minus the conjugate of
the product is not zero. -/
theorem one_sub_conj_ne_zero {P : Fin 2 → ℂ} (h0 : ‖P 0‖ < 1) (h1 : ‖P 1‖ = 1) :
    1 - conj (vieta P 1) ≠ 0 := by
  intro h
  have h2 : conj (vieta P 1) = 1 := (sub_eq_zero.1 h).symm
  have h3 : ‖conj (vieta P 1)‖ = ‖P 0‖ := by
    rw [Complex.norm_conj, vieta_one, norm_mul, h1, mul_one]
  rw [h2, norm_one] at h3
  exact h0.ne h3.symm

/-- For a pair of a point inside the unit circle and a point on it, `1` plus the conjugate of
the product lies in the open right half plane. -/
theorem re_one_add_conj_pos {P : Fin 2 → ℂ} (h0 : ‖P 0‖ < 1) (h1 : ‖P 1‖ = 1) :
    0 < (1 + conj (vieta P 1)).re := by
  have h3 : ‖vieta P 1‖ < 1 := by
    rw [vieta_one, norm_mul, h1, mul_one]
    exact h0
  have h4 : |(vieta P 1).re| ≤ ‖vieta P 1‖ := Complex.abs_re_le_norm _
  rw [add_re, one_re, conj_re]
  linarith [neg_abs_le (vieta P 1).re]

/-- The point on the circle of a pair of a point on the diameter and a point on the circle. -/
theorem outerRoot_vieta {P : Fin 2 → ℂ} (hre : (P 0).re = 0) (h0 : ‖P 0‖ < 1) (h1 : ‖P 1‖ = 1) :
    outerRoot (vieta P) = P 1 := by
  have hc : conj (P 0) = -P 0 := by
    apply Complex.ext <;> simp [hre]
  have hn : P 1 * conj (P 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  rw [outerRoot, div_eq_iff (one_sub_conj_ne_zero h0 h1), vieta_zero, vieta_one, map_mul, hc]
  linear_combination (-(P 0)) * hn

/-- The argument of the square of `τ₀ τ₁ (P₀ - P₁)` along the torus of the diameter and the
circle, as a function of the point of the symmetric square. -/
def angleδ (x : Fin 2 → ℂ) : ℝ :=
  4 * (arg (-I * outerRoot x) + π / 2) + 2 * arg (1 + conj (x 1))

/-- Along the torus of the diameter and the circle, the square of `τ₀ τ₁ (P₀ - P₁)` is a
non-negative multiple of `exp (i angleδ)`. -/
theorem sq_eq_delta {P : Fin 2 → ℂ} (hP : ∀ k, P k ∈ diameterCurves k) (r₀ r₁ : ℝ) :
    ((r₀ : ℂ) * I * (r₁ * (I * P 1)) * (P 0 - P 1)) ^ 2 =
      (((r₀ * r₁) ^ 2 * ‖1 + conj (vieta P 1)‖ ^ 2 : ℝ) : ℂ) *
        Complex.exp ((angleδ (vieta P) : ℝ) * I) := by
  obtain ⟨⟨hre, h0⟩, h1, -⟩ := forall_mem_diameterCurves_iff.1 hP
  have hc : conj (P 0) = -P 0 := by
    apply Complex.ext <;> simp [hre]
  have hn : P 1 * conj (P 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    norm_num
  have e1 := eq_exp_arg_neg_I_mul h1
  have e2 := Complex.norm_mul_exp_arg_mul_I (1 + conj (vieta P 1))
  have e3 : Complex.exp ((angleδ (vieta P) : ℝ) * I) =
      Complex.exp ((arg (-I * P 1) + π / 2 : ℝ) * I) ^ 4 *
        Complex.exp (arg (1 + conj (vieta P 1)) * I) ^ 2 := by
    rw [angleδ, outerRoot_vieta hre h0 h1, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e4 : P 1 * (P 0 - P 1) = -(P 1 ^ 2 * (1 + conj (vieta P 1))) := by
    rw [vieta_one, map_mul, hc]
    linear_combination (-(P 0 * P 1)) * hn
  rw [e3, ← e1]
  have e5 : ((r₀ : ℂ) * I * (r₁ * (I * P 1)) * (P 0 - P 1)) ^ 2 =
      ((r₀ : ℂ) * r₁) ^ 2 * (P 1 * (P 0 - P 1)) ^ 2 := by
    linear_combination (((r₀ : ℂ) * r₁) ^ 2 * (P 1 * (P 0 - P 1)) ^ 2 * (I ^ 2 - 1)) * I_sq
  rw [e5, e4]
  push_cast
  have e6 : ((r₀ : ℂ) * r₁) ^ 2 * (‖1 + conj (vieta P 1)‖ : ℂ) ^ 2 *
      (P 1 ^ 4 * Complex.exp (arg (1 + conj (vieta P 1)) * I) ^ 2) = ((r₀ : ℂ) * r₁) ^ 2 *
        P 1 ^ 4 * ((‖1 + conj (vieta P 1)‖ : ℂ) *
          Complex.exp (arg (1 + conj (vieta P 1)) * I)) ^ 2 := by
    ring
  rw [e6, e2]
  ring

/-- The tangent vectors of the diameter are the real multiples of `i`. -/
theorem isTangentVector_diameter_iff_exists {p τ : ℂ} (hp : p ∈ {w : ℂ | w.re = 0 ∧ ‖w‖ < 1}) :
    IsTangentVector {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} p τ ↔ ∃ r : ℝ, τ = r * I := by
  have hset : {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} = {w : ℂ | w.re = 0} ∩ ball 0 1 := by
    ext w
    simp
  constructor
  · intro h
    exact (isTangentVector_vertical_iff_exists (c := 0) hp.1).1
      (isTangentVector_mono (fun w hw => hw.1) h)
  · intro h
    rw [hset]
    exact isTangentVector_inter_of_mem_nhds
      ((isTangentVector_vertical_iff_exists (c := 0) hp.1).2 h) hp.1
      (isOpen_ball.mem_nhds (by simpa using hp.2))

/-- The function `angleδ` is an angle function of the torus of the diameter and the circle. -/
theorem isTorusAngle_diameterCurves : IsTorusAngle diameterCurves angleδ := by
  intro P hP
  obtain ⟨⟨hre, h0⟩, h1, h1'⟩ := forall_mem_diameterCurves_iff.1 hP
  have hpos : 0 < ‖1 + conj (vieta P 1)‖ :=
    norm_pos_iff.2 fun h => by
      have := re_one_add_conj_pos h0 h1
      rw [h] at this
      simp at this
  refine ⟨?_, fun τ hτ => ?_, ![I, I * P 1], fun k => ?_,
    ‖1 + conj (vieta P 1)‖ ^ 2, by positivity, ?_⟩
  · unfold angleδ
    have hr : ContinuousAt outerRoot (vieta P) := by
      unfold outerRoot
      exact ContinuousAt.div (continuous_apply 0).continuousAt
        (continuousAt_const.sub
          (Complex.continuous_conj.continuousAt.comp (continuous_apply 1).continuousAt))
        (one_sub_conj_ne_zero h0 h1)
    have hc1 : ContinuousAt (fun x => arg (-I * outerRoot x)) (vieta P) := by
      refine ContinuousAt.comp (f := fun x => -I * outerRoot x) (g := arg) (continuousAt_arg ?_)
        (continuousAt_const.mul hr)
      rw [outerRoot_vieta hre h0 h1]
      exact neg_I_mul_mem_slitPlane ⟨h1, h1'⟩
    have hc2 : ContinuousAt (fun x : Fin 2 → ℂ => arg (1 + conj (x 1))) (vieta P) := by
      refine ContinuousAt.comp (f := fun x : Fin 2 → ℂ => 1 + conj (x 1)) (g := arg)
        (continuousAt_arg ?_) (continuousAt_const.add
          (Complex.continuous_conj.continuousAt.comp (continuous_apply 1).continuousAt))
      exact mem_slitPlane_iff.2 (Or.inl (re_one_add_conj_pos h0 h1))
    exact (continuousAt_const.mul (hc1.add continuousAt_const)).add (continuousAt_const.mul hc2)
  · obtain ⟨r₀, hr₀⟩ := (isTangentVector_diameter_iff_exists ⟨hre, h0⟩).1 (hτ 0)
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_puncturedCircle_iff ⟨h1, h1'⟩ _).1 (hτ 1)
    refine ⟨(r₀ * r₁) ^ 2 * ‖1 + conj (vieta P 1)‖ ^ 2, by positivity, ?_⟩
    rw [hr₀, hr₁]
    exact sq_eq_delta hP r₀ r₁
  · fin_cases k
    · exact (isTangentVector_diameter_iff_exists ⟨hre, h0⟩).2 ⟨1, by simp⟩
    · exact (isTangentVector_puncturedCircle_iff ⟨h1, h1'⟩ _).2 ⟨1, by simp⟩
  · have := sq_eq_delta hP 1 1
    simpa using this

/-! #### The two generators and their corner angles -/

/-- A pair of points on the two horizontal lines that is the unordered pair `{e, i / 2}` has
`e` on the first line and `i / 2` on the second. -/
theorem eq_of_vieta_eq_inside {e : ℂ} {p : Fin 2 → ℂ}
    (hp : ∀ k, p k ∈ nearLines k) (h : vieta p = vieta ![e, I / 2]) :
    p 0 = e ∧ p 1 = I / 2 := by
  obtain ⟨hp0, -⟩ := forall_mem_nearLines_iff.1 hp
  have h0 : p 0 + p 1 = e + I / 2 := congrFun h 0
  have h1 : p 0 * p 1 = e * (I / 2) := congrFun h 1
  have h2 : (p 0 - e) * (p 0 - I / 2) = 0 := by linear_combination p 0 * h0 - h1
  have h3 : p 0 = e := by
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact sub_eq_zero.1 h3
    · have h4 : p 0 = I / 2 := sub_eq_zero.1 h3
      rw [h4] at hp0
      norm_num at hp0
  exact ⟨h3, by rw [h3] at h0; exact add_left_cancel h0⟩

/-- The points `±1` are away from the diameter. -/
theorem notMem_closure_diameter {e : ℂ} (he : e = 1 ∨ e = -1) :
    e ∉ closure {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} := by
  have hc : IsClosed {w : ℂ | w.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  intro h
  have h1 : e ∈ {w : ℂ | w.re = 0} := closure_minimal (fun w hw => hw.1) hc h
  rcases he with rfl | rfl <;> norm_num at h1

/-- The point `i / 2` lies on the diameter. -/
theorem I_div_two_mem_diameter : (I / 2 : ℂ) ∈ {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} := by
  refine ⟨by simp, ?_⟩
  have h : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  change ‖(I / 2 : ℂ)‖ < 1
  rw [h]
  norm_num

/-- The point `i / 2` is away from the unit circle. -/
theorem I_div_two_notMem_closure_puncturedCircle :
    (I / 2 : ℂ) ∉ closure {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
  have hc : IsClosed {w : ℂ | ‖w‖ = 1} := isClosed_eq continuous_norm continuous_const
  intro h
  have h1 : (I / 2 : ℂ) ∈ {w : ℂ | ‖w‖ = 1} := closure_minimal (fun w hw => hw.1) hc h
  have h2 : ‖(I / 2 : ℂ)‖ = 1 / 2 := by simp
  have h3 : ‖(I / 2 : ℂ)‖ = 1 := h1
  rw [h3] at h2
  norm_num at h2

/-- At each of the two generators `{±1, i / 2}` the corner angle is `π`: two right angles. -/
theorem isCornerAngle_inside_iff {e : ℂ} (he : e = 1 ∨ e = -1) {Θ : ℝ} :
    IsCornerAngle vieta nearLines diameterCurves (vieta ![e, I / 2]) Θ ↔ Θ = π := by
  have hem : e ∈ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} := by
    rcases he with rfl | rfl
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
    · exact ⟨by simp, fun h => by simpa using congrArg Complex.re h⟩
  have hcm := I_div_two_mem_diameter
  have hsub0 : (⋃ j, diameterCurves j) ⊆
      {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} ∪ {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} :=
    Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_right
      · exact Set.subset_union_left
  have hsub1 : (⋃ j, diameterCurves j) ⊆
      {w : ℂ | w.re = 0 ∧ ‖w‖ < 1} ∪ {w : ℂ | ‖w‖ = 1 ∧ w ≠ -I} :=
    Set.iUnion_subset fun j => by
      fin_cases j
      · exact Set.subset_union_left
      · exact Set.subset_union_right
  have hre : (I * e / 1).im ≠ 0 := by
    rcases he with rfl | rfl <;> simp
  have him : (I / 2 : ℂ).im = 1 / 2 := by simp
  constructor
  · rintro ⟨p, ta, tb, hq, hk, rfl⟩
    obtain ⟨hp0, hp1⟩ := eq_of_vieta_eq_inside (fun k => (hk k).1) hq
    obtain ⟨-, hta0, hta0', htb0, htb0'⟩ := hk 0
    obtain ⟨-, hta1, hta1', htb1, htb1'⟩ := hk 1
    rw [hp0] at hta0 htb0
    rw [hp1] at hta1 htb1
    obtain ⟨r₀, hr₀⟩ := (isTangentVector_horizontal_iff_exists (c := 0)
      (by rcases he with rfl | rfl <;> simp)).1 hta0
    obtain ⟨r₁, hr₁⟩ := (isTangentVector_horizontal_iff_exists (c := 1 / 2) him).1 hta1
    obtain ⟨s₀, hs₀⟩ := (isTangentVector_puncturedCircle_iff hem _).1
      (isTangentVector_of_union (isTangentVector_mono hsub0 htb0) hem
        (notMem_closure_diameter he))
    obtain ⟨s₁, hs₁⟩ := (isTangentVector_diameter_iff_exists hcm).1
      (isTangentVector_of_union (isTangentVector_mono hsub1 htb1) hcm
        I_div_two_notMem_closure_puncturedCircle)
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
    rw [Fin.sum_univ_two, hr₀, hr₁, hs₀, hs₁, lineAngle_real_mul hre hr₀' hs₀',
      lineAngle_real_mul (by simp) hr₁' hs₁', lineAngle_one_I_mul he, lineAngle_one_I]
    ring
  · rintro rfl
    refine ⟨![e, I / 2], ![1, 1], ![I * e, I], rfl, ?_, ?_⟩
    · intro k
      fin_cases k
      · refine ⟨by rcases he with rfl | rfl <;> simp, ?_, one_ne_zero, ?_, ?_⟩
        · exact (isTangentVector_horizontal_iff_exists (c := 0)
            (by rcases he with rfl | rfl <;> simp)).2 ⟨1, by simp⟩
        · exact isTangentVector_mono (Set.subset_iUnion diameterCurves 1)
            ((isTangentVector_puncturedCircle_iff hem _).2 ⟨1, by simp⟩)
        · rcases he with rfl | rfl <;> simp
      · refine ⟨him, ?_, one_ne_zero, ?_, I_ne_zero⟩
        · exact (isTangentVector_horizontal_iff_exists (c := 1 / 2) him).2 ⟨1, by simp⟩
        · exact isTangentVector_mono (Set.subset_iUnion diameterCurves 0)
            ((isTangentVector_diameter_iff_exists hcm).2 ⟨1, by simp⟩)
    · rw [Fin.sum_univ_two]
      change π = lineAngle 1 (I * e) + lineAngle 1 I
      rw [lineAngle_one_I_mul he, lineAngle_one_I]
      ring

/-- The argument of `1 - i / 2` is minus the argument of `1 + i / 2`. -/
theorem arg_one_sub_I_div_two : arg (1 - I / 2) = -arg (1 + I / 2) := by
  have h : (1 - I / 2 : ℂ) = conj (1 + I / 2) := by
    rw [map_add, map_one, map_div₀, conj_I, map_ofNat]
    ring
  have hne : arg (1 + I / 2) ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.1 h).1
    simp at this
    linarith
  rw [h, Complex.arg_conj, if_neg hne]

/-- The value of the first angle function at the generator `{e, i / 2}`. -/
theorem angleα_inside {e : ℂ} (he : e = 1 ∨ e = -1) :
    angleα (vieta ![e, I / 2]) = π + e.re * (π - 2 * arg (1 + I / 2)) := by
  have hdisc : disc (vieta ![e, I / 2]) = (e - I / 2) ^ 2 := disc_vieta _
  rw [angleα, hdisc]
  rcases he with rfl | rfl
  · have him : ((1 - I / 2 : ℂ) ^ 2).im < 0 := by
      norm_num [sq]
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg him, arg_sq_of_re_pos (by simp),
      arg_one_sub_I_div_two, one_re]
    ring
  · have h : (-1 - I / 2 : ℂ) ^ 2 = (1 + I / 2) ^ 2 := by ring
    have him : 0 < ((1 + I / 2 : ℂ) ^ 2).im := by
      norm_num [sq]
    rw [h, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him, arg_sq_of_re_pos (by simp), neg_re,
      one_re]
    ring

/-- The value of the second angle function at the generator `{e, i / 2}`. -/
theorem angleδ_inside {e : ℂ} (he : e = 1 ∨ e = -1) :
    angleδ (vieta ![e, I / 2]) = 2 * π - 2 * π * e.re - 2 * e.re * arg (1 + I / 2) := by
  have hnorm : ‖e‖ = 1 := by
    rcases he with rfl | rfl <;> simp
  have hroot : outerRoot (vieta ![e, I / 2]) = e := by
    rw [vieta_swap]
    exact outerRoot_vieta (P := ![I / 2, e]) I_div_two_mem_diameter.1 I_div_two_mem_diameter.2
      hnorm
  rw [angleδ, hroot, vieta_one]
  rcases he with rfl | rfl
  · have h : (1 + conj ((![1, I / 2] : Fin 2 → ℂ) 0 * (![1, I / 2] : Fin 2 → ℂ) 1) : ℂ) =
        1 - I / 2 := by
      rw [show (![1, I / 2] : Fin 2 → ℂ) 0 = 1 from rfl,
        show (![1, I / 2] : Fin 2 → ℂ) 1 = I / 2 from rfl, one_mul, map_div₀, conj_I, map_ofNat]
      ring
    rw [h, arg_one_sub_I_div_two, mul_one, Complex.arg_neg_I, one_re]
    ring
  · have h : (1 + conj ((![-1, I / 2] : Fin 2 → ℂ) 0 * (![-1, I / 2] : Fin 2 → ℂ) 1) : ℂ) =
        1 + I / 2 := by
      rw [show (![-1, I / 2] : Fin 2 → ℂ) 0 = -1 from rfl,
        show (![-1, I / 2] : Fin 2 → ℂ) 1 = I / 2 from rfl, map_mul, map_neg, map_one,
        map_div₀, conj_I, map_ofNat]
      ring
    rw [h, show -I * -1 = I by ring, Complex.arg_I, neg_re, one_re]
    ring

/-- Along the boundary of a Whitney disk between the two tori, from the generator `{ex, i / 2}`
to the generator `{ey, i / 2}`, the disk has Maslov index `μ` exactly when `2 μ = 3 (ey - ex)`,
whatever the trivialisation. -/
theorem hasMaslovIndex_inside_iff_of_isWhitneyDisk {ex ey : ℂ} (hex : ex = 1 ∨ ex = -1)
    (hey : ey = 1 ∨ ey = -1) {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta nearLines) (torus.model vieta diameterCurves)
      (vieta ![ex, I / 2]) (vieta ![ey, I / 2]) U) {μ : ℤ} :
    HasMaslovIndex vieta nearLines diameterCurves (vieta ![ex, I / 2]) (vieta ![ey, I / 2]) U μ ↔
      2 * (μ : ℝ) = 3 * (ey.re - ex.re) := by
  rw [hasMaslovIndex_iff_of_isTorusAngle isTorusAngle_nearLines isTorusAngle_diameterCurves
    (fun Θ => isCornerAngle_inside_iff hex) (fun Θ => isCornerAngle_inside_iff hey) hU,
    angleα_inside hex, angleα_inside hey, angleδ_inside hex, angleδ_inside hey]
  have hpi := Real.pi_pos
  constructor
  · intro h
    have h2 : π * (2 * (μ : ℝ)) = π * (3 * (ey.re - ex.re)) := by linear_combination h
    exact mul_left_cancel₀ hpi.ne' h2
  · intro h
    linear_combination π * h

/-- Every Whitney disk from `{-1, i / 2}` to `{1, i / 2}` has Maslov index three, and no other
Maslov index. -/
theorem hasMaslovIndex_inside_iff_three_of_isWhitneyDisk
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta nearLines) (torus.model vieta diameterCurves)
      (vieta ![-1, I / 2]) (vieta ![1, I / 2]) U) {μ : ℤ} :
    HasMaslovIndex vieta nearLines diameterCurves (vieta ![-1, I / 2]) (vieta ![1, I / 2]) U μ ↔
      μ = 3 := by
  have hre : (1 : ℂ).re - (-1 : ℂ).re = 2 := by
    rw [neg_re, one_re]
    norm_num
  rw [hasMaslovIndex_inside_iff_of_isWhitneyDisk (Or.inr rfl) (Or.inl rfl) hU, hre]
  constructor
  · intro h
    have h2 : (μ : ℝ) = 3 := by linarith
    exact_mod_cast h2
  · rintro rfl
    norm_num

/-- Every Whitney disk from `{1, i / 2}` to `{-1, i / 2}` has Maslov index minus three, and no
other Maslov index. -/
theorem hasMaslovIndex_inside_iff_neg_three_of_isWhitneyDisk
    {U : C(closedBall (0 : ℂ) 1, Fin 2 → ℂ)}
    (hU : IsWhitneyDisk (torus.model vieta nearLines) (torus.model vieta diameterCurves)
      (vieta ![1, I / 2]) (vieta ![-1, I / 2]) U) {μ : ℤ} :
    HasMaslovIndex vieta nearLines diameterCurves (vieta ![1, I / 2]) (vieta ![-1, I / 2]) U μ ↔
      μ = -3 := by
  have hre : (-1 : ℂ).re - (1 : ℂ).re = -2 := by
    rw [neg_re, one_re]
    norm_num
  rw [hasMaslovIndex_inside_iff_of_isWhitneyDisk (Or.inl rfl) (Or.inr rfl) hU, hre]
  constructor
  · intro h
    have h2 : (μ : ℝ) = -3 := by linarith
    exact_mod_cast h2
  · rintro rfl
    norm_num

/-! #### The holomorphic disk through the diagonal -/

/-- The conformal map of the disk onto the upper half disk takes the value `i / 2` at the point
`-1 / 7`. -/
theorem bigonMap_neg_one_div_seven : bigonMap (-(1 / 7)) = I / 2 := by
  set w : ℂ := 1 + I * (-(1 / 7)) with hw
  set b : ℂ := w ^ (2⁻¹ : ℂ) with hb
  have hb2 : b ^ 2 = w := Complex.cpow_ofNat_inv_pow w 2
  have hwre : w.re = 1 := by simp [hw]
  have hwim : w.im = -(1 / 7) := by simp [hw]
  have hbre : 0 < b.re := by
    rw [hb, Complex.cpow_inv_two_re, hwre]
    exact Real.sqrt_pos.2 (by positivity)
  have hbim : b.im < 0 := by
    have h1 : (b ^ 2).im = -(1 / 7) := by rw [hb2, hwim]
    rw [sq, mul_im] at h1
    rcases lt_or_ge b.im 0 with h | h
    · exact h
    · exfalso
      nlinarith
  have hre : 0 < ((3 + 4 * I) / 5 * b).re := by
    have h1 : ((3 + 4 * I) / 5 * b).re = (3 * b.re - 4 * b.im) / 5 := by
      simp
      ring
    rw [h1]
    linarith
  have hsq : ((3 + 4 * I) / 5 * b) ^ 2 = -(1 / 7) + I := by
    rw [mul_pow, hb2, hw]
    linear_combination ((88 / 175 : ℂ) - 16 / 175 * I) * I_sq
  have ha : (-(1 / 7) + I : ℂ) ^ (2⁻¹ : ℂ) = (3 + 4 * I) / 5 * b := by
    rw [← hsq]
    exact Complex.sq_cpow_two_inv hre
  have hb0 : b ≠ 0 := fun h => by simp [h] at hbre
  have h2 : (8 + 4 * I : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
  rw [bigonMap, ha, ← hb]
  rw [div_eq_div_iff (by
    intro h
    have h3 : ((8 + 4 * I) / 5 : ℂ) * b = 0 := by linear_combination h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact h2 (by linear_combination 5 * h4)
    · exact hb0 h4) two_ne_zero]
  linear_combination (-(4 / 5 : ℂ) * b) * I_sq

/-- The conformal map of the disk onto the upper half disk and the point `i / 2`, which lies
inside the half disk, make a Whitney disk of the symmetric square from `{-1, i / 2}` to
`{1, i / 2}`. -/
theorem isWhitneyDisk_pairDisk_bigonDisk_inside :
    IsWhitneyDisk (torus.model vieta nearLines) (torus.model vieta diameterCurves) (vieta ![-1, I / 2])
      (vieta ![1, I / 2]) (pairDisk bigonDisk (I / 2)) :=
  isWhitneyDisk_pairDisk isWhitneyDisk_bigonDisk_punctured (A' := {w : ℂ | w.im = 1 / 2})
    (B' := {w : ℂ | w.re = 0 ∧ ‖w‖ < 1}) (by simp) I_div_two_mem_diameter

/-- It is holomorphic for the standard complex structure of `ℂ²`. -/
theorem isHolomorphicDisk_pairDisk_bigonDisk_inside :
    IsHolomorphicDisk 𝓘(ℝ, Fin 2 → ℂ)
      (fun _ _ => ((I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ :
        (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ))) (pairDisk bigonDisk (I / 2)) :=
  isHolomorphicDisk_pairDisk _ differentiableOn_diskExtension_bigonDisk

/-- At the point `-1 / 7` it passes through the diagonal: its value is the pair
`{i / 2, i / 2}`. -/
theorem pairDisk_bigonDisk_inside_apply {z : closedBall (0 : ℂ) 1} (hz : (z : ℂ) = -(1 / 7)) :
    pairDisk bigonDisk (I / 2) z = vieta ![I / 2, I / 2] := by
  rw [pairDisk_apply, bigonDisk_apply, hz, bigonMap_neg_one_div_seven]

end VietaModel

end HeegaardFloer

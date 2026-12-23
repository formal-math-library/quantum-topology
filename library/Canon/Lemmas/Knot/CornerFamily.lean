/-
The isotopy that rounds one corner of a polygon.
-/
import Canon.Lemmas.Analysis.Kink
import Canon.Lemmas.Topology.ShearHomeomorph
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.UnitInterval

/-!
# Rounding a corner by an isotopy with compact support

A corner at the point `v` is the curve `x ↦ v + x • A + |x| • B`, with `A` and `B` orthogonal,
`A ≠ 0`: two half lines that leave `v` with the same speed `c`, where `c² = ‖A‖² + ‖B‖²`.  For
every `r > 0` a continuous family of homeomorphisms of the space, starting at the identity and
moving no point at distance at least `4 c r` from `v`, ends at a homeomorphism that maps the
corner onto the smooth curve `x ↦ v + x • A + (|x| - κ x) • B`, which is the corner itself for
`|x| ≥ r`.

* `Knot.exists_corner_family`: the family.
-/

open scoped ContDiff

namespace Knot

/-- The cut-off function `u ↦ max 0 (min 1 (2 - u))` of the line does not increase distances. -/
theorem abs_max_min_sub_le (u u' : ℝ) :
    |max 0 (min 1 (2 - u)) - max 0 (min 1 (2 - u'))| ≤ |u - u'| := by
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), sub_sub_sub_cancel_left, abs_sub_comm]

/-- Let `A`, `B` be orthogonal vectors of a finite dimensional inner product space with `A ≠ 0`
and `‖A‖² + ‖B‖² = c²`, `c > 0`, let `v` be a point and `r > 0`.  Then there are a function `κ`
on the line, vanishing for `|x| ≥ r`, with `x ↦ |x| - κ x` smooth, and a jointly continuous
family `Φ t`, `0 ≤ t ≤ 1`, of homeomorphisms of the space with `Φ 0` the identity, such that no
`Φ t` moves a point at distance at least `4 c r` from `v`, every `Φ t` moves every point by at
most `c r`, and `Φ 1` maps the point `v + x • A + |x| • B` of the corner to
`v + x • A + (|x| - κ x) • B`, for every real `x`. -/
theorem exists_corner_family {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (v A B : E) (hAB : inner ℝ A B = 0) (hA : A ≠ 0) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hnorm : ‖A‖ ^ 2 + ‖B‖ ^ 2 = c ^ 2) :
    ∃ (κ : ℝ → ℝ) (Φ : unitInterval → E ≃ₜ E),
      ContDiff ℝ ∞ (fun x => |x| - κ x) ∧ (∀ x, r ≤ |x| → κ x = 0) ∧
      Continuous (fun q : unitInterval × E => Φ q.1 q.2) ∧ Φ 0 = Homeomorph.refl E ∧
      (∀ t p, 4 * c * r ≤ ‖p - v‖ → Φ t p = p) ∧ (∀ t p, ‖Φ t p - p‖ ≤ c * r) ∧
      ∀ x : ℝ, Φ 1 (v + x • A + |x| • B) = v + x • A + (|x| - κ x) • B := by
  obtain ⟨κ, hκc, hκ0, hκr, hκv, hκs⟩ := Real.exists_kink hr
  have hA2 : 0 < ‖A‖ ^ 2 := pow_pos (norm_pos_iff.2 hA) 2
  have hBA : inner ℝ B A = 0 := (real_inner_comm A B).trans hAB
  have hBc : ‖B‖ ≤ c := by
    by_contra h
    have h1 := not_le.1 h
    nlinarith [norm_nonneg B, sq_nonneg ‖A‖]
  have hcr : 0 < 2 * c * r := by positivity
  -- the coordinate along `A`, the cut-off and the size of the push along `B`
  set ξ : E → ℝ := fun p => inner ℝ (p - v) A / ‖A‖ ^ 2 with hξ
  set cut : ℝ → ℝ := fun u => max 0 (min 1 (2 - u)) with hcut
  set a : E → ℝ := fun p => κ (ξ p) * cut (‖p - v‖ / (2 * c * r)) with ha
  have hξc : Continuous ξ := by
    rw [hξ]
    fun_prop
  have hcutc : Continuous cut := by
    rw [hcut]
    fun_prop
  have hac : Continuous a := by
    rw [ha]
    fun_prop
  have hcut0 : ∀ u, 0 ≤ cut u := fun u => le_max_left _ _
  have hcut1 : ∀ u, cut u ≤ 1 := fun u => max_le zero_le_one (min_le_left _ _)
  have hcut_le : ∀ u, u ≤ 1 → cut u = 1 := fun u hu => by
    rw [hcut]
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hcut_ge : ∀ u, 2 ≤ u → cut u = 0 := fun u hu => by
    rw [hcut]
    simp only
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  have ha0 : ∀ p, 0 ≤ a p := fun p => mul_nonneg (hκ0 _) (hcut0 _)
  have har : ∀ p, a p ≤ r := fun p =>
    (mul_le_mul (hκr _) (hcut1 _) (hcut0 _) hr.le).trans (mul_one r).le
  have hasupp : ∀ p, 4 * c * r ≤ ‖p - v‖ → a p = 0 := fun p hp => by
    have h1 : 2 ≤ ‖p - v‖ / (2 * c * r) := by
      rw [le_div_iff₀ hcr]
      linarith
    rw [ha]
    simp only
    rw [hcut_ge _ h1, mul_zero]
  have hξB : ∀ (p : E) (τ : ℝ), ξ (p + τ • B) = ξ p := fun p τ => by
    have h1 : p + τ • B - v = p - v + τ • B := by abel
    rw [hξ]
    simp only
    rw [h1, inner_add_left, real_inner_smul_left, hBA, mul_zero, add_zero]
  have halip : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ (p : E) (τ : ℝ),
      |s * a (p + τ • B) - s * a p| ≤ |τ| / 2 := by
    intro s hs0 hs1 p τ
    have e1 : s * a (p + τ • B) - s * a p = s * (κ (ξ p) *
        (cut (‖p + τ • B - v‖ / (2 * c * r)) - cut (‖p - v‖ / (2 * c * r)))) := by
      rw [ha]
      simp only
      rw [hξB]
      ring
    have h2 : |cut (‖p + τ • B - v‖ / (2 * c * r)) - cut (‖p - v‖ / (2 * c * r))| ≤
        |τ| * ‖B‖ / (2 * c * r) := by
      refine (abs_max_min_sub_le _ _).trans ?_
      rw [← sub_div, abs_div, abs_of_pos hcr]
      refine div_le_div_of_nonneg_right ?_ hcr.le
      have h3 := abs_norm_sub_norm_le (p + τ • B - v) (p - v)
      have h4 : p + τ • B - v - (p - v) = τ • B := by abel
      rwa [h4, norm_smul, Real.norm_eq_abs] at h3
    have h5 : r * (|τ| * ‖B‖ / (2 * c * r)) ≤ |τ| / 2 := by
      have h6 : r * (|τ| * ‖B‖ / (2 * c * r)) = |τ| * ‖B‖ / (2 * c) := by
        field_simp
      rw [h6, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg τ, mul_le_mul_of_nonneg_left hBc (abs_nonneg τ)]
    rw [e1, abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg (hκ0 _)]
    have h7 : κ (ξ p) * |cut (‖p + τ • B - v‖ / (2 * c * r)) - cut (‖p - v‖ / (2 * c * r))| ≤
        r * (|τ| * ‖B‖ / (2 * c * r)) :=
      mul_le_mul (hκr _) h2 (abs_nonneg _) hr.le
    have h8 : 0 ≤ κ (ξ p) *
        |cut (‖p + τ • B - v‖ / (2 * c * r)) - cut (‖p - v‖ / (2 * c * r))| :=
      mul_nonneg (hκ0 _) (abs_nonneg _)
    nlinarith
  -- the homeomorphisms
  have hex : ∀ t : unitInterval, ∃ Φ : E ≃ₜ E, ∀ p, Φ p = p - ((t : ℝ) * a p) • B := fun t =>
    Homeomorph.exists_sub_smul (a := fun p => (t : ℝ) * a p) B (continuous_const.mul hac) v
      (4 * c * r) (fun p hp => by rw [hasupp p hp, mul_zero]) (halip t t.2.1 t.2.2)
  choose Φ hΦ using hex
  refine ⟨κ, Φ, hκs, hκv, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (fun q : unitInterval × E => Φ q.1 q.2) =
        fun q => q.2 - ((q.1 : ℝ) * a q.2) • B := funext fun q => hΦ q.1 q.2
    rw [h1]
    fun_prop
  · ext p
    rw [hΦ]
    simp
  · intro t p hp
    rw [hΦ, hasupp p hp]
    simp
  · intro t p
    have h1 : p - ((t : ℝ) * a p) • B - p = -(((t : ℝ) * a p) • B) := by abel
    rw [hΦ, h1, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg t.2.1 (ha0 p))]
    have h2 : (t : ℝ) * a p ≤ r :=
      (mul_le_mul t.2.2 (har p) (ha0 p) zero_le_one).trans (one_mul r).le
    calc (t : ℝ) * a p * ‖B‖ ≤ r * c :=
          mul_le_mul h2 hBc (norm_nonneg B) hr.le
      _ = c * r := mul_comm r c
  · intro x
    have h0 : v + x • A + |x| • B - v = x • A + |x| • B := by abel
    have hξx : ξ (v + x • A + |x| • B) = x := by
      rw [hξ]
      simp only
      rw [h0, inner_add_left, real_inner_smul_left, real_inner_smul_left, hBA, mul_zero,
        add_zero, real_inner_self_eq_norm_sq, mul_div_assoc, div_self hA2.ne', mul_one]
    have hnx : ‖v + x • A + |x| • B - v‖ = c * |x| := by
      have h1 : ‖x • A + |x| • B‖ ^ 2 = (c * |x|) ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
          real_inner_smul_right, hAB, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        have h2 : |x| ^ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) = |x| ^ 2 * c ^ 2 := by rw [hnorm]
        linear_combination h2
      rw [h0]
      exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hc.le (abs_nonneg x))).1 h1
    have hax : a (v + x • A + |x| • B) = κ x := by
      rw [ha]
      simp only
      rw [hξx, hnx]
      rcases le_total |x| r with h | h
      · have h1 : c * |x| / (2 * c * r) ≤ 1 := by
          rw [div_le_one hcr]
          nlinarith [abs_nonneg x]
        rw [hcut_le _ h1, mul_one]
      · rw [hκv x h, zero_mul]
    rw [hΦ, hax, Set.Icc.coe_one, one_mul, sub_smul]
    abel

end Knot

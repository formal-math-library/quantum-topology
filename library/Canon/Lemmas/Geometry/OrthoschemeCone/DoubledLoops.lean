/-
Short loops against a family of doubled intervals.
-/
import Canon.Lemmas.Geometry.OrthoschemeCone.LoopHeight
import Canon.Lemmas.Geometry.OrthoschemeCone.SublatticeProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Short loops against doubled intervals

A short loop inside one doubled interval with CAT(0) base gives two local geodesics with the same
ends, so there is none. Let a family of heights at most the rank, each concave along local
geodesics, reach the rank only on such intervals. Then two points of a short loop half a period
apart reach the rank in no common member.

## Main results

* `Geometry.OrthoschemeCone.not_forall_eq_rank_and_add`: half a period apart in no common member.
-/

open Set Function Real Filter Topology

namespace Geometry.OrthoschemeCone

variable {P : Type*} [PartialOrder P] [Fintype P] {N : ℕ} {r : P → ℕ} {a b : P}

/-- A short loop does not lie in a doubled interval with CAT(0) base. -/
theorem false_of_forall_mem {hr : StrictMono r} {hN : ∀ z, r z ≤ N} {θ : ℝ}
    {ζ : ℝ → Slice N r a b} (hζ : (sliceRadial hr hN).IsShortLoop θ ζ)
    (hG : Metric.HasGeodesics (Slice N r a b)) {w : P} {j : P → P}
    (hj : IsDoubling r a w b j) (hQ : Metric.HasGeodesics (OrthoschemeCone N r a w))
    (hQ' : Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a w)))
    (h : ∀ t z, (ζ t).1.weight z ≠ 0 → z ∈ Icc a w ∪ j '' Icc a w) : False := by
  set R := sliceRadial (a := a) (b := b) hr hN
  have hpos := hζ.pos
  have hθ : θ / 2 < π / 2 := by linarith [hζ.lt_pi]
  set T := tan (θ / 2) with hT
  have hT0 : 0 < T := tan_pos_of_pos_of_lt_pi_div_two (by linarith) hθ
  have harc : arctan T = θ / 2 := arctan_tan (by linarith) hθ
  set line : ℝ → ℝ → ℝ → ℝ → OrthoschemeCone N r a b :=
    fun t c d s => (R.scale √(1 + (c + d * s) ^ 2) (ζ (t + arctan (c + d * s)))).1
  have hS : ∀ t c d, ∀ s ∈ Icc (0 : ℝ) 1, support (line t c d s).weight ⊆
      Icc a w ∪ j '' Icc a w := fun t c d s _ z hz =>
    h (t + arctan (c + d * s)) z fun hzero => hz (by
      simp [line, R, sliceRadial, scaleWeight, hzero])
  have hper : ζ (3 * θ / 2 + θ / 2) = ζ 0 := by
    rw [show 3 * θ / 2 + θ / 2 = 0 + 2 * θ by ring, hζ.periodic]
  have heq := hj.eq_of_isLocalGeodesicOn hr hN
    hQ hQ' (γ := line (θ / 2) (-T) (2 * T)) (γ' := line (3 * θ / 2) T (-(2 * T)))
    (hζ.isLocalGeodesicOn_line hG _ _ _ _) (hζ.isLocalGeodesicOn_line hG _ _ _ _)
    (hS _ _ _) (hS _ _ _)
    (by simp [line, arctan_neg, harc, hper])
    (by
      simp only [line, mul_one, show -T + 2 * T = T by ring, show T + -(2 * T) = -T by ring,
        neg_sq, arctan_neg, harc]
      ring_nf)
  obtain ⟨δ, hδ, hd⟩ := hζ.dist_eq 0
  set e := min δ θ / 2 with he
  have he0 : 0 < e := half_pos (lt_min hδ hpos)
  have heδ : e < δ := by rw [he]; linarith [min_le_left δ θ]
  have heθ : e < θ := by rw [he]; linarith [min_le_right δ θ]
  set y := tan (e - θ / 2)
  have hy : y ∈ Icc (-T) T := by
    rw [hT, ← tan_neg]
    exact ⟨(tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)).le,
      (tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)).le⟩
  have hy' : arctan y = e - θ / 2 := arctan_tan (by linarith) (by linarith)
  set s := (y + T) / (2 * T)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hy.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hy.2])⟩
  have h₁ : -T + 2 * T * s = y := by simp only [s]; field_simp; ring
  have h₂ : T + -(2 * T) * s = -y := by linear_combination -h₁
  have hz := heq s hs
  simp only [line, h₁, h₂, arctan_neg, hy', neg_sq] at hz
  rw [show θ / 2 + (e - θ / 2) = e by ring,
    show 3 * θ / 2 + -(e - θ / 2) = -e + 2 * θ by ring, hζ.periodic] at hz
  have h0 : dist (ζ e) (ζ (-e)) = 0 := by
    have e' := R.dist_scale (sqrt_nonneg (1 + y ^ 2)) (ζ e) (ζ (-e))
    rw [Subtype.ext hz, dist_self] at e'
    exact (mul_eq_zero.1 e'.symm).resolve_left (by positivity)
  have hcos := hd e (by simpa [Real.dist_eq, abs_of_pos he0] using heδ) (-e)
    (by simpa [Real.dist_eq, abs_of_pos he0] using heδ)
  rw [h0] at hcos
  have := (cos_eq_one_iff_of_lt_of_lt (x := e - -e) (by linarith [pi_pos])
    (by linarith [hζ.lt_pi])).1 (by linarith)
  linarith

/-- Two points half a period apart do not both reach the rank of a height of a doubled interval. -/
theorem not_forall_eq_rank_and_add {hr : StrictMono r} {hN : ∀ z, r z ≤ N} (hra : r a = 0) {θ : ℝ}
    {ζ : ℝ → Slice N r a b} (hζ : (sliceRadial hr hN).IsShortLoop θ ζ)
    (hG : Metric.HasGeodesics (Slice N r a b)) {w : P} {j : P → P} (hj : IsDoubling r a w b j)
    (hQ : Metric.HasGeodesics (OrthoschemeCone N r a w))
    (hQ' : Metric.IsCATZeroSet (univ : Set (OrthoschemeCone N r a w)))
    {c : P → ℝ} (hle : ∀ z, a < z → z < b → c z ≤ r z) (hb : c b = r b)
    (hmem : ∀ z, c z = r z → z ∈ Icc a w ∪ j '' Icc a w)
    (hconc : ∀ (γ : ℝ → OrthoschemeCone N r a b) (v : ℝ),
      Metric.IsLocalGeodesicOn γ v univ → ConcaveOn ℝ univ fun s => height c (γ s)) (t : ℝ) :
    ¬ ((∀ z ∈ support (ζ t).1.weight, c z = r z) ∧
      ∀ z ∈ support (ζ (t + θ)).1.weight, c z = r z) := by
  rintro ⟨hu, hu'⟩
  have hzero := fun t => eq_rank_of_height_eq hN hra hle hb (ζ t)
  exact false_of_forall_mem hζ hG hj hQ hQ' fun x z hz => hmem z
    ((hzero x).1 (forall_height_eq_zero hN hra hle hb hζ hG hconc
      ((hzero t).2 hu) ((hzero _).2 hu') x) z hz)

end Geometry.OrthoschemeCone

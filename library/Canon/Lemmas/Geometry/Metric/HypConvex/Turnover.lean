/-
Two nearly fixed points whose product of displacements nearly fixes a third.
-/
import Canon.Lemmas.Geometry.Metric.HypConvex.Displacement

/-!
# Turnovers in spaces of curvature at most `-1`

If isometries `m` and `n` move `u` and `v` little and `m ∘ n` moves some point little, then on
the segment from `u` to `v` the displacement of `m` stays bounded up to some point, and that of
`n` from there on.

## Main results

* `HypConvex.dist_map_le_of_le_product`: the part of a side up to a Gromov product.
* `HypConvex.exists_dist_map_le_turnover`: the two parts of the segment between the axes.
-/

open Real Set Metric

namespace HypConvex

variable {X : Type*} [MetricSpace X]

variable (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {c : ℝ → X} {u v : X} {ε : ℝ}
include hX

/-- An isometry nearly fixing `u` and nearly carrying `z'` to `z` moves the segment from `u` to
`v` boundedly up to the smaller Gromov product with `z` and `z'`. -/
theorem dist_map_le_of_le_product (m : X ≃ᵢ X) (hc : IsSegment c u v) {z z' : X}
    (hu : dist u (m u) ≤ ε) (hz : dist z (m z') ≤ ε) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : t * dist u v ≤ (dist u v + dist u z - dist v z) / 2)
    (h' : t * dist u v ≤ (dist u v + dist u z' - dist v z') / 2) :
    dist (c t) (m (c t)) ≤ 2 + 3 * ε := by
  have hε : 0 ≤ ε := dist_nonneg.trans hu
  rcases (mul_nonneg ht.1 (dist_nonneg (x := u) (y := v))).eq_or_lt with hs | hs
  · have hcu : c t = u := (dist_eq_zero.1 (by rw [hc.dist_left ht, ← hs])).symm
    rw [hcu]; linarith
  set s := t * dist u v with hsdef
  have hD : 0 < dist u v := pos_of_mul_pos_right hs ht.1
  have hta : s ≤ dist u z := by linarith [dist_triangle u z v, dist_comm z v]
  have htb : s ≤ dist u z' := by linarith [dist_triangle u z' v, dist_comm z' v]
  have ha : 0 < dist u z := hs.trans_le hta
  have hb : 0 < dist u z' := hs.trans_le htb
  obtain ⟨g, hg⟩ := exists_segment_of_forall hX u z
  obtain ⟨g', hg'⟩ := exists_segment_of_forall hX u z'
  have hts : s / dist u v = t := by rw [hsdef, mul_div_assoc, div_self hD.ne', mul_one]
  have h1 := dist_le_one_of_le_product hX hc hg hs.le h
  have h2 := dist_le_one_of_le_product hX hc hg' hs.le h'
  rw [hts] at h1 h2
  have hτ : s / dist u z ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one ha).2 hta⟩
  have hτ' : s / dist u z' ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hb).2 htb⟩
  have hab : |dist u z' - dist u z| ≤ 2 * ε := by
    rw [← m.dist_eq u z']
    have := dist_triangle4 (m u) u z (m z')
    have := dist_triangle4 u (m u) (m z') z
    rw [abs_le]
    constructor <;> linarith [dist_comm u (m u), dist_comm z (m z')]
  have h3 : dist (g (s / dist u z)) (m (g' (s / dist u z))) ≤ ε := by
    refine (dist_le_interp_of_forall hX hg (hg'.map m) hτ).trans ?_
    linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.2 hτ.2),
      mul_le_mul_of_nonneg_left hz hτ.1]
  have h4 : dist (g' (s / dist u z)) (g' (s / dist u z')) ≤ 2 * ε := by
    rw [hg'.dist_eq _ hτ _ hτ']
    have e : (s / dist u z - s / dist u z') * dist u z' =
        s / dist u z * (dist u z' - dist u z) := by field_simp
    rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, e, abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans hab
  have h5 := dist_triangle4 (c t) (g (s / dist u z)) (m (g' (s / dist u z))) (m (g' (s / dist u z')))
  have h6 := dist_triangle (c t) (m (g' (s / dist u z'))) (m (c t))
  rw [m.dist_eq] at h5 h6
  linarith [dist_comm (c t) (g' (s / dist u z'))]

/-- **Turnover**: if `m`, `n` move `u`, `v` little and `m ∘ n` moves `z` little, then some point
splits the segment from `u` to `v` into a part moved boundedly by `m` and one by `n`. -/
theorem exists_dist_map_le_turnover (m n : X ≃ᵢ X) (hc : IsSegment c u v) (hε : ε ≤ 1 / 7)
    {z : X} (hu : dist u (m u) ≤ ε) (hv : dist v (n v) ≤ ε) (hz : dist z (m (n z)) ≤ ε) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, (∀ t ∈ Icc 0 t₀, dist (c t) (m (c t)) ≤ 3) ∧
      ∀ t ∈ Icc t₀ 1, dist (c t) (n (c t)) ≤ 3 := by
  have hε0 : 0 ≤ ε := dist_nonneg.trans hu
  rcases eq_or_ne u v with rfl | hne
  · have hcu : ∀ t ∈ Icc (0 : ℝ) 1, c t = u := fun t ht =>
      (dist_eq_zero.1 (by rw [hc.dist_left ht, dist_self, mul_zero])).symm
    refine ⟨0, left_mem_Icc.2 zero_le_one, fun t ht => ?_, fun t ht => ?_⟩
    · rw [hcu t ⟨ht.1, ht.2.trans zero_le_one⟩]; linarith
    · rw [hcu t ht]; linarith
  have hD : 0 < dist u v := dist_pos.2 hne
  set D := dist u v with hDdef
  set k := (D + dist u z - dist v z) / 2 with hk
  set k' := (D + dist u (n z) - dist v (n z)) / 2 with hk'
  have hkk : |k - k'| ≤ 2 * ε := by
    have e1 := n.dist_eq v z
    have e2 := m.dist_eq u (n z)
    have := dist_triangle4 v (n v) (n z) (n z)
    have := dist_triangle (n v) v (n z)
    have := dist_triangle4 u (m u) (m (n z)) z
    have := dist_triangle4 (m u) u z (m (n z))
    rw [abs_le]
    constructor <;> linarith [dist_comm v (n v), dist_comm u (m u), dist_comm z (m (n z)),
      dist_self (n z)]
  obtain ⟨hk1, hk2⟩ := abs_le.1 hkk
  have hrange : ∀ w, 0 ≤ (D + dist u w - dist v w) / 2 ∧ (D + dist u w - dist v w) / 2 ≤ D :=
    fun w => ⟨by linarith [dist_triangle v u w, dist_comm u v],
      by linarith [dist_triangle u v w]⟩
  have h0 : 0 ≤ min k k' := le_min (hrange z).1 (hrange (n z)).1
  have hmax : max k k' ≤ D := max_le (hrange z).2 (hrange (n z)).2
  refine ⟨min k k' / D, ⟨by positivity, (div_le_one hD).2 ((min_le_left _ _).trans
    ((le_max_left _ _).trans hmax))⟩, fun t ht => ?_, fun t ht => ?_⟩
  · have hs : t * D ≤ min k k' := (le_div_iff₀ hD).1 ht.2
    refine (dist_map_le_of_le_product hX m hc hu hz ⟨ht.1, ht.2.trans ((div_le_one hD).2
      ((min_le_left _ _).trans (hrange z).2))⟩ (hs.trans (min_le_left _ _))
      (hs.trans (min_le_right _ _))).trans (by linarith)
  · have hs : min k k' ≤ t * D := (div_le_iff₀ hD).1 ht.1
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨le_trans (by positivity) ht.1, ht.2⟩
    -- move to the larger product
    set t' := max t (max k k' / D) with ht'
    have ht'1 : t' ∈ Icc (0 : ℝ) 1 :=
      ⟨ht01.1.trans (le_max_left _ _), max_le ht.2 ((div_le_one hD).2 hmax)⟩
    have hge : max k k' ≤ t' * D := (div_le_iff₀ hD).1 (le_max_right _ _)
    have hgap : (t' - t) * D ≤ 2 * ε := by
      have : t' * D = max (t * D) (max k k') := by
        rw [ht', max_mul_of_nonneg _ _ hD.le, div_mul_cancel₀ _ hD.ne']
      rw [sub_mul, this, sub_le_iff_le_add]
      refine max_le (by linarith) (max_le ?_ ?_) <;>
        rcases min_choice k k' with e | e <;> linarith
    have hr : dist (c t') (n (c t')) ≤ 2 + 3 * ε := by
      have h := dist_map_le_of_le_product hX n (c := fun s => c (1 - s)) hc.reverse
        (z := n z) (z' := z) hv (by rw [dist_self]; exact hε0) (t := 1 - t')
        ⟨by linarith [ht'1.2], by linarith [ht'1.1]⟩
        (by rw [dist_comm v u, ← hDdef]; linarith [le_max_right k k'])
        (by rw [dist_comm v u, ← hDdef]; linarith [le_max_left k k'])
      simpa using h
    have hd : dist (c t) (c t') = (t' - t) * D := by
      rw [hc.dist_eq t ht01 t' ht'1, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (le_max_left _ _))]
    have h4 := dist_triangle4 (c t) (c t') (n (c t')) (n (c t))
    rw [n.dist_eq, dist_comm (c t') (c t)] at h4
    linarith

end HypConvex

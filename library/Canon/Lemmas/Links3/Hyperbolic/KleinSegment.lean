/-
Geodesic segments of hyperbolic 3-space in the Klein model.
-/
import Canon.Lemmas.Hyperbolic.Borromean.KleinCoord
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions
import Mathlib.Analysis.Convex.Segment

/-!
# Geodesic segments in the Klein model

* `Published3.Links.KleinSegment.dist_add_dist_eq_iff`: the point `x` lies on the geodesic segment
  from `p` to `q` exactly when the Klein coordinates of `x` lie on the Euclidean segment between
  those of `p` and `q`.
* `Published3.Links.KleinSegment.mem_closure_iff`: a point lies in the closure of a set exactly
  when its Klein coordinates lie in the closure of the Klein coordinates of the set.
-/

open Complex Hyperbolic UpperHalfSpace IsBorromeanStructure

noncomputable section

namespace Published3.Links.KleinSegment

/-- The time coordinate of the point `(z, t)` on the hyperboloid. -/
def height (p : UpperHalfSpace) : ℝ :=
  (normSq p.z + p.t ^ 2 + 1) / (2 * p.t)

/-- The time coordinate is positive. -/
theorem height_pos (p : UpperHalfSpace) : 0 < height p := by
  have := normSq_add_sq_pos p
  have := p.t_pos
  unfold height
  positivity

/-- The distance of two points in terms of their Klein coordinates. -/
theorem cosh_dist (p q : UpperHalfSpace) :
    Real.cosh (dist p q) =
      height p * height q * (1 - (kleinCoord p 0 * kleinCoord q 0 + kleinCoord p 1 * kleinCoord q 1
        + kleinCoord p 2 * kleinCoord q 2)) := by
  have hp := normSq_add_sq_pos p
  have hq := normSq_add_sq_pos q
  have hpt := p.t_pos
  have hqt := q.t_pos
  refine (HalfSpaceAux.cosh_rawDist p.z q.z p.2 q.2).trans ?_
  change 1 + (normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * p.t * q.t) = _
  rw [kleinCoord_zero, kleinCoord_zero, kleinCoord_one, kleinCoord_one, kleinCoord_two,
    kleinCoord_two, height, height]
  have h : ∀ w : ℂ, normSq w = w.re ^ 2 + w.im ^ 2 := fun w => by rw [normSq_apply]; ring
  rw [h] at hp hq
  rw [h, h, h, sub_re, sub_im]
  field_simp
  ring

/-- A vector of Minkowski space that is lightlike and orthogonal to a unit timelike vector is
zero. -/
theorem eq_zero_of_orthogonal {w x y z a b c d : ℝ} (h : w ^ 2 - (x ^ 2 + y ^ 2 + z ^ 2) = 1)
    (ho : a * w = b * x + c * y + d * z) (hl : a ^ 2 = b ^ 2 + c ^ 2 + d ^ 2) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have key : a ^ 2 ≤ 0 := by
    have h1 : (b * x + c * y + d * z) ^ 2 ≤ (b ^ 2 + c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
      nlinarith [sq_nonneg (b * y - c * x), sq_nonneg (b * z - d * x), sq_nonneg (c * z - d * y)]
    rw [← ho, ← hl] at h1
    nlinarith
  have ha : a = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm key (sq_nonneg a))
  rw [ha] at hl
  refine ⟨ha, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]

/-- The Klein coordinates of a point and its time coordinate satisfy the equation of the
hyperboloid. -/
theorem height_sq (p : UpperHalfSpace) :
    height p * height p * (1 - (kleinCoord p 0 * kleinCoord p 0 + kleinCoord p 1 * kleinCoord p 1
      + kleinCoord p 2 * kleinCoord p 2)) = 1 := by
  rw [← cosh_dist, dist_self, Real.cosh_zero]

/-- A point whose Klein coordinates lie on the segment between those of `p` and `q` lies on the
geodesic segment from `p` to `q`. -/
theorem dist_add_dist_of_mem_segment {p q x : UpperHalfSpace}
    (h : kleinCoord x ∈ segment ℝ (kleinCoord p) (kleinCoord q)) :
    dist p x + dist x q = dist p q := by
  obtain ⟨a, b, ha, hb, hab, hx⟩ := h
  have h0 : kleinCoord x 0 = a * kleinCoord p 0 + b * kleinCoord q 0 := by rw [← hx]; rfl
  have h1 : kleinCoord x 1 = a * kleinCoord p 1 + b * kleinCoord q 1 := by rw [← hx]; rfl
  have h2 : kleinCoord x 2 = a * kleinCoord p 2 + b * kleinCoord q 2 := by rw [← hx]; rfl
  have hp := height_pos p
  have hq := height_pos q
  have hxp := height_pos x
  have ep := height_sq p
  have eq := height_sq q
  have ex := height_sq x
  have c0 := cosh_dist p q
  have c1 := cosh_dist p x
  have c2 := cosh_dist x q
  set α := a * height x / height p with hα
  set β := b * height x / height q with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have eα : a * height x = α * height p := by rw [hα]; field_simp
  have eβ : b * height x = β * height q := by rw [hβ]; field_simp
  have e : height x = α * height p + β * height q := by
    rw [← eα, ← eβ, ← add_mul, hab, one_mul]
  have e0 : height x * kleinCoord x 0 =
      α * (height p * kleinCoord p 0) + β * (height q * kleinCoord q 0) := by
    rw [h0]; linear_combination kleinCoord p 0 * eα + kleinCoord q 0 * eβ
  have e1 : height x * kleinCoord x 1 =
      α * (height p * kleinCoord p 1) + β * (height q * kleinCoord q 1) := by
    rw [h1]; linear_combination kleinCoord p 1 * eα + kleinCoord q 1 * eβ
  have e2 : height x * kleinCoord x 2 =
      α * (height p * kleinCoord p 2) + β * (height q * kleinCoord q 2) := by
    rw [h2]; linear_combination kleinCoord p 2 * eα + kleinCoord q 2 * eβ
  have d1 : Real.cosh (dist p x) = α + β * Real.cosh (dist p q) := by
    linear_combination c1 - β * c0 + α * ep + height p * e - height p * kleinCoord p 0 * e0
      - height p * kleinCoord p 1 * e1 - height p * kleinCoord p 2 * e2
  have d2 : Real.cosh (dist x q) = α * Real.cosh (dist p q) + β := by
    linear_combination c2 - α * c0 + β * eq + height q * e - height q * kleinCoord q 0 * e0
      - height q * kleinCoord q 1 * e1 - height q * kleinCoord q 2 * e2
  have d3 : α * Real.cosh (dist p x) + β * Real.cosh (dist x q) = 1 := by
    linear_combination ex + α * c1 + β * c2 - height x * e + height x * kleinCoord x 0 * e0
      + height x * kleinCoord x 1 * e1 + height x * kleinCoord x 2 * e2
  have hs : ∀ y z : UpperHalfSpace, 0 ≤ Real.sinh (dist y z) := fun y z =>
    Real.sinh_nonneg_iff.2 dist_nonneg
  have hsq : ∀ y z : UpperHalfSpace,
      Real.sinh (dist y z) ^ 2 = Real.cosh (dist y z) ^ 2 - 1 := fun y z => by
    rw [Real.cosh_sq]; ring
  have s1 : Real.sinh (dist p x) = β * Real.sinh (dist p q) := by
    refine (sq_eq_sq₀ (hs _ _) (mul_nonneg hβ0 (hs _ _))).1 ?_
    rw [mul_pow, hsq, hsq, d1]
    rw [d1, d2] at d3
    linear_combination d3
  have s2 : Real.sinh (dist x q) = α * Real.sinh (dist p q) := by
    refine (sq_eq_sq₀ (hs _ _) (mul_nonneg hα0 (hs _ _))).1 ?_
    rw [mul_pow, hsq, hsq, d2]
    rw [d1, d2] at d3
    linear_combination d3
  refine HalfSpaceAux.eq_of_cosh_eq (add_nonneg dist_nonneg dist_nonneg) dist_nonneg ?_
  rw [Real.cosh_add, s1, s2, d1, d2]
  rw [d1, d2] at d3
  linear_combination Real.cosh (dist p q) * d3 + α * β * hsq p q

/-- The Klein coordinates of a point of the geodesic segment from `p` to `q` lie on the segment
between those of `p` and `q`. -/
theorem mem_segment_of_dist_add_dist {p q x : UpperHalfSpace}
    (h : dist p x + dist x q = dist p q) :
    kleinCoord x ∈ segment ℝ (kleinCoord p) (kleinCoord q) := by
  rcases eq_or_ne p q with rfl | hne
  · rw [dist_self] at h
    have hpx : p = x := dist_le_zero.1 (by linarith [dist_nonneg (x := x) (y := p)])
    rw [hpx]
    exact left_mem_segment ..
  have hD : 0 < Real.sinh (dist p q) := Real.sinh_pos_iff.2 (dist_pos.2 hne)
  have hA : 0 ≤ Real.sinh (dist p x) := Real.sinh_nonneg_iff.2 dist_nonneg
  have hB : 0 ≤ Real.sinh (dist x q) := Real.sinh_nonneg_iff.2 dist_nonneg
  have hx := height_pos x
  have hp := height_pos p
  have hq := height_pos q
  have ep := height_sq p
  have eq := height_sq q
  have ex := height_sq x
  have c0 := cosh_dist p q
  have c1 := cosh_dist p x
  have c2 := cosh_dist x q
  have eS : Real.sinh (dist p q) = Real.sinh (dist p x) * Real.cosh (dist x q) +
      Real.cosh (dist p x) * Real.sinh (dist x q) := by rw [← h, Real.sinh_add]
  have eC : Real.cosh (dist p q) = Real.cosh (dist p x) * Real.cosh (dist x q) +
      Real.sinh (dist p x) * Real.sinh (dist x q) := by rw [← h, Real.cosh_add]
  have qA := Real.cosh_sq (dist p x)
  have qB := Real.cosh_sq (dist x q)
  set D := Real.sinh (dist p q)
  set A := Real.sinh (dist p x)
  set B := Real.sinh (dist x q)
  set C := Real.cosh (dist p q)
  set A' := Real.cosh (dist p x)
  set B' := Real.cosh (dist x q)
  obtain ⟨v0, v1, v2, v3⟩ := eq_zero_of_orthogonal (w := height p)
    (x := height p * kleinCoord p 0) (y := height p * kleinCoord p 1)
    (z := height p * kleinCoord p 2)
    (a := D * height x - B * height p - A * height q)
    (b := D * (height x * kleinCoord x 0) - B * (height p * kleinCoord p 0)
      - A * (height q * kleinCoord q 0))
    (c := D * (height x * kleinCoord x 1) - B * (height p * kleinCoord p 1)
      - A * (height q * kleinCoord q 1))
    (d := D * (height x * kleinCoord x 2) - B * (height p * kleinCoord p 2)
      - A * (height q * kleinCoord q 2))
    (by linear_combination ep)
    (by linear_combination -D * c1 - B * ep + A * c0 + A' * eS - A * eC + B * qA)
    (by linear_combination D ^ 2 * ex + B ^ 2 * ep + A ^ 2 * eq + 2 * D * B * c1 + 2 * D * A * c2
          - 2 * A * B * c0 + (D - (A * B' + A' * B)) * eS + 2 * A * B * eC - A ^ 2 * qB
          - B ^ 2 * qA)
  refine ⟨B * height p / (D * height x), A * height q / (D * height x), by positivity,
    by positivity, ?_, ?_⟩
  · rw [← add_div, div_eq_one_iff_eq (by positivity)]
    linear_combination -v0
  · have key : ∀ u v w : ℝ,
        D * (height x * u) - B * (height p * v) - A * (height q * w) = 0 →
          B * height p / (D * height x) * v + A * height q / (D * height x) * w = u := by
      intro u v w e
      field_simp
      linear_combination -e
    funext j
    fin_cases j
    · exact key _ _ _ v1
    · exact key _ _ _ v2
    · exact key _ _ _ v3

/-- **Geodesic segments in the Klein model.**  The point `x` lies on the geodesic segment from `p`
to `q` exactly when its Klein coordinates lie on the Euclidean segment between those of `p` and
`q`. -/
theorem dist_add_dist_eq_iff {p q x : UpperHalfSpace} :
    dist p x + dist x q = dist p q ↔ kleinCoord x ∈ segment ℝ (kleinCoord p) (kleinCoord q) :=
  ⟨mem_segment_of_dist_add_dist, dist_add_dist_of_mem_segment⟩

/-- Every point of the Euclidean segment between the Klein coordinates of two points is the vector
of Klein coordinates of a point. -/
theorem exists_of_mem_segment {p q : UpperHalfSpace} {k : Fin 3 → ℝ}
    (hk : k ∈ segment ℝ (kleinCoord p) (kleinCoord q)) : ∃ x, kleinCoord x = k := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hk
  refine exists_kleinCoord_eq ?_
  have hp := sum_sq_kleinCoord_lt_one p
  have hq := sum_sq_kleinCoord_lt_one q
  have h : ∀ j, (a • kleinCoord p + b • kleinCoord q) j ^ 2 ≤
      a * kleinCoord p j ^ 2 + b * kleinCoord q j ^ 2 := fun j => by
    change (a * kleinCoord p j + b * kleinCoord q j) ^ 2 ≤ _
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (kleinCoord p j - kleinCoord q j))]
  refine (Finset.sum_le_sum fun j _ => h j).trans_lt ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    rw [hab, zero_mul, zero_add, one_mul]
    exact hq
  · nlinarith

/-- The Klein coordinates are continuous. -/
theorem continuous_kleinCoord : Continuous kleinCoord := by
  have hz := continuous_fst_coord
  have hn := (continuous_normSq.comp hz).add (continuous_snd_coord.pow 2)
  have hD : ∀ p : UpperHalfSpace, normSq p.z + p.t ^ 2 + 1 ≠ 0 := fun p =>
    (add_pos (normSq_add_sq_pos p) one_pos).ne'
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact (continuous_const.mul (continuous_re.comp hz)).div (hn.add continuous_const) hD
  · exact (continuous_const.mul (continuous_im.comp hz)).div (hn.add continuous_const) hD
  · exact (hn.sub continuous_const).div (hn.add continuous_const) hD

/-- The coordinates `(z, t)` of the point with given Klein coordinates. -/
def coordinates (k : Fin 3 → ℝ) : ℂ × ℝ :=
  (((k 0 : ℂ) + k 1 * I) / ((1 - k 2 : ℝ) : ℂ),
    √(1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) / (1 - k 2))

/-- The third Klein coordinate of a point is less than one. -/
theorem one_sub_kleinCoord_two (p : UpperHalfSpace) :
    1 - kleinCoord p 2 = 2 / (normSq p.z + p.t ^ 2 + 1) := by
  have := normSq_add_sq_pos p
  rw [kleinCoord_two]
  field_simp
  ring

/-- The coordinates of a point are recovered from its Klein coordinates. -/
theorem coordinates_kleinCoord (p : UpperHalfSpace) : coordinates (kleinCoord p) = p.1 := by
  have hN := normSq_add_sq_pos p
  have ht := p.t_pos
  have h := one_sub_sum_sq_kleinCoord p
  rw [Fin.sum_univ_three] at h
  refine Prod.ext ?_ ?_
  · change ((kleinCoord p 0 : ℂ) + kleinCoord p 1 * I) / ((1 - kleinCoord p 2 : ℝ) : ℂ) = p.z
    rw [one_sub_kleinCoord_two, kleinCoord_zero, kleinCoord_one]
    have hne : ((normSq p.z + p.t ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : normSq p.z + p.t ^ 2 + 1 ≠ 0)
    push_cast at hne ⊢
    field_simp
    exact re_add_im p.z
  · change √(1 - (kleinCoord p 0 ^ 2 + kleinCoord p 1 ^ 2 + kleinCoord p 2 ^ 2)) /
      (1 - kleinCoord p 2) = p.t
    rw [h, one_sub_kleinCoord_two, show 4 * p.t ^ 2 / (normSq p.z + p.t ^ 2 + 1) ^ 2 =
      (2 * p.t / (normSq p.z + p.t ^ 2 + 1)) ^ 2 by rw [div_pow, mul_pow]; norm_num,
      Real.sqrt_sq (by positivity)]
    field_simp

/-- A point lies in the closure of a set exactly when its Klein coordinates lie in the closure of
the set of Klein coordinates. -/
theorem mem_closure_iff {S : Set UpperHalfSpace} {p : UpperHalfSpace} :
    p ∈ closure S ↔ kleinCoord p ∈ closure (kleinCoord '' S) := by
  refine ⟨fun h => image_closure_subset_closure_image continuous_kleinCoord ⟨p, h, rfl⟩,
    fun h => ?_⟩
  have hne : 1 - kleinCoord p 2 ≠ 0 := by
    have := normSq_add_sq_pos p
    rw [one_sub_kleinCoord_two]
    positivity
  have hc : ContinuousAt coordinates (kleinCoord p) := by
    have h0 : ∀ j, Continuous fun k : Fin 3 → ℝ => k j := continuous_apply
    have h1 : Continuous fun k : Fin 3 → ℝ => 1 - k 2 := continuous_const.sub (h0 2)
    have h2 : Continuous fun k : Fin 3 → ℝ => (k 0 : ℂ) + k 1 * I :=
      (continuous_ofReal.comp (h0 0)).add ((continuous_ofReal.comp (h0 1)).mul continuous_const)
    have h3 : Continuous fun k : Fin 3 → ℝ => √(1 - (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2)) :=
      (continuous_const.sub ((((h0 0).pow 2).add ((h0 1).pow 2)).add ((h0 2).pow 2))).sqrt
    exact (h2.continuousAt.div (continuous_ofReal.comp h1).continuousAt
      (ofReal_ne_zero.2 hne)).prodMk (h3.continuousAt.div h1.continuousAt hne)
  have key := hc.continuousWithinAt.mem_closure_image h
  rw [coordinates_kleinCoord, Set.image_image] at key
  simp only [coordinates_kleinCoord] at key
  exact closure_subtype.2 key

end Published3.Links.KleinSegment

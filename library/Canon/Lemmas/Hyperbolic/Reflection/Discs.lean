/-
Reflection groups of right-angled disc patterns.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Volume

/-!
# Planes over discs

The plane over the boundary of the disc of centre `c` and radius `r` is oriented so that its
negative side lies over the disc. The product of two such planes is
`(r² + r'² - |c - c'|²) / (2 r r')`: zero for orthogonal circles, `-1` for externally tangent
discs and less for discs further apart. So a finite pattern of discs, any two orthogonal or with
disjoint interiors, generates a right-angled reflection group.

## Main results

* `Hyperbolic.Wall.inner_disc_disc`, `Hyperbolic.Wall.boundaryValue_disc_neg_iff`.
* `Hyperbolic.RightAngledWalls.ofDiscs`: the group of a disc pattern.
-/

open Complex ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Wall

/-- The plane over the circle of centre `c` and radius `r`, negative over the disc. -/
def disc (c : ℂ) (r : ℝ) (hr : 0 < r) : Wall where
  a := 1 / r
  b := -(c / r)
  d := (normSq c - r ^ 2) / r
  normal := by
    rw [normSq_neg, normSq_div, normSq_ofReal]
    field_simp
    ring

variable {c c' : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')

/-- The product of the planes over two discs. -/
theorem inner_disc_disc : (disc c r hr).inner (disc c' r' hr') =
    (r ^ 2 + r' ^ 2 - dist c c' ^ 2) / (2 * r * r') := by
  rw [dist_eq, ← normSq_eq_norm_sq]
  simp only [inner, disc, normSq_apply, mul_re, sub_re, sub_im, conj_re, conj_im, neg_re, neg_im,
    div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- The boundary function of the plane over a disc. -/
theorem boundaryValue_disc (z : ℂ) :
    (disc c r hr).boundaryValue z = (dist z c ^ 2 - r ^ 2) / r := by
  rw [dist_eq, ← normSq_eq_norm_sq]
  simp only [boundaryValue, disc, normSq_apply, mul_re, sub_re, sub_im, conj_re, conj_im, neg_re,
    neg_im, div_ofReal_re, div_ofReal_im]
  field_simp
  ring

/-- A point is covered by the plane over a disc exactly when it lies in the open disc. -/
theorem boundaryValue_disc_neg_iff (z : ℂ) :
    (disc c r hr).boundaryValue z < 0 ↔ dist z c < r := by
  rw [boundaryValue_disc, div_lt_iff₀ hr, zero_mul, sub_neg]
  exact sq_lt_sq₀ dist_nonneg hr.le

/-- The normal at a point is the radius vector divided by the radius. -/
theorem normalAt_disc (z : ℂ) : (disc c r hr).normalAt z = (z - c) / r := by
  simp only [normalAt, disc, ofReal_div, ofReal_one]
  ring

/-- The height function of the plane over a disc is positive above the radius. -/
theorem value_disc_pos {p : UpperHalfSpace} (hp : r < p.t) : 0 < (disc c r hr).value p := by
  have h : 0 < p.t * (disc c r hr).value p := by
    rw [mul_value, boundaryValue_disc]
    have e : (dist p.z c ^ 2 - r ^ 2) / r + (disc c r hr).a * p.t ^ 2 =
        (dist p.z c ^ 2 + (p.t ^ 2 - r ^ 2)) / r := by
      simp only [disc]
      field_simp
      ring
    rw [e]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sub_pos.2 (pow_lt_pow_left₀ hp hr.le two_ne_zero))) hr
  exact (mul_pos_iff_of_pos_left p.t_pos).1 h

end Wall

namespace RightAngledWalls

/-- A pattern of finitely many discs, any two with orthogonal boundaries or with disjoint
interiors, as a right-angled family of planes. -/
def ofDiscs {ι : Type*} [Fintype ι] (c : ι → ℂ) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (h : ∀ i j, i ≠ j → dist (c i) (c j) ^ 2 = r i ^ 2 + r j ^ 2 ∨
      r i + r j ≤ dist (c i) (c j)) : RightAngledWalls ι where
  wall i := Wall.disc (c i) (r i) (hr i)
  inner_eq_zero_or_le i j hij := by
    rw [Wall.inner_disc_disc]
    rcases h i j hij with h | h
    · exact Or.inl (by rw [h, sub_self, zero_div])
    · refine Or.inr ((div_le_iff₀ (mul_pos (mul_pos two_pos (hr i)) (hr j))).2 ?_)
      have := pow_le_pow_left₀ (add_pos (hr i) (hr j)).le h 2
      linarith
  base := UpperHalfSpace.mk 0 (1 + ∑ i, r i)
    (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hr i).le))
  value_base_pos i := Wall.value_disc_pos _ (by
    have := Finset.single_le_sum (fun j _ => (hr j).le) (Finset.mem_univ i)
    show r i < 1 + ∑ j, r j
    linarith)

end RightAngledWalls

end Hyperbolic

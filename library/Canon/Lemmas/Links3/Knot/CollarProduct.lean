/-
A collar of the boundary torus of a knot exterior, as an annulus times a circle.
-/
import Canon.Lemmas.Links3.Knot.HalfNeighbourhood

/-!
# A collar as a product

Between a tubular neighbourhood of a knot and the one of half the radius there is a collar of the
boundary torus.  It is an annulus times a circle, the circles of the annulus running along the knot.

## Main results

* `Published3.collar h m`: the map of the annulus `1/(4(m + 1)) ≤ |p| ≤ 1` times the circle.
* `Published3.collar_injective`, `Published3.collar_mem_iff`, `Published3.exists_collar_eq`: it is
  injective, and meets the exterior of the larger neighbourhood over the inner circle only.
-/

open Metric Set Knot

noncomputable section

namespace Published3

variable {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The annulus `1/(4(m + 1)) ≤ |p| ≤ 1`. -/
def annulus (m : ℕ) : Set ℂ := {p | 1 / 4 ≤ (m + 1) * ‖p‖ ∧ ‖p‖ ≤ 1}

theorem annulus_norm_pos {m : ℕ} (p : annulus m) : 0 < ‖(p : ℂ)‖ := by
  refine (norm_nonneg _).lt_of_ne fun h => ?_
  have := p.2.1
  rw [← h] at this
  norm_num at this

/-- The direction of a point of the annulus. -/
def direction {m : ℕ} (p : annulus m) : Circle :=
  ⟨p / ‖(p : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (annulus_norm_pos p).ne'])⟩

theorem continuous_direction (m : ℕ) : Continuous (direction (m := m)) :=
  (continuous_subtype_val.div (by fun_prop) fun p => by
    exact_mod_cast (annulus_norm_pos p).ne').subtype_mk _

theorem norm_mul_direction {m : ℕ} (p : annulus m) : (‖(p : ℂ)‖ : ℂ) * direction p = p := by
  have h : (‖(p : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (annulus_norm_pos p).ne'
  exact mul_div_cancel₀ _ h

/-- The radius in the tubular neighbourhood: one over the inner circle and half over the outer
circle. -/
def height (m : ℕ) (r : ℝ) : ℝ := 1 - ((m + 1) * r - 1 / 4) / (2 * (m + 3 / 4))

theorem height_one (m : ℕ) : height m 1 = 1 / 2 := by
  have : (0 : ℝ) < m + 3 / 4 := by positivity
  rw [height]
  field_simp
  ring

theorem height_injective (m : ℕ) : Function.Injective (height m) := by
  intro r s h
  have h1 : (0 : ℝ) < m + 3 / 4 := by positivity
  have h2 : (0 : ℝ) < m + 1 := by positivity
  simp only [height] at h
  have h3 := (div_left_inj' (by positivity)).1 (sub_right_injective h)
  exact mul_left_cancel₀ h2.ne' (by linarith)

theorem height_le_one_iff {m : ℕ} {r : ℝ} : height m r ≤ 1 ↔ 1 / 4 ≤ (m + 1) * r := by
  have h1 : (0 : ℝ) < 2 * (m + 3 / 4) := by positivity
  rw [height, sub_le_self_iff, le_div_iff₀ h1, zero_mul, sub_nonneg]

theorem half_le_height {m : ℕ} {r : ℝ} (hr : r ≤ 1) : 1 / 2 ≤ height m r := by
  have h1 : (0 : ℝ) < 2 * (m + 3 / 4) := by positivity
  have h2 : (0 : ℝ) < m + 1 := by positivity
  rw [height, le_sub_comm, div_le_iff₀ h1]
  nlinarith

theorem mem_exterior_iff (h : IsOrientedNeighbourhood k ν) {z : Circle} {w : ℂ} :
    ν (z, w) ∈ neighbourhoodExterior ν ↔ 1 ≤ ‖w‖ := by
  rw [neighbourhoodExterior, mem_compl_iff, h.isOpenEmbedding.injective.mem_set_image]
  exact not_lt (a := ‖w‖) (b := 1)

theorem mem_exterior_halve_iff (h : IsOrientedNeighbourhood k ν) {z : Circle} {w : ℂ} :
    ν (z, w) ∈ neighbourhoodExterior (halve ν) ↔ 1 / 2 ≤ ‖w‖ := by
  have e : ν (z, w) = halve ν (z, 2 * w) := by simp [halve]
  rw [e, mem_exterior_iff (isOrientedNeighbourhood_halve h), norm_mul, Complex.norm_ofNat,
    div_le_iff₀' two_pos]

theorem exterior_subset_halve (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    neighbourhoodExterior ν ⊆ neighbourhoodExterior (halve ν) := by
  rintro x hx ⟨⟨z, w⟩, hw, rfl⟩
  refine hx ⟨(z, w / 2), ?_, rfl⟩
  have hw : ‖w‖ < 1 := hw
  change ‖w / 2‖ < 1
  rw [norm_div, Complex.norm_ofNat]
  linarith

theorem norm_height_mul (m : ℕ) {r : ℝ} (hr : r ≤ 1) (w : Circle) :
    ‖(height m r : ℂ) * w‖ = height m r := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (one_half_pos.le.trans (half_le_height hr))]

/-- The collar: the circles of the annulus run along the knot, the second factor runs around it. -/
def collar (h : IsOrientedNeighbourhood k ν) (m : ℕ) :
    C(annulus m × Circle, neighbourhoodExterior (halve ν)) where
  toFun x := ⟨ν (direction x.1, height m ‖(x.1 : ℂ)‖ * x.2), (mem_exterior_halve_iff h).2 (by
    rw [norm_height_mul m x.1.2.2]
    exact half_le_height x.1.2.2)⟩
  continuous_toFun := by
    refine (h.isOpenEmbedding.continuous.comp (Continuous.prodMk
      ((continuous_direction m).comp continuous_fst) ?_)).subtype_mk _
    unfold height
    fun_prop

theorem coe_collar (h : IsOrientedNeighbourhood k ν) {m : ℕ} (x : annulus m × Circle) :
    (collar h m x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      ν (direction x.1, height m ‖(x.1 : ℂ)‖ * x.2) := rfl

theorem collar_injective (h : IsOrientedNeighbourhood k ν) (m : ℕ) :
    Function.Injective (collar h m) := by
  intro x y hxy
  have h1 := Prod.ext_iff.1 (h.isOpenEmbedding.injective (congrArg Subtype.val hxy))
  have h2 : height m ‖(x.1 : ℂ)‖ = height m ‖(y.1 : ℂ)‖ := by
    rw [← norm_height_mul m x.1.2.2 x.2, ← norm_height_mul m y.1.2.2 y.2]
    exact congrArg norm h1.2
  have h3 := height_injective m h2
  have h4 : (height m ‖(y.1 : ℂ)‖ : ℂ) ≠ 0 := by
    exact_mod_cast (one_half_pos.trans_le (half_le_height y.1.2.2)).ne'
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext (mul_left_cancel₀ h4 ?_))
  · rw [← norm_mul_direction x.1, ← norm_mul_direction y.1, h3, show direction x.1 = _ from h1.1]
  · rw [← h2]
    exact h1.2.trans (by rw [h2])

/-- Over the outer circle the collar is the boundary torus. -/
theorem collar_outer (h : IsOrientedNeighbourhood k ν) {m : ℕ} (p : annulus m) (z w : Circle)
    (hp : (p : ℂ) = z) :
    collar h m (p, w) = (isOrientedNeighbourhood_halve h).boundaryPoint (z, w) := by
  have hn : ‖(p : ℂ)‖ = 1 := by rw [hp, Circle.norm_coe]
  have hd : direction p = z := Subtype.ext (by
    change (p : ℂ) / ‖(p : ℂ)‖ = z
    rw [hn, hp, Complex.ofReal_one, div_one])
  refine Subtype.ext ?_
  rw [coe_collar, hd, hn, height_one]
  change _ = ν (z, (w : ℂ) / 2)
  congr 2
  push_cast
  ring

/-- The collar meets the smaller exterior over the inner circle. -/
theorem collar_mem_iff (h : IsOrientedNeighbourhood k ν) {m : ℕ} (x : annulus m × Circle) :
    (collar h m x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ neighbourhoodExterior ν ↔
      (m + 1) * ‖(x.1 : ℂ)‖ = 1 / 4 := by
  rw [coe_collar, mem_exterior_iff h, norm_height_mul m x.1.2.2]
  have h1 : (0 : ℝ) < 2 * (m + 3 / 4) := by positivity
  rw [height, le_sub_self_iff, div_le_iff₀ h1, zero_mul, sub_nonpos]
  exact ⟨fun h => le_antisymm h x.1.2.1, fun h => h.le⟩

/-- Over the inner circle the collar is the boundary torus of the smaller exterior. -/
theorem collar_inner (h : IsOrientedNeighbourhood k ν) {m : ℕ} {p : annulus m} {z : Circle}
    (hp : (m + 1) * (p : ℂ) = z / 4) (w : Circle) :
    (collar h m (p, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (z, w) := by
  have hm : ‖(m + 1 : ℂ)‖ = m + 1 := by exact_mod_cast Complex.norm_natCast (m + 1)
  have hn : (m + 1) * ‖(p : ℂ)‖ = 1 / 4 := by
    rw [← hm, ← norm_mul, hp, norm_div, Circle.norm_coe, Complex.norm_ofNat]
  have hh : height m ‖(p : ℂ)‖ = 1 := by rw [height, hn, sub_self, zero_div, sub_zero]
  have hz : direction p = z := by
    refine Subtype.ext (mul_left_cancel₀ (a := (1 / 4 : ℂ)) (by norm_num) ?_)
    have h4 : ((m + 1 : ℂ) * ‖(p : ℂ)‖) = 1 / 4 := by simpa using congrArg (fun r : ℝ => (r : ℂ)) hn
    rw [← h4, mul_assoc]
    exact (congrArg _ (norm_mul_direction p)).trans (hp.trans (by rw [h4]; ring))
  rw [coe_collar, hh, hz, Complex.ofReal_one, one_mul]

theorem exists_circle_eq {m : ℕ} {p : annulus m} (hp : (m + 1) * ‖(p : ℂ)‖ = 1 / 4) :
    ∃ z : Circle, (m + 1) * (p : ℂ) = z / 4 := by
  have h4 : ((m + 1 : ℂ) * ‖(p : ℂ)‖) = 1 / 4 := by simpa using congrArg (fun r : ℝ => (r : ℂ)) hp
  refine ⟨direction p, ?_⟩
  calc (m + 1) * (p : ℂ) = (m + 1) * (‖(p : ℂ)‖ * direction p) := by rw [norm_mul_direction]
    _ = direction p / 4 := by rw [← mul_assoc, h4]; ring

/-- What is left of the exterior is the collar. -/
theorem exists_collar_eq (h : IsOrientedNeighbourhood k ν) (m : ℕ)
    (y : neighbourhoodExterior (halve ν))
    (hy : (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∉ neighbourhoodExterior ν) :
    ∃ x, collar h m x = y := by
  obtain ⟨⟨z, w⟩, hw, hzw⟩ := not_not.1 hy
  have hw : ‖w‖ < 1 := hw
  have hw' : 1 / 2 ≤ ‖w‖ := (mem_exterior_halve_iff h).1 (hzw ▸ y.2)
  have h1 : (0 : ℝ) < m + 1 := by positivity
  have h2 : (0 : ℝ) < m + 3 / 4 := by positivity
  have h0 : 0 < ‖w‖ := one_half_pos.trans_le hw'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (m + 1) * r = 1 / 4 + (1 - ‖w‖) * (2 * (m + 3 / 4)) :=
    ⟨_, mul_div_cancel₀ _ h1.ne'⟩
  have hr0 : 1 / 4 ≤ (m + 1) * r := by
    rw [hr]
    nlinarith
  have hr1 : r ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ h1
    rw [hr]
    nlinarith
  have hrp : 0 < r := pos_of_mul_pos_right (by linarith) h1.le
  have hh : height m r = ‖w‖ := by
    rw [height, hr]
    field_simp
    ring
  have hn : ‖(r : ℂ) * z‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hrp.le]
  refine ⟨(⟨r * z, by rw [hn]; exact hr0, by rw [hn]; exact hr1⟩,
    ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self h0.ne'])⟩), Subtype.ext ?_⟩
  rw [coe_collar, ← hzw]
  have hw0 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hrp.ne'
  congr 2
  · refine Subtype.ext ?_
    change (r * z : ℂ) / ‖(r * z : ℂ)‖ = z
    rw [hn]
    exact mul_div_cancel_left₀ _ hr0
  · change (height m ‖(r * z : ℂ)‖ : ℂ) * (w / ‖w‖) = w
    rw [hn, hh]
    exact mul_div_cancel₀ _ hw0

end Published3

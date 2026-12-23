/-
The exterior of the great circle of the 3-sphere as a solid torus.
-/
import Canon.Knot.Quandle
import Canon.Lemmas.Knot.OpenBook
import Canon.Lemmas.Knot.SphereCable
import Canon.Lemmas.Knot.TrefoilExteriorConjugates
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Topology.DiscBoundary

/-!
# The exterior of the great circle

The 3-sphere is the unit sphere of `ℂ²`.  Around the great circle of the first coordinate there is
for every integer `m` the tubular neighbourhood `(z, w) ↦ (z, zᵐ w) / √(1 + |w|²)`.  Its exterior
consists of the points `(a, b)` with `|a| ≤ |b|`, which are the points `(q, s) / √(1 + |q|²)` with
`q` in the closed unit disc and `s` on the unit circle.

## Main results

* `Published3.UnknotExterior.slice`: the point `(q, s) / √(1 + |q|²)`.
* `Published3.UnknotExterior.isOrientedNeighbourhood`: the tubular neighbourhoods.
* `Published3.UnknotExterior.mem_exterior_iff`: their exterior.
* `Published3.UnknotExterior.not_retraction`: no continuous map of the closed disc to the plane
  without zero is the identity on the unit circle.
-/

open Metric Set Knot Knot.OpenBook

noncomputable section

namespace Published3.UnknotExterior

/-- The point `(q, s) / √(1 + |q|²)` of the 3-sphere, for a point `s` of the unit circle. -/
def slice (p : ℂ × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨pt (p.1 / (√(1 + ‖p.1‖ ^ 2) : ℝ)) (p.2 / (√(1 + ‖p.1‖ ^ 2) : ℝ)), pt_mem_sphere (by
    have h : (0 : ℝ) < 1 + ‖p.1‖ ^ 2 := by positivity
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      div_pow, Real.sq_sqrt h.le, Circle.norm_coe, ← add_div, one_pow, add_comm, div_self h.ne'])⟩

theorem sqrt_pos (q : ℂ) : (0 : ℝ) < √(1 + ‖q‖ ^ 2) := Real.sqrt_pos.2 (by positivity)

theorem coe_slice (p : ℂ × Circle) : (slice p : EuclideanSpace ℝ (Fin 4)) =
    pt (p.1 / (√(1 + ‖p.1‖ ^ 2) : ℝ)) (p.2 / (√(1 + ‖p.1‖ ^ 2) : ℝ)) := rfl

theorem continuous_slice : Continuous slice := by
  refine (continuous_pt.comp (Continuous.prodMk ?_ ?_)).subtype_mk _
  · exact continuous_fst.div (by fun_prop) fun p => by exact_mod_cast (sqrt_pos p.1).ne'
  · exact (by fun_prop : Continuous fun p : ℂ × Circle => (p.2 : ℂ)).div (by fun_prop)
      fun p => by exact_mod_cast (sqrt_pos p.1).ne'

theorem norm_z₂_slice (p : ℂ × Circle) :
    ‖z₂ (slice p : EuclideanSpace ℝ (Fin 4))‖ = (√(1 + ‖p.1‖ ^ 2))⁻¹ := by
  rw [coe_slice, z₂_pt, norm_div, Circle.norm_coe, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div]

theorem z₂_slice_ne_zero (p : ℂ × Circle) : z₂ (slice p : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [norm_z₂_slice]; exact (inv_pos.2 (sqrt_pos p.1)).ne')

/-- The coordinates of a point `(a, b)` with `b ≠ 0`: the quotients of `a` and `b` by `|b|`. -/
theorem slice_eq_iff (p : ℂ × Circle) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : slice p = x ↔
    z₁ (x : EuclideanSpace ℝ (Fin 4)) = p.1 * ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ ∧
      z₂ (x : EuclideanSpace ℝ (Fin 4)) = p.2 * ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := by
  constructor
  · rintro rfl
    rw [norm_z₂_slice, coe_slice, z₁_pt, z₂_pt, Complex.ofReal_inv]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have h := sq_add_sq_of_mem_sphere x
    set r := ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖
    have hr : 0 ≤ r := norm_nonneg _
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, mul_pow] at h
    have hr' : (√(1 + ‖p.1‖ ^ 2))⁻¹ = r := by
      rw [← Real.sqrt_inv, ← Real.sqrt_sq hr]
      congr 1
      exact (eq_inv_of_mul_eq_one_left (by linarith)).symm
    refine Subtype.ext ?_
    rw [coe_slice, ← pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)), h1, h2, ← hr', Complex.ofReal_inv]
    rfl

theorem slice_injective : Function.Injective slice := by
  intro p q h
  obtain ⟨h1, h2⟩ := (slice_eq_iff p (slice q)).1 h
  obtain ⟨h3, h4⟩ := (slice_eq_iff q (slice q)).1 rfl
  have hr : ((‖z₂ (slice q : EuclideanSpace ℝ (Fin 4))‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.2 (z₂_slice_ne_zero q)
  exact Prod.ext (mul_right_cancel₀ hr (h1.symm.trans h3))
    (Subtype.ext (mul_right_cancel₀ hr (h2.symm.trans h4)))

theorem norm_pos {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖) :
    0 < ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := by
  have h1 := sq_add_sq_of_mem_sphere x
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
  rw [← h0] at h h1
  nlinarith [norm_nonneg (z₁ (x : EuclideanSpace ℝ (Fin 4)))]

/-- The tubular neighbourhood `(z, w) ↦ (z, zᵐ w) / √(1 + |w|²)` of the great circle. -/
def tube (m : ℤ) (p : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  SphereTube.tube m 0 (Complex.arg (p.1 : ℂ), p.2)

/-- The great circle `z ↦ (z, 0)`. -/
def circle (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  SphereTube.greatCircle 0 (Complex.arg (z : ℂ))

theorem isOrientedNeighbourhood (m : ℤ) : IsOrientedNeighbourhood circle (tube m) :=
  ⟨(SphereTube.tube m).isOpenEmbedding_apply_arg, fun _ => (SphereTube.tube m).core 0 _,
    (SphereTube.tube m).preservesOrientation_apply_arg (SphereTube.preservesOrientation_tube m)⟩

/-- Together with the knot `k`, trivial knots with their standard tubular neighbourhoods. -/
theorem isOrientedNeighbourhood_cons {k : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsOrientedNeighbourhood k ν) (m : ℕ) (i : Fin (m + 1)) :
    IsOrientedNeighbourhood (Fin.cases (motive := fun _ => _) k (fun _ => circle) i)
      (Fin.cases (motive := fun _ => _) ν (fun _ => tube 0) i) := by
  refine i.cases h fun _ => isOrientedNeighbourhood 0

theorem coe_tube (m : ℤ) (z : Circle) (w : ℂ) : (tube m (z, w) : EuclideanSpace ℝ (Fin 4)) =
    pt (z / (√(1 + ‖w‖ ^ 2) : ℝ)) ((z : ℂ) ^ m * w / (√(1 + ‖w‖ ^ 2) : ℝ)) := by
  have hz : Complex.exp (Complex.arg (z : ℂ) * Complex.I) = z := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  have ht : SphereTube.twist m (Complex.arg (z : ℂ), w) = (z : ℂ) ^ m * w := by
    rw [SphereTube.twist, mul_assoc, Complex.exp_int_mul, hz]
  have hc : Real.cos (Complex.arg (z : ℂ)) = (z : ℂ).re := by
    rw [← Complex.exp_ofReal_mul_I_re, hz]
  have hs : Real.sin (Complex.arg (z : ℂ)) = (z : ℂ).im := by
    rw [← Complex.exp_ofReal_mul_I_im, hz]
  change SphereTube.tubeFun m (Complex.arg (z : ℂ), w) = _
  rw [SphereTube.tubeFun, SphereTube.rho, ht, hc, hs]
  ext i
  fin_cases i <;> simp [pt, Complex.div_ofReal_re, Complex.div_ofReal_im, -Complex.ofReal_pow,
    -Complex.ofReal_add] <;> ring

/-- On the boundary torus the coordinates are `(z, zᵐ w)`. -/
theorem tube_eq_slice (m : ℤ) (z w : Circle) : tube m (z, w) = slice (z, z ^ m * w) := by
  refine Subtype.ext ?_
  rw [coe_tube, coe_slice, Circle.norm_coe, Circle.norm_coe]
  simp

theorem mem_exterior_iff {m : ℤ} {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ neighbourhoodExterior (tube m) ↔
      ‖z₁ (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖z₂ (x : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [neighbourhoodExterior, mem_compl_iff, ← not_lt, not_iff_not]
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw : ‖w‖ < 1 := hw
    rw [coe_tube, z₁_pt, z₂_pt, norm_div, norm_div, norm_mul, norm_zpow, Circle.norm_coe, one_zpow,
      one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_lt_div_iff_of_pos_right (sqrt_pos w)).2 hw
  · intro h
    have h1 := sq_add_sq_of_mem_sphere x
    set a := z₁ (x : EuclideanSpace ℝ (Fin 4)) with ha
    set b := z₂ (x : EuclideanSpace ℝ (Fin 4)) with hb
    have hr : 0 < ‖a‖ := (norm_nonneg _).trans_lt h
    have hc : ((‖a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    let z : Circle := ⟨a / ‖a‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self hr.ne'])⟩
    have hw : ‖((z ^ (-m) : Circle) : ℂ) * (b / ‖a‖)‖ = ‖b‖ / ‖a‖ := by
      rw [norm_mul, Circle.norm_coe, one_mul, norm_div, Complex.norm_real, norm_norm]
    have hs : √(1 + ‖((z ^ (-m) : Circle) : ℂ) * (b / ‖a‖)‖ ^ 2) = ‖a‖⁻¹ := by
      rw [hw, ← Real.sqrt_sq (inv_pos.2 hr).le]
      congr 1
      field_simp
      exact h1
    refine ⟨(z, ((z ^ (-m) : Circle) : ℂ) * (b / ‖a‖)), ?_, Subtype.ext ?_⟩
    · change ‖_‖ < 1
      rw [hw]
      exact (div_lt_one hr).2 h
    · rw [coe_tube, hs, ← mul_assoc, ← Circle.coe_zpow, ← Circle.coe_mul, ← zpow_add,
        add_neg_cancel, zpow_zero, Circle.coe_one, one_mul,
        ← pt_z₁_z₂ (x : EuclideanSpace ℝ (Fin 4)), ← ha, ← hb]
      congr 1 <;> rw [Complex.ofReal_inv, div_inv_eq_mul]
      · exact div_mul_cancel₀ _ hc
      · exact div_mul_cancel₀ _ hc

/-- The coordinates `(q, s)` of a point of the exterior. -/
def coord (m : ℤ) : C(neighbourhoodExterior (tube m), ℂ × Circle) where
  toFun x := (z₁ x.1.1 / ‖z₂ x.1.1‖, ⟨z₂ x.1.1 / ‖z₂ x.1.1‖,
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm,
        div_self (norm_pos (mem_exterior_iff.1 x.2)).ne'])⟩)
  continuous_toFun := by
    have h (x : neighbourhoodExterior (tube m)) : ((‖z₂ x.1.1‖ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos (mem_exterior_iff.1 x.2)).ne'
    have h2 : Continuous fun x : neighbourhoodExterior (tube m) => z₂ x.1.1 :=
      continuous_z₂.comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous fun x : neighbourhoodExterior (tube m) => z₁ x.1.1 :=
      continuous_z₁.comp (continuous_subtype_val.comp continuous_subtype_val)
    exact (h1.div (by fun_prop) h).prodMk ((h2.div (by fun_prop) h).subtype_mk _)

theorem slice_coord {m : ℤ} (x : neighbourhoodExterior (tube m)) : slice (coord m x) = x := by
  have h : ((‖z₂ x.1.1‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos (mem_exterior_iff.1 x.2)).ne'
  exact (slice_eq_iff _ _).2 ⟨(div_mul_cancel₀ _ h).symm, (div_mul_cancel₀ _ h).symm⟩

theorem norm_coord_le {m : ℤ} (x : neighbourhoodExterior (tube m)) : ‖(coord m x).1‖ ≤ 1 := by
  have h := mem_exterior_iff.1 x.2
  change ‖z₁ x.1.1 / ‖z₂ x.1.1‖‖ ≤ 1
  rw [norm_div, Complex.norm_real, norm_norm]
  exact (div_le_one (norm_pos h)).2 h

theorem slice_mem_exterior (m : ℤ) {p : ℂ × Circle} (hp : ‖p.1‖ ≤ 1) :
    slice p ∈ neighbourhoodExterior (tube m) := by
  obtain ⟨h1, -⟩ := (slice_eq_iff p (slice p)).1 rfl
  rw [mem_exterior_iff, h1, norm_mul, Complex.norm_real, norm_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) hp

/-- No map of the closed unit disc to the plane without zero is the identity on the unit circle, up
to a factor. -/
theorem not_retraction {g : closedBall (0 : ℂ) 1 → ℂ} (hg : Continuous g) (h0 : ∀ q, g q ≠ 0)
    (h1 : ∀ q : closedBall (0 : ℂ) 1, ‖(q : ℂ)‖ = 1 → g q / ‖g q‖ = q) : False := by
  obtain ⟨q, hq, h⟩ := Complex.exists_div_norm_eq_neg_of_continuous_closedBall hg h0
  have hq' : ‖((-q : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 := by rwa [coe_neg_closedBall, norm_neg]
  rw [h1 q hq, h1 (-q) hq', coe_neg_closedBall, self_eq_neg] at h
  rw [h, norm_zero] at hq
  exact zero_ne_one hq

end Published3.UnknotExterior

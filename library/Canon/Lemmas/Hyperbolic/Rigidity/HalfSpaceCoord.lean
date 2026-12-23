/-
Hyperboloid coordinates on the upper half-space of every dimension.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelIsometry
import Canon.Lemmas.Hyperbolic.Rigidity.Centraliser

/-!
# Hyperboloid coordinates on the upper half-space model

A point `x` of the upper half-space, with `x'` its first `n` coordinates and height `t`, lies
over the vector `((|x|² - 1) / (2 t), x' / t)` of `ℝ × ℝⁿ` in the hyperboloid model; the last
coordinate of the point of the hyperboloid is `(|x|² + 1) / (2 t)`.  This makes the results on
hyperboloid coordinates available for `Hyperbolic.HalfSpaceModel`.

* `Hyperbolic.HalfSpaceModel.cosh_dist_coord`: the distance in these coordinates.
* `Hyperbolic.HalfSpaceModel.coord_surjective`: they cover the whole space.
-/

open Real
open scoped RealInnerProductSpace

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- The hyperboloid coordinates of a point of the upper half-space: the vector with coordinates
`xᵢ / t` for `i < n` and `(|x|² - 1) / (2 t)`, where `t` is the height. -/
def coord (x : HalfSpaceModel n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin n => x.1 i.castSucc / x.height)
    ((‖x.1‖ ^ 2 - 1) / (2 * x.height)))

/-- The squared norm of a point of the upper half-space in terms of its coordinates. -/
theorem norm_sq_eq_sum (x : HalfSpaceModel n) :
    ‖x.1‖ ^ 2 = (∑ i : Fin n, x.1 i.castSucc ^ 2) + x.height ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

/-- The last coordinate of the point of the hyperboloid over the coordinates of `x`. -/
theorem time_coord (x : HalfSpaceModel n) :
    HyperboloidCoord.time (coord x) = (‖x.1‖ ^ 2 + 1) / (2 * x.height) := by
  have hx : 0 < x.height := x.2
  rw [HyperboloidCoord.time, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [coord, Fin.snoc_castSucc, Fin.snoc_last, div_pow]
  rw [← Finset.sum_div]
  have h := norm_sq_eq_sum x
  field_simp
  linear_combination (-4) * h

/-- The hyperbolic cosine of the distance in hyperboloid coordinates. -/
theorem cosh_dist_coord (x y : HalfSpaceModel n) :
    cosh (dist x y) = HyperboloidCoord.time (coord x) * HyperboloidCoord.time (coord y) -
      ⟪coord x, coord y⟫ := by
  have hx : 0 < x.height := x.2
  have hy : 0 < y.height := y.2
  rw [cosh_dist, time_coord, time_coord, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [coord, Fin.snoc_castSucc, Fin.snoc_last, RCLike.inner_apply, conj_trivial,
    div_mul_div_comm]
  rw [← Finset.sum_div]
  have hs : ⟪x.1, y.1⟫ =
      (∑ i : Fin n, y.1 i.castSucc * x.1 i.castSucc) + x.height * y.height := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp [height, mul_comm]
  rw [norm_sub_sq_real]
  field_simp
  linear_combination (-4 : ℝ) * hs

/-- Every vector is the hyperboloid coordinate vector of a point of the upper half-space. -/
theorem coord_surjective : Function.Surjective (coord (n := n)) := fun v => by
  set T := HyperboloidCoord.time v with hT
  have hlast : v (Fin.last n) < T := by
    refine (le_abs_self _).trans_lt ?_
    rw [hT, HyperboloidCoord.time]
    refine (Real.lt_sqrt (abs_nonneg _)).2 ?_
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    have := Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ (Fin.last n))
    linarith
  set t := (T - v (Fin.last n))⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (sub_pos.2 hlast)
  let x : HalfSpaceModel n :=
    ⟨WithLp.toLp 2 (Fin.snoc (fun i : Fin n => v i.castSucc * t) t), by simpa using ht0⟩
  have hxh : x.height = t := by simp [height, x]
  have hxi : ∀ i : Fin n, x.1 i.castSucc = v i.castSucc * t := fun i => by simp [x]
  refine ⟨x, ?_⟩
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coord, Fin.snoc_last, norm_sq_eq_sum, hxh, hxi, mul_pow]
    rw [← Finset.sum_mul]
    have hsum : T ^ 2 = 1 + ((∑ j : Fin n, v j.castSucc ^ 2) + v (Fin.last n) ^ 2) := by
      rw [hT, HyperboloidCoord.time_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
    have ht1 : t * (T - v (Fin.last n)) = 1 := inv_mul_cancel₀ (sub_pos.2 hlast).ne'
    field_simp
    linear_combination (-(t ^ 2)) * hsum + (t * (T + v (Fin.last n)) + 1) * ht1
  · simp only [coord, Fin.snoc_castSucc, hxh, hxi]
    field_simp

/-- In dimension at least two every vector has an orthogonal unit vector. -/
theorem exists_unit_orthogonal (ξ : EuclideanSpace ℝ (Fin (n + 2))) :
    ∃ η : EuclideanSpace ℝ (Fin (n + 2)), ‖η‖ = 1 ∧ ⟪η, ξ⟫ = 0 := by
  have hfin : (ℝ ∙ ξ)ᗮ ≠ ⊥ := fun h => by
    have h1 := Submodule.finrank_add_finrank_orthogonal (K := ℝ ∙ ξ)
    rw [h, finrank_bot, finrank_euclideanSpace_fin, add_zero] at h1
    have h2 := finrank_span_le_card (R := ℝ) ({ξ} : Set (EuclideanSpace ℝ (Fin (n + 2))))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
    omega
  obtain ⟨η, hη, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfin
  refine ⟨‖η‖⁻¹ • η, norm_smul_inv_norm hne, ?_⟩
  rw [real_inner_smul_left, real_inner_comm,
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 hη, mul_zero]

end Hyperbolic.HalfSpaceModel

end

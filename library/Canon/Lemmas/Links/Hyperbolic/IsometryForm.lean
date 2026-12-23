/-
The isometries of the upper half-space model of hyperbolic space in coordinates.
-/
import Canon.Lemmas.Links.Hyperbolic.BoundaryLimit
import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# The isometries of the upper half-space model

The isometries of hyperbolic space that fix the point `∞` of its sphere at infinity are the
similarities `(a, r) ↦ (s L a + b, s r)`, and every isometry is a similarity or a similarity
followed by an inversion. The file also computes the maps that these isometries induce on the
sphere at infinity.

## Main results

* `Published.Hyperbolic.exists_eq_similarity`: an isometry that fixes `∞` is a similarity.
* `Published.Hyperbolic.exists_eq_similarity_or_trans`: the form of all isometries.
* `Published.Hyperbolic.tendsto_similarity_coe`, `tendsto_inversion_coe`: the limits at the points
  of the bounding plane.
-/

noncomputable section

open Filter Hyperbolic Topology

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The hyperbolic cosine of the distance in coordinates. -/
theorem cosh_dist_point (a b : EuclideanSpace ℝ (Fin n)) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Real.cosh (dist (point a r hr) (point b s hs)) =
      1 + (‖a - b‖ ^ 2 + (r - s) ^ 2) / (2 * r * s) := by
  rw [HalfSpaceModel.cosh_dist, height_point, height_point]
  congr 2
  exact norm_vector_sub_sq a b r s

/-- An isometry that fixes the point `∞` multiplies all heights by the same factor. -/
theorem height_apply_of_tendsto_infty (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (hg : Tendsto g (nhdsAtInfinity OnePoint.infty) (nhdsAtInfinity OnePoint.infty))
    (x : HalfSpaceModel n) :
    (g x).height = (g (point 0 1 one_pos)).height * x.height := by
  have h := exists_horoLevel_eq_mul g le_rfl hg (g x) (g (point 0 1 one_pos))
  rw [g.symm_apply_apply, g.symm_apply_apply, horoLevel_infty_point] at h
  have h1 : 0 < (g x).height := (g x).2
  have h2 : 0 < (g (point 0 1 one_pos)).height := (g (point 0 1 one_pos)).2
  have h3 : 0 < x.height := x.2
  change (g x).height⁻¹ / (g (point 0 1 one_pos)).height⁻¹ = x.height⁻¹ / 1⁻¹ at h
  field_simp at h
  linarith

/-- An isometry that fixes the point `∞` is a similarity. -/
theorem exists_eq_similarity (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (hg : Tendsto g (nhdsAtInfinity OnePoint.infty) (nhdsAtInfinity OnePoint.infty)) :
    ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b := by
  set s := (g (point 0 1 one_pos)).height
  have hs : 0 < s := (g (point 0 1 one_pos)).2
  have hh : ∀ x, (g x).height = s * x.height := height_apply_of_tendsto_infty g hg
  let φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun a => base (g (point a 1 one_pos))
  -- in coordinates the isometry moves `(a, r)` to `(b, s r)` with `|b - φ c|` given by `|a - c|`
  have hd : ∀ (x : HalfSpaceModel n) (c : EuclideanSpace ℝ (Fin n)),
      ‖base (g x) - φ c‖ ^ 2 = s ^ 2 * ‖base x - c‖ ^ 2 := fun x c => by
    have hx : 0 < x.height := x.2
    have h := congrArg Real.cosh (g.dist_eq x (point c 1 one_pos))
    rw [HalfSpaceModel.cosh_dist, HalfSpaceModel.cosh_dist, hh, hh, height_point,
      ← vector_base_height (g x), ← vector_base_height (g (point c 1 one_pos)),
      ← vector_base_height x, norm_vector_sub_sq, hh, hh, height_point] at h
    change 1 + (‖base (g x) - φ c‖ ^ 2 + _) / _ = 1 + ‖_ - vector c 1‖ ^ 2 / _ at h
    rw [norm_vector_sub_sq] at h
    field_simp at h
    linarith
  have hφ : ∀ x, base (g x) = φ (base x) := fun x => by
    have h := hd x (base x)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h))
  have hiso : Isometry fun a => s⁻¹ • φ a := Isometry.of_dist_eq fun a c => by
    have h := hd (point a 1 one_pos) c
    rw [base_point] at h
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hs), inv_mul_eq_iff_eq_mul₀ hs.ne',
      ← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _)), mul_pow]
    exact h
  have hsurj : Function.Surjective fun a => s⁻¹ • φ a := fun b => by
    obtain ⟨x, hx⟩ := g.surjective (point (s • b) 1 one_pos)
    refine ⟨base x, ?_⟩
    change s⁻¹ • φ (base x) = b
    rw [← hφ, hx, base_point, inv_smul_smul₀ hs.ne']
  let ψ : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    { Equiv.ofBijective _ ⟨hiso.injective, hsurj⟩ with isometry_toFun := hiso }
  refine ⟨s, hs, ψ.toRealLinearIsometryEquiv, φ 0, IsometryEquiv.ext fun x => ext_point ?_ ?_⟩
  · rw [hφ, base_similarity, IsometryEquiv.toRealLinearIsometryEquiv_apply]
    change φ (base x) = s • (s⁻¹ • φ (base x) - s⁻¹ • φ 0) + φ 0
    rw [← smul_sub, smul_inv_smul₀ hs.ne', sub_add_cancel]
  · rw [hh, height_similarity]

/-- The vector `(a, r)` is `0` for `a = 0` and `r = 0`. -/
theorem vector_zero_zero : vector (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [vector_last]; rfl
  · rw [vector_castSucc]; rfl

/-- The square of the length of a vector of the upper half-space in coordinates. -/
theorem norm_coe_sq (x : HalfSpaceModel n) : ‖x.1‖ ^ 2 = ‖base x‖ ^ 2 + x.height ^ 2 := by
  have h := norm_vector_sub_sq (base x) 0 x.height 0
  rwa [vector_zero_zero, vector_base_height, sub_zero, sub_zero, sub_zero] at h

/-- A similarity fixes the point `∞`. -/
theorem tendsto_similarity_infty {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    Tendsto (similarity s hs L b) (nhdsAtInfinity OnePoint.infty)
      (nhdsAtInfinity OnePoint.infty) := by
  rw [tendsto_nhdsAtInfinity_infty]
  have hn : Tendsto (fun y : HalfSpaceModel n => ‖y.1‖) (nhdsAtInfinity OnePoint.infty) atTop :=
    tendsto_nhdsAtInfinity_infty.1 tendsto_id
  refine tendsto_atTop_mono (fun y => ?_)
    (tendsto_atTop_add_const_right _ (-‖vector b 0‖) (hn.const_mul_atTop hs))
  have h : ‖(similarity s hs L b y).1 - vector b 0‖ = s * ‖y.1‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hs.le (norm_nonneg _)), mul_pow, norm_coe_sq,
      ← vector_base_height (similarity s hs L b y), norm_vector_sub_sq, base_similarity,
      height_similarity, add_sub_cancel_right, norm_smul, L.norm_map, Real.norm_eq_abs, mul_pow,
      sq_abs, sub_zero]
    ring
  have h2 := norm_sub_le (similarity s hs L b y).1 (vector b 0)
  linarith

/-- On the bounding plane a similarity is the map `a ↦ s L a + b`. -/
theorem tendsto_similarity_coe {s : ℝ} (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (a b : EuclideanSpace ℝ (Fin n)) :
    Tendsto (similarity s hs L b) (nhdsAtInfinity a)
      (nhdsAtInfinity ((s • L a + b : EuclideanSpace ℝ (Fin n)) :
        OnePoint (EuclideanSpace ℝ (Fin n)))) := by
  rw [tendsto_nhdsAtInfinity_coe]
  have hid : Tendsto (fun y : HalfSpaceModel n => y.1) (nhdsAtInfinity a) (𝓝 (vector a 0)) :=
    tendsto_nhdsAtInfinity_coe.1 tendsto_id
  rw [tendsto_iff_norm_sub_tendsto_zero] at hid ⊢
  refine ((hid.const_mul s).congr fun y => ?_).trans_eq ?_
  · rw [← sq_eq_sq₀ (mul_nonneg hs.le (norm_nonneg _)) (norm_nonneg _), mul_pow,
      ← vector_base_height (similarity s hs L b y), ← vector_base_height y, norm_vector_sub_sq,
      norm_vector_sub_sq, base_similarity, height_similarity, add_sub_add_right_eq_sub,
      ← smul_sub, ← map_sub, norm_smul, L.norm_map, Real.norm_eq_abs, mul_pow, sq_abs, sub_zero]
    ring
  · rw [mul_zero]

/-- An inversion sends the centre of its hemisphere to `∞`. -/
theorem tendsto_inversion_center (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Tendsto (inversion c R hR) (nhdsAtInfinity c) (nhdsAtInfinity OnePoint.infty) := by
  rw [tendsto_nhdsAtInfinity_infty, tendsto_norm_atTop_iff_cobounded]
  refine (EuclideanGeometry.tendsto_inversion_nhdsNE_center_cobounded hR.ne').comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsAtInfinity_coe.1 tendsto_id,
      Eventually.of_forall fun x => ne_vector_zero x c⟩)

/-- An inversion sends `∞` to the centre of its hemisphere. -/
theorem tendsto_inversion_infty (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    Tendsto (inversion c R hR) (nhdsAtInfinity OnePoint.infty) (nhdsAtInfinity c) := by
  rw [tendsto_nhdsAtInfinity_coe, tendsto_iff_dist_tendsto_zero]
  have hn : Tendsto (fun y : HalfSpaceModel n => ‖y.1‖) (nhdsAtInfinity OnePoint.infty) atTop :=
    tendsto_nhdsAtInfinity_infty.1 tendsto_id
  have hd : Tendsto (fun y : HalfSpaceModel n => dist y.1 (vector c 0))
      (nhdsAtInfinity OnePoint.infty) atTop := by
    refine tendsto_atTop_mono (fun y => ?_) (tendsto_atTop_add_const_right _ (-‖vector c 0‖) hn)
    rw [dist_eq_norm]
    linarith [norm_sub_norm_le y.1 (vector c 0)]
  refine (hd.const_div_atTop (R ^ 2)).congr fun y => ?_
  exact (EuclideanGeometry.dist_inversion_center _ _ _).symm

/-- On the bounding plane an inversion is the inversion of the plane in a sphere. -/
theorem tendsto_inversion_coe (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ c) :
    Tendsto (inversion c R hR) (nhdsAtInfinity a)
      (nhdsAtInfinity ((EuclideanGeometry.inversion c R a : EuclideanSpace ℝ (Fin n)) :
        OnePoint (EuclideanSpace ℝ (Fin n)))) := by
  rw [tendsto_nhdsAtInfinity_coe]
  have hne : vector a 0 ≠ vector c 0 := fun h => ha (by
    ext i
    rw [← vector_castSucc a 0 i, h, vector_castSucc])
  have h : EuclideanGeometry.inversion (vector c 0) R (vector a 0) =
      vector (EuclideanGeometry.inversion c R a) 0 := by
    have hd : dist (vector a 0) (vector c 0) = dist a c := by
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        norm_vector_sub_sq]
      simp
    ext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [EuclideanGeometry.inversion, vector_last]
    · simp [EuclideanGeometry.inversion, vector_castSucc, hd]
  rw [← h]
  exact Filter.Tendsto.inversion tendsto_const_nhds tendsto_const_nhds
    (tendsto_nhdsAtInfinity_coe.1 tendsto_id) hne

/-- Every isometry of the upper half-space is a similarity, or a similarity followed by the
inversion in a hemisphere of radius one. -/
theorem exists_eq_similarity_or_trans (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    ∃ (s : ℝ) (hs : 0 < s) (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
      (b : EuclideanSpace ℝ (Fin n)), g = similarity s hs L b ∨
        ∃ c, g = (similarity s hs L b).trans (inversion c 1 one_pos) := by
  obtain ⟨q, hq⟩ := exists_tendsto_nhdsAtInfinity g OnePoint.infty
  induction q using OnePoint.rec with
  | infty =>
    obtain ⟨s, hs, L, b, h⟩ := exists_eq_similarity g hq
    exact ⟨s, hs, L, b, Or.inl h⟩
  | coe c =>
    obtain ⟨s, hs, L, b, h⟩ := exists_eq_similarity (g.trans (inversion c 1 one_pos))
      ((tendsto_inversion_center c one_pos).comp hq)
    refine ⟨s, hs, L, b, Or.inr ⟨c, ?_⟩⟩
    rw [← h]
    exact IsometryEquiv.ext fun x => ((inversion c 1 one_pos).symm_apply_apply (g x)).symm

end Published.Hyperbolic

end

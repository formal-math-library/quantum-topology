/-
Charts of boundary points and the displacement of similarities of the upper half-space.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice

/-!
# Charts at boundary points and displacements

An isometry that fixes `∞` is a similarity `(v, t) ↦ (s L v + b, s t)`. Along the vertical line
over a point `v` its displacement `d` satisfies
`cosh d = 1 + (|s L v + b - v|² + (s - 1)² t²) / (2 s t²)`, so it grows towards the boundary, and
without bound unless `v` is fixed.

## Main results

* `Hyperbolic.HalfSpaceModel.exists_boundaryMap_eq_infty`,
  `Hyperbolic.HalfSpaceModel.exists_boundaryMap_pair`: charts of a point and of a pair.
* `Hyperbolic.HalfSpaceModel.exists_height_dist_eq`: below a point moved at most `e` there is a
  point on the same vertical line moved exactly `e`.
-/

open OnePoint Real

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n : ℕ}

/-- Some isometry takes a given boundary point to `∞`. -/
theorem exists_boundaryMap_eq_infty (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n, boundaryMap a ξ = ∞ := by
  induction ξ using OnePoint.rec with
  | infty => exact ⟨1, boundaryMap_one _⟩
  | coe c =>
    refine ⟨(horizTranslation (-c)).trans inversion, ?_⟩
    rw [boundaryMap_trans, boundaryMap_horizTranslation_coe, add_neg_cancel,
      boundaryMap_inversion_zero]

/-- Some isometry takes two given boundary points to `∞` and to the origin. -/
theorem exists_boundaryMap_pair {ξ η : OnePoint (EuclideanSpace ℝ (Fin n))} (h : ξ ≠ η) :
    ∃ a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n,
      boundaryMap a ξ = ∞ ∧ boundaryMap a η = ((0 : EuclideanSpace ℝ (Fin n)) : OnePoint _) := by
  obtain ⟨a, ha⟩ := exists_boundaryMap_eq_infty ξ
  obtain ⟨c, hc⟩ := OnePoint.ne_infty_iff_exists.1
    (fun he => h ((boundaryMap_bijective a).1 (ha.trans he.symm)))
  exact ⟨a.trans (horizTranslation (-c)), by rw [boundaryMap_trans, ha,
    boundaryMap_horizTranslation_infty], by rw [boundaryMap_trans, ← hc,
    boundaryMap_horizTranslation_coe, add_neg_cancel]⟩

/-- The boundary action of an isometry undoes that of its inverse. -/
theorem boundaryMap_apply_inv (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : boundaryMap a (boundaryMap a⁻¹ ξ) = ξ := by
  rw [← boundaryMap_mul, mul_inv_cancel, boundaryMap_one]

/-- The boundary action of the inverse of an isometry undoes that of the isometry. -/
theorem boundaryMap_inv_apply (a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) : boundaryMap a⁻¹ (boundaryMap a ξ) = ξ := by
  rw [← boundaryMap_mul, inv_mul_cancel, boundaryMap_one]

/-- The cusp point of an isometry is the point that it takes to `∞`. -/
theorem cuspPoint_eq_of_boundaryMap {a : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    {ξ : OnePoint (EuclideanSpace ℝ (Fin n))} (h : boundaryMap a ξ = ∞) : cuspPoint a = ξ :=
  (boundaryMap_bijective a).1 ((boundaryMap_cuspPoint a).trans h.symm)

/-- The fixed boundary points of a conjugate are the images of the fixed boundary points. -/
theorem boundaryMap_mem_fixedBoundary_conj {a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    {ξ : OnePoint (EuclideanSpace ℝ (Fin n))} (h : ξ ∈ fixedBoundary g) :
    boundaryMap a ξ ∈ fixedBoundary (a * g * a⁻¹) := by
  rw [mem_fixedBoundary, boundaryMap_mul, boundaryMap_mul, boundaryMap_inv_apply, h]

/-- The fixed boundary points of a conjugate form the image of those of the isometry. -/
theorem fixedBoundary_conj_eq_image (a g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    fixedBoundary (a * g * a⁻¹) = boundaryMap a '' fixedBoundary g := by
  refine Set.Subset.antisymm (fun ξ hξ => ⟨boundaryMap a⁻¹ ξ, ?_, boundaryMap_apply_inv a ξ⟩)
    fun _ ⟨ξ, hξ, hξ'⟩ => hξ' ▸ boundaryMap_mem_fixedBoundary_conj hξ
  have h := boundaryMap_mem_fixedBoundary_conj (a := a⁻¹) hξ
  rwa [show a⁻¹ * (a * g * a⁻¹) * a⁻¹⁻¹ = g by group] at h

/-- A similarity of `ℝⁿ` of ratio other than one has a fixed point. -/
theorem exists_smul_linearIsometryEquiv_add_eq {s : ℝ} (hs : 0 < s) (hs1 : s ≠ 1)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) : ∃ v, s • L v + b = v := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.id - s • L.toLinearEquiv.toLinearMap
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h : v = s • L v := sub_eq_zero.1 hv
    have h2 := congrArg norm h
    rw [norm_smul, L.norm_map, norm_of_nonneg hs.le] at h2
    by_contra hv0
    exact hs1 (mul_right_cancel₀ (norm_ne_zero_iff.2 hv0) (h2.symm.trans (one_mul _).symm))
  obtain ⟨v, hv⟩ := LinearMap.injective_iff_surjective.1 hinj b
  exact ⟨v, (sub_eq_iff_eq_add'.1 hv).symm⟩

/-- The displacement of a point by a similarity. -/
theorem cosh_dist_similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin n)) (t : ℝ) (ht : 0 < t) :
    cosh (dist (similarity s hs L b (mk' v t ht)) (mk' v t ht)) =
      1 + (‖s • L v + b - v‖ ^ 2 / t ^ 2 + (s - 1) ^ 2) / (2 * s) := by
  rw [cosh_dist_horiz]
  simp only [horiz_similarity, height_similarity, horiz_mk', height_mk']
  field_simp

/-- The displacement by an isometry fixing `∞` grows towards the boundary. -/
theorem dist_le_dist_of_height_le {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : boundaryMap g ∞ = ∞) (v : EuclideanSpace ℝ (Fin n)) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hrt : r ≤ t) :
    dist (g (mk' v t ht)) (mk' v t ht) ≤ dist (g (mk' v r hr)) (mk' v r hr) := by
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity_of_boundaryMap_infty hg
  refine (cosh_strictMonoOn.le_iff_le (Set.mem_Ici.2 dist_nonneg)
    (Set.mem_Ici.2 dist_nonneg)).1 ?_
  rw [cosh_dist_similarity, cosh_dist_similarity]
  gcongr

/-- If an isometry fixing `∞` but not `v` moves `(v, t)` at most `e`, then it moves some lower
point of the same vertical line exactly `e`. -/
theorem exists_height_dist_eq {g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n}
    (hg : boundaryMap g ∞ = ∞) {v : EuclideanSpace ℝ (Fin n)}
    (hv : boundaryMap g (v : OnePoint _) ≠ (v : OnePoint _)) {t e : ℝ} (ht : 0 < t) (he : 0 ≤ e)
    (hd : dist (g (mk' v t ht)) (mk' v t ht) ≤ e) :
    ∃ r, ∃ hr : 0 < r, r ≤ t ∧ dist (g (mk' v r hr)) (mk' v r hr) = e := by
  obtain ⟨s, hs, L, b, rfl⟩ := exists_eq_similarity_of_boundaryMap_infty hg
  have hw : 0 < ‖s • L v + b - v‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h => hv ?_)) 2
    rw [boundaryMap_similarity_coe, h]
  set W := ‖s • L v + b - v‖ ^ 2
  set c := (cosh e - 1) * (2 * s) - (s - 1) ^ 2 with hc
  have hde : cosh (dist (similarity s hs L b (mk' v t ht)) (mk' v t ht)) ≤ cosh e :=
    cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg he])
  rw [cosh_dist_similarity] at hde
  have h1 : W / t ^ 2 ≤ c := by
    have h2 : (W / t ^ 2 + (s - 1) ^ 2) / (2 * s) ≤ cosh e - 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  have hc0 : 0 < c := (div_pos hw (by positivity)).trans_le h1
  refine ⟨√(W / c), sqrt_pos.2 (div_pos hw hc0), ?_, ?_⟩
  · rw [← sqrt_sq ht.le]
    refine sqrt_le_sqrt ?_
    rw [div_le_iff₀ hc0]
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  · refine cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg) (Set.mem_Ici.2 he) ?_
    rw [cosh_dist_similarity, sq_sqrt (div_pos hw hc0).le, div_div_cancel₀ hw.ne', hc]
    field_simp
    ring

end Hyperbolic.HalfSpaceModel

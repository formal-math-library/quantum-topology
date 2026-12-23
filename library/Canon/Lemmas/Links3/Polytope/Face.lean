import Canon.Published3.Convex.FaceChain
import Mathlib.Analysis.Convex.Independent
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Faces of bounded polyhedra

A bounded polyhedron is cut out of an affine space by finitely many inequalities `0 ≤ s i`.  The
forms `s i` that vanish at a point cut out the least face that contains the point.  At the centre of
a face the same forms vanish as on the whole face.

## Main results

* `Published3.tight_subset_of_isExtreme`: the least face with a point.
* `Published3.polytopeCentre_mem`, `Published3.eq_zero_of_polytopeCentre`: the centre of a face.
-/

namespace Published3

open Finset

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : ι → E →ᵃ[ℝ] ℝ} {F G : Set E}
  {x y : E}

/-- Every face that contains a point contains the points of the polyhedron at which the same forms
vanish. -/
theorem tight_subset_of_isExtreme [Finite ι] {A : AffineSubspace ℝ E}
    (hG : IsExtreme ℝ {y | y ∈ A ∧ ∀ i, 0 ≤ s i y} G) (hx : x ∈ G) (hA : y ∈ A)
    (hy : ∀ i, 0 ≤ s i y) (hxy : ∀ i, s i x = 0 → s i y = 0) : y ∈ G := by
  obtain ⟨hxA, hx0⟩ := hG.1 hx
  have hline : ∀ i (t : ℝ), s i (AffineMap.lineMap y x (1 + t)) = s i x + t * (s i x - s i y) :=
    fun i t => by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring']
      ring
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∀ i, 0 ≤ s i (AffineMap.lineMap y x (1 + t)) := by
    refine Filter.eventually_all.2 fun i => ?_
    rcases (hx0 i).eq_or_lt with h | h
    · refine Filter.Eventually.of_forall fun t => ?_
      rw [hline, ← h, hxy i h.symm, sub_zero, mul_zero, add_zero]
    · have hc : Filter.Tendsto (fun t : ℝ => s i x + t * (s i x - s i y)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (s i x + 0 * (s i x - s i y))) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      rw [zero_mul, add_zero] at hc
      exact (hc.eventually (lt_mem_nhds h)).mono fun t ht => by
        rw [hline]
        exact ht.le
  obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  refine hG.2 ⟨hA, hy⟩ ⟨AffineMap.lineMap_mem _ hA hxA, ht⟩ hx ?_
  have ht1 : 0 < 1 + t := add_pos one_pos ht0
  refine ⟨t / (1 + t), 1 / (1 + t), div_pos ht0 ht1, div_pos one_pos ht1, ?_, ?_⟩
  · rw [← add_div, add_comm t, div_self ht1.ne']
  · rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
      one_div_mul_cancel ht1.ne', one_smul]
    rw [show t / (1 + t) + 1 / (1 + t) * (1 - (1 + t)) = 0 by field_simp; ring, zero_smul, zero_add]

/-- A compact convex set with finitely many vertices is their convex hull. -/
theorem convexHull_extremePoints_of_finite (hF : IsCompact F) (hFc : Convex ℝ F)
    (hV : (F.extremePoints ℝ).Finite) : convexHull ℝ (F.extremePoints ℝ) = F := by
  have h := closure_convexHull_extremePoints hF hFc
  rwa [(hV.isClosed_convexHull ℝ).closure_eq] at h

/-- The vertices of the convex hull of finitely many convexly independent points. -/
theorem extremePoints_convexHull_range {J : Type*} [Finite J] {v : J → E}
    (hv : ConvexIndependent ℝ v) :
    (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨j, rfl⟩
  by_contra hj
  have hsub : (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ v '' {j}ᶜ := fun x hx => by
    obtain ⟨k, rfl⟩ := extremePoints_convexHull_subset hx
    exact ⟨k, fun e => hj (e ▸ hx), rfl⟩
  refine hv {j}ᶜ j (convexHull_mono hsub ?_) rfl
  rw [convexHull_extremePoints_of_finite ((Set.finite_range v).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) ((Set.finite_range v).subset extremePoints_convexHull_subset)]
  exact subset_convexHull ℝ _ ⟨j, rfl⟩

/-- The centre as a convex combination of the vertices. -/
theorem polytopeCentre_eq_sum (hV : (F.extremePoints ℝ).Finite) :
    polytopeCentre F = ∑ x ∈ hV.toFinset, (hV.toFinset.card : ℝ)⁻¹ • x := by
  rw [polytopeCentre, Set.ncard_eq_toFinset_card _ hV, ← Finset.smul_sum,
    finsum_mem_eq_finite_toFinset_sum _ hV]

theorem sum_inv_card (hF : IsCompact F) (hne : F.Nonempty) (hV : (F.extremePoints ℝ).Finite) :
    ∑ _x ∈ hV.toFinset, (hV.toFinset.card : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀]
  exact Nat.cast_ne_zero.2 (Finset.card_pos.2 (hV.toFinset_nonempty.2
    (hF.extremePoints_nonempty hne))).ne'

/-- The centre of a polytope lies in it. -/
theorem polytopeCentre_mem (hF : IsCompact F) (hFc : Convex ℝ F) (hne : F.Nonempty)
    (hV : (F.extremePoints ℝ).Finite) : polytopeCentre F ∈ F := by
  rw [polytopeCentre_eq_sum hV]
  exact hFc.sum_mem (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) (sum_inv_card hF hne hV)
    fun x hx => extremePoints_subset (hV.mem_toFinset.1 hx)

/-- A form that is not negative on a polytope and vanishes at its centre vanishes on the polytope.
-/
theorem eq_zero_of_polytopeCentre (hF : IsCompact F) (hFc : Convex ℝ F) (hne : F.Nonempty)
    (hV : (F.extremePoints ℝ).Finite) {f : E →ᵃ[ℝ] ℝ} (hf : ∀ x ∈ F, 0 ≤ f x)
    (h0 : f (polytopeCentre F) = 0) (hx : x ∈ F) : f x = 0 := by
  have hcard : 0 < (hV.toFinset.card : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Finset.card_pos.2
    (hV.toFinset_nonempty.2 (hF.extremePoints_nonempty hne))))
  have hsum : f (polytopeCentre F) = ∑ v ∈ hV.toFinset, (hV.toFinset.card : ℝ)⁻¹ * f v := by
    rw [polytopeCentre_eq_sum hV, ← Finset.centerMass_eq_of_sum_1 _ _ (sum_inv_card hF hne hV),
      ← affineCombination_eq_centerMass (sum_inv_card hF hne hV),
      Finset.map_affineCombination _ _ _ (sum_inv_card hF hne hV),
      affineCombination_eq_linear_combination _ _ _ (sum_inv_card hF hne hV)]
    rfl
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
    mul_nonneg hcard.le (hf v (extremePoints_subset (hV.mem_toFinset.1 hv)))] at h0
  rw [← convexHull_extremePoints_of_finite hF hFc hV] at hx
  exact convexHull_min (fun v hv => (mul_eq_zero.1 (h0 v (hV.mem_toFinset.2 hv))).resolve_left
    hcard.ne') ((convex_singleton 0).affine_preimage f) hx

end Published3

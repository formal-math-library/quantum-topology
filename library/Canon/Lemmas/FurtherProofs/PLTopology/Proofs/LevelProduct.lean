import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.ManifoldCharts

/-!
# Polyhedra near regular levels of a piecewise-affine function

Let a function be affine on the simplices of a complex, and not constant on the simplex whose
interior contains a given point.  Translations along that simplex then carry the levels near the
point to each other, so that the polyhedron is there the product of the level and a line.

## Main results

* `PLTopology.exists_shift`: translations along a simplex.
* `PLTopology.exists_isGermIso_level`: the product structure near a regular level.
-/

open Set Filter Topology Canon Canon.Ends Geometry.SimplicialComplex

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Geometry.SimplicialComplex ℝ E}

/-- The change of an affine function along a multiple of a difference. -/
theorem affine_add_smul_sub (g : E →ᴬ[ℝ] ℝ) (y a b : E) (s : ℝ) :
    g (y + s • (b - a)) = g y + s * (g b - g a) := by
  have h := (g : E →ᵃ[ℝ] ℝ).map_vadd y (s • (b - a))
  rw [vadd_eq_add, vadd_eq_add, map_smul, ← vsub_eq_sub b a, AffineMap.linearMap_vsub, add_comm,
    add_comm _ ((g : E →ᵃ[ℝ] ℝ) y)] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- Near a point in the interior of a simplex one may move along the edges of that simplex without
leaving the open simplices, and a function which is affine on the simplices changes there at a
constant rate. -/
theorem exists_shift (hK : K.faces.Finite) {h : E → ℝ}
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᴬ[ℝ] ℝ, EqOn h g (convexHull ℝ (s : Set E))) {σ : Finset E}
    (hσ : σ ∈ K.faces) {x : E} (hx : x ∈ openFace σ) {a b : E} (ha : a ∈ σ) (hb : b ∈ σ) :
    ∃ δ > 0, ∀ᶠ y in 𝓝[K.space] x, ∀ s : ℝ, |s| ≤ δ →
      (∃ t ∈ K.faces, y ∈ openFace t ∧ y + s • (b - a) ∈ openFace t) ∧
        h (y + s • (b - a)) = h y + s * (h b - h a) := by
  classical
  have hpos : ∀ v ∈ σ, 0 < bary K v x := fun v hv ↦ (bary_pos_iff hσ hx v).2 hv
  have hxK : x ∈ K.space := openFace_subset_space hσ hx
  refine ⟨min (bary K a x) (bary K b x) / 2, half_pos (lt_min (hpos a ha) (hpos b hb)), ?_⟩
  have hev : ∀ v ∈ σ, min (bary K a x) (bary K b x) ≤ bary K v x →
      ∀ᶠ y in 𝓝[K.space] x, min (bary K a x) (bary K b x) / 2 < bary K v y := fun v hv hle ↦ by
    refine (continuousOn_bary hK v x hxK).eventually (lt_mem_nhds ?_)
    have := lt_min (hpos a ha) (hpos b hb)
    linarith
  filter_upwards [hev a ha (min_le_left _ _), hev b hb (min_le_right _ _), self_mem_nhdsWithin]
    with y hya hyb hy s hs
  have hδ : 0 < min (bary K a x) (bary K b x) := lt_min (hpos a ha) (hpos b hb)
  obtain ⟨t, ht, hyt⟩ := exists_face_mem_openFace K hy
  obtain ⟨-, -, hsum, hrep⟩ := bary_spec ht (openFace_subset_convexHull t hyt)
  have h0 : ∀ v, 0 < bary K v y ↔ v ∈ t := bary_pos_iff ht hyt
  have hat := (h0 a).1 (by linarith)
  have hbt := (h0 b).1 (by linarith)
  have hs' := abs_le.1 hs
  have hface : y + s • (b - a) ∈ openFace t := by
    refine ⟨fun v ↦ bary K v y + ((if v = b then s else 0) - if v = a then s else 0),
      fun v hv ↦ ?_, ?_, ?_⟩
    · have := (h0 v).2 hv
      dsimp only
      split_ifs with h1 h2 h2
      · simpa using this
      · subst h1; linarith
      · subst h2; linarith
      · simpa using this
    · simp [Finset.sum_add_distrib, hsum, hat, hbt]
    · simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrep, ite_smul,
        zero_smul, Finset.sum_ite_eq', hat, hbt, if_true, smul_sub]
  refine ⟨⟨t, ht, hyt, hface⟩, ?_⟩
  obtain ⟨g, hg⟩ := haff t ht
  rw [hg (openFace_subset_convexHull t hface), hg (openFace_subset_convexHull t hyt),
    hg (subset_convexHull ℝ _ hat), hg (subset_convexHull ℝ _ hbt), affine_add_smul_sub]

/-- Near a point in the interior of a simplex on which it is not constant, a function which is
affine on the simplices is the height in a product of its level with a line.  The projection to the
level preserves the open simplices. -/
theorem exists_isGermIso_level (hK : K.faces.Finite) {h : E → ℝ}
    (hh : IsPiecewiseAffineOn h K.space)
    (haff : ∀ s ∈ K.faces, ∃ g : E →ᴬ[ℝ] ℝ, EqOn h g (convexHull ℝ (s : Set E))) {σ : Finset E}
    (hσ : σ ∈ K.faces) {x : E} (hx : x ∈ openFace σ) {a b : E} (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : h a ≠ h b) :
    ∃ u : E, IsGermIso (fun y ↦ (y - (h y - h x) • u, h y - h x)) (fun p ↦ p.1 + p.2 • u) K.space x
        ({y ∈ K.space | h y = h x} ×ˢ univ) (x, 0) ∧
      ∀ᶠ y in 𝓝[K.space] x, ∃ t ∈ K.faces, y ∈ openFace t ∧ y - (h y - h x) • u ∈ openFace t := by
  have hc : h b - h a ≠ 0 := sub_ne_zero.2 hab.symm
  have hxK : x ∈ K.space := openFace_subset_space hσ hx
  obtain ⟨δ, hδ, hshift⟩ := exists_shift hK haff hσ hx ha hb
  have hshift' : ∀ᶠ y in 𝓝[K.space] x, ∀ s : ℝ, |s| < δ * |h b - h a| →
      (∃ t ∈ K.faces, y ∈ openFace t ∧ y + s • (h b - h a)⁻¹ • (b - a) ∈ openFace t) ∧
        h (y + s • (h b - h a)⁻¹ • (b - a)) = h y + s := by
    filter_upwards [hshift] with y hy s hs
    have := hy (s * (h b - h a)⁻¹) (by
      rw [abs_mul, abs_inv, ← div_eq_mul_inv]
      exact ((div_lt_iff₀ (abs_pos.2 hc)).2 hs).le)
    rwa [mul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one] at this
  have hη : 0 < δ * |h b - h a| := mul_pos hδ (abs_pos.2 hc)
  have hlim : Tendsto (fun y ↦ h y - h x) (𝓝[K.space] x) (𝓝 0) := by
    simpa using (hh.1 x hxK).tendsto.sub_const (h x)
  have hleft : ∀ᶠ y in 𝓝[K.space] x, (∃ t ∈ K.faces, y ∈ openFace t ∧
      y - (h y - h x) • (h b - h a)⁻¹ • (b - a) ∈ openFace t) ∧
        h (y - (h y - h x) • (h b - h a)⁻¹ • (b - a)) = h x := by
    filter_upwards [hshift', hlim.eventually (Metric.ball_mem_nhds 0 hη)] with y hy hyη
    have := hy (-(h y - h x)) (by rwa [abs_neg, ← Real.norm_eq_abs, ← mem_ball_zero_iff])
    rwa [neg_smul, ← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub_cancel] at this
  refine ⟨(h b - h a)⁻¹ • (b - a), ⟨hxK, by simp, exists_isPLOn ?_ hxK, ⟨univ, univ_mem, ?_⟩, ?_,
    ?_⟩, hleft.mono fun y hy ↦ hy.1⟩
  · exact (isPiecewiseAffineOn_continuousAffineMap
      ((ContinuousLinearMap.fst ℝ E ℝ - (ContinuousLinearMap.snd ℝ E ℝ).smulRight
        ((h b - h a)⁻¹ • (b - a))).toContinuousAffineMap.prod
          (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap) univ).comp
      ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) K.space).prodMk
        ((isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ -
          ContinuousAffineMap.const ℝ ℝ (h x)) univ).comp hh (mapsTo_univ _ _)))
      (mapsTo_univ _ _)
  · exact isPLOn_continuousAffineMap (ContinuousLinearMap.fst ℝ E ℝ +
      (ContinuousLinearMap.snd ℝ E ℝ).smulRight
        ((h b - h a)⁻¹ • (b - a))).toContinuousAffineMap univ
  · filter_upwards [hleft] with y hy
    obtain ⟨⟨t, ht, -, hyt⟩, hyx⟩ := hy
    exact ⟨⟨⟨openFace_subset_space ht hyt, hyx⟩, trivial⟩, sub_add_cancel _ _⟩
  · have hfst : Tendsto Prod.fst (𝓝[{y ∈ K.space | h y = h x} ×ˢ (univ : Set ℝ)] (x, 0))
        (𝓝[K.space] x) := tendsto_nhdsWithin_iff.2
      ⟨(continuous_fst.tendsto (x, (0 : ℝ))).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun p hp ↦ hp.1.1⟩
    have hsnd : Tendsto Prod.snd (𝓝[{y ∈ K.space | h y = h x} ×ˢ (univ : Set ℝ)] (x, 0)) (𝓝 0) :=
      (continuous_snd.tendsto (x, (0 : ℝ))).mono_left nhdsWithin_le_nhds
    filter_upwards [hfst.eventually hshift', hsnd.eventually (Metric.ball_mem_nhds 0 hη),
      self_mem_nhdsWithin] with p hp hpη hpN
    obtain ⟨⟨t, ht, -, h1⟩, h2⟩ := hp p.2 (by rwa [← Real.norm_eq_abs, ← mem_ball_zero_iff])
    refine ⟨openFace_subset_space ht h1, Prod.ext ?_ ?_⟩
    · simp only [h2, hpN.1.2]
      rw [add_sub_cancel_left, add_sub_cancel_right]
    · simp only [h2, hpN.1.2]
      rw [add_sub_cancel_left]

end PLTopology

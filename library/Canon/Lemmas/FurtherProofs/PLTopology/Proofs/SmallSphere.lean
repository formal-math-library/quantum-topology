import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CubeMoves
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.ManifoldCharts
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.ConeCollapse

/-!
# Links as intersections with small spheres

A polyhedron is a cone near each of its points.  In a space whose norm is piecewise affine its
intersection with a small sphere is therefore the link of the point: a sphere or a ball when the
polyhedron is a manifold there.  So a polyhedron whose product with a line is a manifold is one.

## Main results

* `PLTopology.exists_conic`: a polyhedron is a cone near its points.
* `PLTopology.exists_bijOn_inter_sphere`: small spheres as links.
* `PLTopology.isPLManifoldAt_of_prod_univ`: factors of products with a line.
-/

open Set Filter Topology Canon Canon.Ends Geometry.SimplicialComplex HandleCalculus

namespace PLTopology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact polyhedron is a cone near each point. -/
theorem exists_conic {A : Set E} (hA : IsCompactPolyhedron A) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ Ioc (0 : ℝ) 1, x + t • (y - x) ∈ A ↔ y ∈ A := by
  obtain ⟨L, hL⟩ := exists_isSignClosed hA
  have hsign : ∀ᶠ y in 𝓝 x, ∀ ℓ ∈ L, ℓ x ≠ 0 → 0 < ℓ x * ℓ y := by
    refine (Finset.eventually_all L).2 fun ℓ _ ↦ ?_
    by_cases h : ℓ x = 0
    · exact .of_forall fun _ h' ↦ absurd h h'
    · have : Tendsto (fun y ↦ ℓ x * ℓ y) (𝓝 x) (𝓝 (ℓ x * ℓ x)) :=
        (ℓ.continuous.tendsto x).const_mul _
      exact (this.eventually (lt_mem_nhds (mul_self_pos.2 h))).mono fun _ h _ ↦ h
  filter_upwards [hsign] with y hy t ht
  have hv : signVector L (x + t • (y - x)) = signVector L y := funext fun ℓ ↦ by
    have hline : ℓ.1 (x + t • (y - x)) = (1 - t) * ℓ.1 x + t * ℓ.1 y := by
      have h := (ℓ.1 : E →ᵃ[ℝ] ℝ).map_vadd x (t • (y - x))
      rw [vadd_eq_add, vadd_eq_add, map_smul, ← vsub_eq_sub y x, AffineMap.linearMap_vsub,
        add_comm] at h
      refine Eq.trans h ?_
      simp only [vsub_eq_sub, smul_eq_mul]
      show t * (ℓ.1 y - ℓ.1 x) + ℓ.1 x = _
      ring
    change SignType.sign (ℓ.1 (x + t • (y - x))) = SignType.sign (ℓ.1 y)
    rw [hline]
    rcases lt_trichotomy (ℓ.1 x) 0 with h | h | h
    · have hneg : ℓ.1 y < 0 := by have := hy ℓ.1 ℓ.2 h.ne; nlinarith
      rw [sign_neg hneg, sign_neg]
      nlinarith [mul_neg_of_pos_of_neg ht.1 hneg, mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 ht.2) h.le]
    · rw [h, mul_zero, zero_add, sign_mul, sign_pos ht.1, one_mul]
    · have hpos : 0 < ℓ.1 y := by have := hy ℓ.1 ℓ.2 h.ne'; nlinarith
      rw [sign_pos hpos, sign_pos]
      nlinarith [mul_pos ht.1 hpos, mul_nonneg (sub_nonneg.2 ht.2) h.le]
  exact ⟨fun h ↦ hL _ h _ (hv ▸ IsSignFace.refl _), fun h ↦ hL _ h _ (hv ▸ IsSignFace.refl _)⟩

/-- In a space with a piecewise-affine norm, the intersection of a polyhedron with a small sphere is
carried onto the part of the boundary of the cube in the model of the polyhedron. -/
theorem exists_bijOn_inter_sphere {m : ℕ} (hnorm : IsPiecewiseAffineOn (norm : E → ℝ) univ)
    {A P : Set E} {x : E} (hA : IsCompactPolyhedron A) (hAP : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ P)
    {R : Set (Fin (m + 1) → ℝ)} (hR : R = univ ∨ R = orthant (m + 1)) (h : SameGerm P x R 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCompactPolyhedron (P ∩ Metric.sphere x ε) ∧
      ∃ φ : E → Fin (m + 1) → ℝ,
        IsPiecewiseAffineBijOn φ (P ∩ Metric.sphere x ε) (R ∩ Metric.sphere 0 1) := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hAP.and (exists_conic hA x))
  have hxA : x ∈ A := hAP.self_of_nhds.2 h.choose_spec.choose_spec.mem
  filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
  have hsphere : P ∩ Metric.sphere x ε = A ∩ Metric.sphere x ε := by
    ext y
    refine and_congr_left fun hy ↦ ((hball y ?_).1).symm
    rw [Metric.mem_ball, Metric.mem_sphere.1 hy]
    exact hε.2
  rw [hsphere]
  have hS : IsCompactPolyhedron (A ∩ Metric.sphere x ε) := by
    have hf : IsPiecewiseAffineOn (fun y ↦ ‖y - x‖ - ε) A :=
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ -
        ContinuousAffineMap.const ℝ ℝ ε) univ).comp
        (hnorm.comp (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E -
          ContinuousAffineMap.const ℝ E x) A) (mapsTo_univ _ _)) (mapsTo_univ _ _)
    have := isCompactPolyhedron_level hA hf
    convert this using 1
    ext y
    simp [sub_eq_zero]
  refine ⟨hS, ?_⟩
  obtain ⟨T, hT, hTS⟩ := hS
  have hrad : IsRadialBase x T.space := by
    rw [hTS]
    refine ⟨fun hx ↦ hε.1.ne (by simpa using Metric.mem_sphere.1 hx.2),
      fun b hb b' hb' t ht he ↦ ?_⟩
    have h1 := mem_sphere_iff_norm.1 hb.2
    have h2 := mem_sphere_iff_norm.1 hb'.2
    rw [he, norm_smul, h1, Real.norm_of_nonneg ht.le, mul_eq_right₀ hε.1.ne'] at h2
    rwa [h2, one_smul, sub_left_inj] at he
  obtain ⟨C, hC, hCs⟩ := Shadow.exists_coneComplex hrad
  have hCf : C.faces.Finite := by
    rw [hC]
    refine hT.union (((hT.insert ∅).image (insert x)).subset ?_)
    rintro t ⟨s, hs, rfl⟩
    exact mem_image_of_mem _ (hs.symm.imp id id)
  have hxC : {x} ∈ C.faces := hC ▸ .inr ⟨∅, .inr rfl, by simp⟩
  have hxT : ∀ t ∈ T.faces, x ∉ t := fun t ht hxt ↦
    hrad.1 (T.convexHull_subset_space ht (subset_convexHull ℝ _ hxt))
  have hlink : C.link {x} = T := by
    refine Geometry.SimplicialComplex.ext (Set.ext fun t ↦ ?_)
    show (t ∈ C.faces ∧ Disjoint {x} t ∧ {x} ∪ t ∈ C.faces) ↔ t ∈ T.faces
    rw [hC, Finset.disjoint_singleton_left, ← Finset.insert_eq]
    constructor
    · rintro ⟨ht | ⟨s, -, rfl⟩, hxt, -⟩
      exacts [ht, absurd (Finset.mem_insert_self x s) hxt]
    · exact fun ht ↦ ⟨.inl ht, hxT t ht, .inr ⟨t, .inl ht, rfl⟩⟩
  have hCA : ∀ᶠ y in 𝓝 x, y ∈ C.space ↔ y ∈ A := by
    filter_upwards [Metric.ball_mem_nhds x hε.1] with y hy
    rw [hCs, hTS]
    constructor
    · rintro (rfl | ⟨⟨b, t⟩, ⟨hb, ht⟩, rfl⟩)
      · exact hxA
      · rcases ht.1.eq_or_lt with rfl | ht0
        · simpa using hxA
        · exact ((hball b (by rw [Metric.mem_ball, Metric.mem_sphere.1 hb.2]; exact hε.2)).2 t
            ⟨ht0, ht.2⟩).2 hb.1
    · intro hyA
      rcases eq_or_ne y x with rfl | hne
      · exact .inl rfl
      have hy0 : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hyε : ‖y - x‖ / ε ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hy0 hε.1, (div_le_one hε.1).2 (mem_ball_iff_norm.1 hy).le⟩
      set b := x + (ε / ‖y - x‖) • (y - x) with hb
      have hbx : dist b x = ε := by
        rw [dist_eq_norm, hb, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
          Real.norm_of_nonneg hε.1.le, div_mul_cancel₀ _ hy0.ne']
      have hyb : x + (‖y - x‖ / ε) • (b - x) = y := by
        rw [hb, add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hε.1.ne', div_self hy0.ne',
          one_smul, add_sub_cancel]
      have hbA : b ∈ A := ((hball b (by rw [Metric.mem_ball, hbx]; exact hε.2)).2 _ hyε).1
        (hyb.symm ▸ hyA)
      exact .inr ⟨(b, ‖y - x‖ / ε), ⟨⟨hbA, hbx⟩, hyε.1.le, hyε.2⟩, hyb⟩
  obtain ⟨φ, hφ⟩ := exists_link_of_sameGerm hCf hxC hR ((sameGerm_of_eventually
    (hAP.self_of_nhds.1 hxA) (((hCA.and hAP).mono fun y hy ↦ hy.1.trans hy.2))).symm.trans h)
  rw [hlink, hTS] at hφ
  exact ⟨φ, hφ⟩

/-- The part of the boundary of the cube in space or in the orthant is a manifold. -/
theorem isPLManifoldAt_inter_sphere {m : ℕ} {R : Set (Fin (m + 1) → ℝ)}
    (hR : R = univ ∨ R = orthant (m + 1)) {y : Fin (m + 1) → ℝ} (hy : y ∈ R ∩ Metric.sphere 0 1) :
    IsPLManifoldAt m (R ∩ Metric.sphere 0 1) y := by
  cases m with
  | zero =>
    refine isPLManifoldAt_zero_iff.2 ⟨hy, ?_⟩
    filter_upwards [Metric.ball_mem_nhds y one_pos] with z hz hzR
    have hnorm : ∀ z : Fin (0 + 1) → ℝ, ‖z‖ = |z 0| := fun z ↦ by
      rw [← Real.norm_eq_abs]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ by
        rw [Fin.eq_zero i]) (norm_le_pi_norm z 0)
    have h1 := mem_sphere_zero_iff_norm.1 hy.2
    have h2 := mem_sphere_zero_iff_norm.1 hzR.2
    have h3 := mem_ball_iff_norm.1 hz
    rw [hnorm] at h1 h2 h3
    refine funext fun i ↦ ?_
    rw [Fin.eq_zero i]
    rw [Pi.sub_apply] at h3
    have h3' := abs_lt.1 h3
    rcases eq_or_eq_neg_of_abs_eq h1 with h1 | h1 <;>
      rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2 <;>
        rw [h1, h2] at h3' ⊢ <;> linarith [h3'.1, h3'.2]
  | succ m =>
    have hpoly : IsCompactPolyhedron (R ∩ Metric.sphere 0 1) := by
      rcases hR with rfl | rfl
      · obtain ⟨q, hq⟩ := exists_bijOn_sphereModel (m + 1)
        rw [univ_inter, ← hq.bijOn.image_eq]
        exact GluingSpines.isCompactPolyhedron_image ⟨_, finite_properFaceComplex, rfl⟩
          hq.isPiecewiseAffineOn
      · obtain ⟨q, hq⟩ := exists_bijOn_ballModel (m + 1)
        rw [← hq.bijOn.image_eq]
        exact GluingSpines.isCompactPolyhedron_image ⟨_, finite_faceComplex, rfl⟩
          hq.isPiecewiseAffineOn
    classical
    obtain ⟨T, hT, hTs⟩ := hpoly
    rw [← hTs] at hy ⊢
    refine (isCombinatorialManifoldWithBoundary_iff hT).1
      (isCombinatorialManifoldWithBoundary_sphere_or_ball hT
        (isCombinatorialSphere_or_ball_of_bijOn hT hR (f := id)
          ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) _, ?_⟩)) y hy
    rw [hTs]
    exact bijOn_id _

/-- The norm of the product of a coordinate space with a line is piecewise affine. -/
theorem isPiecewiseAffineOn_norm_prod (n : ℕ) :
    IsPiecewiseAffineOn (norm : (Fin n → ℝ) × ℝ → ℝ) univ := by
  have h1 : IsPiecewiseAffineOn (fun p : (Fin n → ℝ) × ℝ ↦ ‖p.1‖) univ :=
    (isPiecewiseAffineOn_norm univ).comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap univ) (mapsTo_univ _ _)
  have h2 := isPiecewiseAffineOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap univ
  have h3 := isPiecewiseAffineOn_continuousAffineMap
    (-ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).toContinuousAffineMap univ
  refine (h1.max (h2.max h3)).congr fun p _ ↦ ?_
  rw [Prod.norm_def, Real.norm_eq_abs p.2, abs]
  rfl

/-- If the product of a polyhedron in a coordinate space with a line is a manifold near a point,
then the polyhedron is one of one dimension less. -/
theorem isPLManifoldAt_of_prod_univ {n m : ℕ} {A P : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hA : IsCompactPolyhedron A) (hAP : ∀ᶠ y in 𝓝 x, y ∈ A ↔ y ∈ P)
    (h : IsPLManifoldAt (m + 1) (P ×ˢ (univ : Set ℝ)) (x, 0)) : IsPLManifoldAt m P x := by
  obtain ⟨R, hR, h⟩ := h
  have hxP : x ∈ P := h.choose_spec.choose_spec.mem.1
  have hI : IsCompactPolyhedron (Icc (-1 : ℝ) 1) := by
    rw [← segment_eq_Icc (by norm_num), ← convexHull_pair]
    exact GluingSpines.isCompactPolyhedron_convexHull (by simp)
  have hAI : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), p ∈ A ×ˢ Icc (-1 : ℝ) 1 ↔ p ∈ P ×ˢ (univ : Set ℝ) := by
    filter_upwards [(continuous_fst.tendsto (x, (0 : ℝ))).eventually hAP,
      (continuous_snd.tendsto (x, (0 : ℝ))).eventually (Icc_mem_nhds neg_one_lt_zero one_pos)]
      with p hp hp'
    exact and_congr hp (iff_true_intro hp')
  obtain ⟨ε, ⟨hS, φ, hφ⟩, hε : 0 < ε⟩ :=
    ((exists_bijOn_inter_sphere (isPiecewiseAffineOn_norm_prod n) (isCompactPolyhedron_prod hA hI)
      hAI hR h).and self_mem_nhdsWithin).exists
  have hdist : ∀ y : Fin n → ℝ, ∀ s : ℝ, dist (y, s) (x, 0) = max (dist y x) |s| := fun y s ↦ by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
  have hmem : (x, ε) ∈ (P ×ˢ (univ : Set ℝ)) ∩ Metric.sphere (x, 0) ε := by
    refine ⟨⟨hxP, trivial⟩, ?_⟩
    rw [Metric.mem_sphere, hdist, dist_self, abs_of_pos hε, max_eq_right hε.le]
  refine (isPLManifoldAt_inter_sphere hR (hφ.bijOn.mapsTo hmem)).of_sameGerm
    (SameGerm.trans ⟨fun y ↦ (y, ε), Prod.fst, ?_⟩ (sameGerm_of_bijOn hS hφ hmem))
  refine .of_affine hxP rfl ⟨univ, univ_mem, ?_⟩ ⟨univ, univ_mem, ?_⟩ ?_ ?_
  · exact (isPLOn_id _).prodMk (isPLOn_const ε _)
  · exact isPLOn_of_isLinearMap (LinearMap.fst ℝ (Fin n → ℝ) ℝ).isLinear univ
  · filter_upwards [Metric.closedBall_mem_nhds x hε] with y hy hyP
    refine ⟨⟨⟨hyP, trivial⟩, ?_⟩, rfl⟩
    rw [Metric.mem_sphere, hdist, abs_of_pos hε, max_eq_right hy]
  · filter_upwards [(continuous_fst.tendsto (x, ε)).eventually (Metric.ball_mem_nhds x hε),
      (continuous_snd.tendsto (x, ε)).eventually (lt_mem_nhds hε)] with p hp hp' hpS
    refine ⟨hpS.1.1, Prod.ext rfl ?_⟩
    have := Metric.mem_sphere.1 hpS.2
    rw [← Prod.mk.eta (p := p), hdist, abs_of_pos hp'] at this
    rcases max_choice (dist p.1 x) p.2 with h | h
    · exact absurd (h.symm.trans this) (Metric.mem_ball.1 hp).ne
    · exact (h.symm.trans this).symm

end PLTopology

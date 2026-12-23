import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.PolyhedralGerms
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Cells.LocalLinks

/-!
# Combinatorial manifolds are the polyhedra with charts

A finite complex is a combinatorial manifold with boundary exactly when its polyhedron is, near
each of its points, piecewise affinely isomorphic to space or to an orthant near the origin.

## Main definitions

* `PLTopology.IsPLManifoldAt`: sets which are manifolds near a point.

## Main results

* `PLTopology.isCombinatorialManifoldWithBoundary_iff`: the criterion.
-/

open Set Filter Topology Canon Canon.Ends Geometry.SimplicialComplex HandleCalculus

namespace PLTopology

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A piecewise-affine bijection of a compact polyhedron gives isomorphisms of germs. -/
theorem sameGerm_of_bijOn [FiniteDimensional ℝ F] {P : Set E} {Q : Set F}
    (hP : IsCompactPolyhedron P) {f : E → F} (hf : IsPiecewiseAffineBijOn f P Q) {x : E}
    (hx : x ∈ P) : SameGerm P x Q (f x) := by
  obtain ⟨K, hK, rfl⟩ := hP
  obtain ⟨g, hg, hinv⟩ := exists_symm_space hK hf
  exact ⟨f, g, hx, rfl, exists_isPLOn hf.isPiecewiseAffineOn hx,
    exists_isPLOn hg.isPiecewiseAffineOn (hf.bijOn.mapsTo hx),
    eventually_nhdsWithin_of_forall fun z hz ↦ ⟨hf.bijOn.mapsTo hz, hinv.1 hz⟩,
    eventually_nhdsWithin_of_forall fun z hz ↦ ⟨hg.bijOn.mapsTo hz, hinv.2 hz⟩⟩

/-- The set `P` is a piecewise-linear manifold of dimension `m`, with boundary, near its point `x`:
it is there isomorphic to space or to the orthant at the origin. -/
def IsPLManifoldAt (m : ℕ) (P : Set E) (x : E) : Prop :=
  ∃ R : Set (Fin m → ℝ), (R = univ ∨ R = orthant m) ∧ SameGerm P x R 0

/-- Being a manifold near a point depends on the germ only. -/
theorem IsPLManifoldAt.of_sameGerm {m : ℕ} {P : Set E} {x : E} {Q : Set F} {y : F}
    (h : IsPLManifoldAt m Q y) (hPQ : SameGerm P x Q y) : IsPLManifoldAt m P x :=
  let ⟨R, hR, hQR⟩ := h
  ⟨R, hR, hPQ.trans hQR⟩

/-- A set is a manifold of dimension zero near its isolated points only. -/
theorem isPLManifoldAt_zero_iff {P : Set E} {x : E} :
    IsPLManifoldAt 0 P x ↔ x ∈ P ∧ ∀ᶠ y in 𝓝 x, y ∈ P → y = x := by
  constructor
  · rintro ⟨R, -, f, g, h⟩
    refine ⟨h.mem, (eventually_nhdsWithin_iff.1 h.left_inv).mono fun y hy hyP ↦ ?_⟩
    rw [← (hy hyP).2, Subsingleton.elim (f y) 0, h.apply_eq_right]
  · rintro ⟨hx, h⟩
    refine ⟨univ, .inl rfl, 0, fun _ ↦ x, .of_affine hx rfl ⟨univ, univ_mem, ?_⟩
      ⟨univ, univ_mem, ?_⟩ (h.mono fun y hy hyP ↦ ⟨trivial, (hy hyP).symm⟩)
      (.of_forall fun w _ ↦ ⟨hx, Subsingleton.elim _ _⟩)⟩
    · exact isPLOn_const 0 _
    · exact isPLOn_const x _

/-- Space and the orthant are manifolds near each of their points. -/
theorem isPLManifoldAt_model {m : ℕ} {R : Set (Fin m → ℝ)} (hR : R = univ ∨ R = orthant m)
    {y : Fin m → ℝ} (hy : y ∈ R) : IsPLManifoldAt m R y := by
  cases m with
  | zero => exact ⟨R, hR, Subsingleton.elim y 0 ▸ ⟨id, id, .refl hy⟩⟩
  | succ m =>
    obtain ⟨ψ, χ, hψ, hχ, hχψ, hψχ, hψy, R', hR', hgerm⟩ := exists_recentre hR hy
    have h0 : χ 0 = y := by rw [← hψy, hχψ]
    refine ⟨R', hR', ψ, χ, .of_affine hy hψy (exists_nhds_isPLOn hψ y) (exists_nhds_isPLOn hχ 0)
      ?_ ?_⟩
    · have ht : Tendsto ψ (𝓝 y) (𝓝 0) := hψy ▸ (continuousOn_univ.1 hψ.1).tendsto y
      filter_upwards [ht.eventually hgerm] with z hz hzR
      exact ⟨hz.1 (by rwa [hχψ]), hχψ z⟩
    · filter_upwards [hgerm] with w hw hwR
      exact ⟨hw.2 hwR, hψχ w⟩

/-- Space and the orthant are closed under multiplication by positive numbers. -/
theorem smul_mem_model {m : ℕ} {R : Set (Fin m → ℝ)} (hR : R = univ ∨ R = orthant m) :
    ∀ y ∈ R, ∀ t : ℝ, 0 ≤ t → t • y ∈ R := by
  rcases hR with rfl | rfl
  exacts [fun _ _ _ _ ↦ trivial, fun y hy t ht i ↦ mul_nonneg ht (hy i)]

/-- Space and the orthant are convex. -/
theorem convex_model {m : ℕ} {R : Set (Fin m → ℝ)} (hR : R = univ ∨ R = orthant m) :
    Convex ℝ R := by
  rcases hR with rfl | rfl
  exacts [convex_univ, convex_orthant _]

variable [FiniteDimensional ℝ E] [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

/-- A vertex whose link is a sphere or a ball has a chart. -/
theorem exists_sameGerm_of_link {m : ℕ} (hK : K.faces.Finite) {x : E} (hx : {x} ∈ K.faces)
    {R : Set (Fin (m + 1) → ℝ)} (hR : R = univ ∨ R = orthant (m + 1)) {φ : E → Fin (m + 1) → ℝ}
    (hφ : IsPiecewiseAffineBijOn φ (K.link {x}).space (R ∩ Metric.sphere 0 1)) :
    SameGerm K.space x R 0 := by
  have hne := inter_sphere_nonempty hR
  have hlne : (K.link {x}).space.Nonempty :=
    let ⟨b, hb⟩ := hne; let ⟨y, hy, _⟩ := hφ.bijOn.surjOn hb; ⟨y, hy⟩
  obtain ⟨Φ, hΦ, hval⟩ := exists_bijOn_coneOver (finite_link hK {x}) (isRadialBase_space_link hx)
    (isRadialBase_of_subset_sphere inter_subset_right) hφ
  rw [← space_starComplex_eq_coneOver hlne, coneOver_inter_sphere (smul_mem_model hR) hne] at hΦ
  have hΦx : Φ x = 0 := by
    obtain ⟨b, hb⟩ := hlne
    have := hval b hb 0 (by simp)
    simpa using this
  have hxS : x ∈ (starComplex K x).space := (starComplex K x).convexHull_subset_space
    (s := {x}) ⟨hx, by simpa using hx⟩ (subset_convexHull ℝ _ (by simp))
  have hstar : ∀ᶠ y in 𝓝 x, y ∈ (starComplex K x).space ↔ y ∈ K.space := by
    obtain ⟨U, hU, hxU, hUK⟩ := exists_star_nhds hK hx (openFace_singleton x ▸ mem_singleton x)
    filter_upwards [hU.mem_nhds hxU] with y hy
    refine ⟨fun h ↦ starComplex_space_subset h, fun h ↦ ?_⟩
    obtain ⟨t, ht, hxt, hyt⟩ := hUK y ⟨h, hy⟩
    exact mem_starComplex_of_bary_pos h ((bary_pos_iff ht hyt x).2
      (hxt (Finset.mem_singleton_self x)))
  have hgerm := sameGerm_of_bijOn ⟨starComplex K x, hK.subset fun _ h ↦ h.1, rfl⟩ hΦ hxS
  rw [hΦx] at hgerm
  refine (sameGerm_of_eventually hxS (hstar.mono fun _ h ↦ h.symm)).symm.trans
    (hgerm.trans (sameGerm_of_eventually ⟨?_, by simp⟩ ?_))
  · have := smul_mem_model hR hne.some hne.some_mem.1 0 le_rfl
    rwa [zero_smul] at this
  · filter_upwards [Metric.closedBall_mem_nhds (0 : Fin (m + 1) → ℝ) one_pos] with y hy
    exact ⟨fun h ↦ ⟨h, hy⟩, fun h ↦ h.1⟩

/-- The link of a vertex with a chart is a sphere or a ball. -/
theorem exists_link_of_sameGerm {m : ℕ} (hK : K.faces.Finite) {x : E} (hx : {x} ∈ K.faces)
    {R : Set (Fin (m + 1) → ℝ)} (hR : R = univ ∨ R = orthant (m + 1)) (h : SameGerm K.space x R 0) :
    ∃ φ : E → Fin (m + 1) → ℝ,
      IsPiecewiseAffineBijOn φ (K.link {x}).space (R ∩ Metric.sphere 0 1) := by
  classical
  obtain ⟨f, g, h⟩ := h
  obtain ⟨_, _, ⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩, hAK, hBR, hf⟩ :=
    h.exists_bijOn ⟨K, hK, rfl⟩ (.of_forall fun _ ↦ Iff.rfl)
  have hB0 : (0 : Fin (m + 1) → ℝ) ∈ B.space := hBR.self_of_nhds.2 h.mem_right
  obtain ⟨B', hB', hBs, h0⟩ := exists_subdivision_vertex hB hB0
  obtain ⟨q₁, hq₁⟩ := exists_link_bijOn_of_germ hA hB hK hB' hf hx
    (show {f x} ∈ B'.faces by rw [h.apply_eq]; exact h0) (hAK.mono fun _ h ↦ h.symm)
    (by rw [hBs]; exact .of_forall fun _ ↦ Iff.rfl)
  rw [h.apply_eq] at hq₁
  obtain ⟨q₂, hq₂⟩ := exists_bijOn_link_cone (convex_model hR) (smul_mem_model hR) hB' h0
    (by rw [hBs]; exact hBR)
  exact ⟨_, hq₂.comp hq₁⟩

omit [DecidableEq E] in
/-- Spheres are the complexes carried onto the boundary of the cube. -/
theorem isCombinatorialSphere_iff_bijOn {m : ℕ} {T : Geometry.SimplicialComplex ℝ E}
    (hT : T.faces.Finite) : T.IsCombinatorialSphere m ↔
      ∃ φ : E → Fin (m + 1) → ℝ, IsPiecewiseAffineBijOn φ T.space (univ ∩ Metric.sphere 0 1) := by
  obtain ⟨q, hq⟩ := exists_bijOn_sphereModel m
  rw [← univ_inter (Metric.sphere (0 : Fin (m + 1) → ℝ) 1)] at hq
  refine (isCombinatorialSphere_iff hT).trans ⟨fun ⟨f, hf⟩ ↦ ⟨q ∘ f, hq.comp hf⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  obtain ⟨p, hp, -⟩ := exists_symm_space finite_properFaceComplex hq
  exact ⟨p ∘ φ, hp.comp hφ⟩

omit [DecidableEq E] in
/-- Balls are the complexes carried onto the part of the boundary of the cube in the orthant. -/
theorem isCombinatorialBall_iff_bijOn {m : ℕ} {T : Geometry.SimplicialComplex ℝ E}
    (hT : T.faces.Finite) : T.IsCombinatorialBall m ↔ ∃ φ : E → Fin (m + 1) → ℝ,
      IsPiecewiseAffineBijOn φ T.space (orthant (m + 1) ∩ Metric.sphere 0 1) := by
  obtain ⟨q, hq⟩ := exists_bijOn_ballModel m
  refine (isCombinatorialBall_iff hT).trans ⟨fun ⟨f, hf⟩ ↦ ⟨q ∘ f, hq.comp hf⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  obtain ⟨p, hp, -⟩ := exists_symm_space finite_faceComplex hq
  exact ⟨p ∘ φ, hp.comp hφ⟩

omit [FiniteDimensional ℝ E] in
/-- The vertices of a finite complex have empty links exactly when the points of its polyhedron are
isolated. -/
theorem forall_link_eq_empty_iff (hK : K.faces.Finite) :
    (∀ v ∈ K.vertices, (K.link {v}).faces = ∅) ↔
      ∀ x ∈ K.space, ∀ᶠ y in 𝓝 x, y ∈ K.space → y = x := by
  constructor
  · intro h x hx
    have hsing : ∀ t ∈ K.faces, ∀ v ∈ t, t = {v} := fun t ht v hv ↦ by
      refine (Finset.eq_singleton_iff_unique_mem.2 ⟨hv, fun w hw ↦ ?_⟩)
      by_contra hne
      have hv' : {v} ∈ K.faces := K.down_closed ht (by simpa) (by simp)
      have hw' : {w} ∈ (K.link {v}).faces := ⟨K.down_closed ht (by simpa) (by simp),
        by simpa using Ne.symm hne, K.down_closed ht
          (Finset.union_subset (by simpa) (by simpa)) (by simp)⟩
      rw [h v hv'] at hw'
      exact hw'
    obtain ⟨s, hs, hxs⟩ := exists_face_mem_openFace K hx
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨U, hU, hxU, hUK⟩ := exists_star_nhds hK hs hxs
    filter_upwards [hU.mem_nhds hxU] with y hy hyK
    obtain ⟨t, ht, hst, hyt⟩ := hUK y ⟨hyK, hy⟩
    rw [hsing s hs v hv, openFace_singleton] at hxs
    rw [hsing t ht v (hst hv), openFace_singleton] at hyt
    exact hyt.trans hxs.symm
  · intro h v hv
    refine Set.eq_empty_of_forall_notMem fun t ht ↦ ?_
    obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces ht.1
    have hne : w ≠ v := fun e ↦ Finset.disjoint_left.1 ht.2.1 (Finset.mem_singleton_self v) (e ▸ hw)
    have hseg : ∀ ε ∈ Icc (0 : ℝ) 1, v + ε • (w - v) ∈ K.space := fun ε hε ↦
      K.convexHull_subset_space ht.2.2 ((convex_convexHull ℝ _).add_smul_sub_mem
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp [hw])) hε)
    have hlim : Tendsto (fun ε : ℝ ↦ v + ε • (w - v)) (𝓝[>] 0) (𝓝 v) := by
      have : Continuous fun ε : ℝ ↦ v + ε • (w - v) := by fun_prop
      exact (this.tendsto' 0 v (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hε, hε'⟩ := ((hlim.eventually (h v
      (K.convexHull_subset_space hv (subset_convexHull ℝ _ (by simp))))).and
        (Ioc_mem_nhdsGT one_pos)).exists
    have := hε (hseg ε ⟨hε'.1.le, hε'.2⟩)
    rw [add_eq_left, smul_eq_zero, sub_eq_zero] at this
    exact this.elim hε'.1.ne' hne

/-- A finite complex is a combinatorial manifold with boundary if and only if its polyhedron is,
near each of its points, isomorphic to space or to the orthant at the origin. -/
theorem isCombinatorialManifoldWithBoundary_iff {m : ℕ} (hK : K.faces.Finite) :
    K.IsCombinatorialManifoldWithBoundary m ↔ ∀ x ∈ K.space, IsPLManifoldAt m K.space x := by
  cases m with
  | zero =>
    refine Iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨hK, h⟩⟩ ((forall_link_eq_empty_iff hK).trans
      (forall₂_congr fun x hx ↦ ?_))
    rw [isPLManifoldAt_zero_iff, and_iff_right hx]
  | succ m =>
    refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨hK, fun x hx ↦ ?_⟩⟩
    · obtain ⟨K', hK', hKs, hx'⟩ := exists_subdivision_vertex hK hx
      rw [← hKs]
      rcases isCombinatorialSphere_or_ball_link h hK' hx'
        (by rw [hKs]; exact .of_forall fun _ ↦ Iff.rfl) with hl | hl
      · obtain ⟨φ, hφ⟩ := (isCombinatorialSphere_iff_bijOn (finite_link hK' {x})).1 hl
        exact ⟨univ, .inl rfl, exists_sameGerm_of_link hK' hx' (.inl rfl) hφ⟩
      · obtain ⟨φ, hφ⟩ := (isCombinatorialBall_iff_bijOn (finite_link hK' {x})).1 hl
        exact ⟨_, .inr rfl, exists_sameGerm_of_link hK' hx' (.inr rfl) hφ⟩
    · obtain ⟨R, hR, hg⟩ := h x (K.convexHull_subset_space hx (subset_convexHull ℝ _ (by simp)))
      obtain ⟨φ, hφ⟩ := exists_link_of_sameGerm hK hx hR hg
      exact isCombinatorialSphere_or_ball_of_bijOn (finite_link hK {x}) hR hφ

end PLTopology

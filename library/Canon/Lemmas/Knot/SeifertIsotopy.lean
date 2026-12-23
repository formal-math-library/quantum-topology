/-
The genus and fibredness of a knot are invariants of its isotopy class, in Euclidean 3-space and
in the 3-sphere, do not change under mirror images, and the genus is the same in Euclidean
3-space and in the 3-sphere.
-/
import Canon.Lemmas.Knot.SeifertInvariance
import Canon.Lemmas.Knot.SeifertSphere
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.TrefoilMirror
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# The genus and fibredness are isotopy invariants  Isotopic knots differ by a diffeomorphism of the ambient space:
in `ℝ³` by the isotopy extension theorem (`Knot.Link.IsotopicB.exists_mapDiffeo`), in the 3-sphere
by its counterpart `Knot.Link.IsotopicB.exists_mapDiffeo_sphere`.  A diffeomorphism carries Seifert
surfaces to Seifert surfaces of the same genus and fibrations to fibrations.  Hence:

* isotopic knots have the same genus (`Knot.genus_eq_of_isotopic`,
  `Knot.genus_eq_of_isotopic_sphere`), and so do knots that are equivalent as oriented or as
  unoriented knots (`Knot.genus_eq_of_unorientedEquivalent`,
  `Knot.genus_eq_of_unorientedEquivalent_sphere`);
* of two isotopic knots, one is fibred if and only if the other is
  (`Knot.isFibred_iff_of_isotopic`, `Knot.isFibred_iff_of_isotopic_sphere`), and likewise for
  equivalent knots;
* the Seifert surfaces and the fibre surfaces of two isotopic knots correspond under a
  diffeomorphism of the ambient space (`Knot.exists_diffeomorph_isSeifertSurface_iff`,
  `Knot.exists_diffeomorph_isSeifertSurface_iff_sphere`).

The mirror image of a knot of `ℝ³` is its image under a reflection, which is a diffeomorphism of
`ℝ³` and, in the 3-sphere, the restriction of a reflection of `ℝ⁴`.  Hence a knot and its mirror
image have the same genus (`Knot.genus_mirror`, `Knot.genus_mirror_toSphere`), their Seifert
surfaces correspond under the reflection (`Knot.isSeifertSurface_mirror_iff`), and one is fibred
in the 3-sphere if and only if the other is (`Knot.isFibred_mirror_toSphere_iff`).

The last section compares `ℝ³` with the 3-sphere `ℝ³ ∪ {∞}`.  A Seifert surface in the sphere of
the image `K.toSphere` of a knot `K` of `ℝ³` may pass through the point at infinity; a rotation of
the sphere that is isotopic to the identity moves it off that point, and the stereographic
projection then gives a Seifert surface in `ℝ³` of a knot isotopic to `K`.  Hence:

* a Seifert surface of `K.toSphere` that misses the pole is the image of a Seifert surface of `K`
  (`Knot.IsSeifertSurface.of_toSphere`);
* `K` has a Seifert surface in `ℝ³` as soon as `K.toSphere` has one in the sphere
  (`Knot.exists_isSeifertSurface_of_toSphere`);
* the genus of `K.toSphere` is the genus of `K` (`Knot.genus_toSphere`).
-/

open scoped Manifold ContDiff
open Metric Set

namespace Knot

/-! ### Knots in `ℝ³` -/

/-- Isotopic knots in `ℝ³` have the same genus. -/
theorem genus_eq_of_isotopic {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : genus K = genus K' := by
  obtain ⟨Φ, -, rfl⟩ := h.exists_mapDiffeo
  exact (genus_mapDiffeo K Φ).symm

/-- Of two isotopic knots in `ℝ³`, one is fibred if and only if the other is. -/
theorem isFibred_iff_of_isotopic {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') : IsFibred K ↔ IsFibred K' := by
  obtain ⟨Φ, -, rfl⟩ := h.exists_mapDiffeo
  exact (isFibred_mapDiffeo_iff K Φ).symm

/-- The Seifert surfaces and the fibre surfaces of two isotopic knots in `ℝ³` correspond under a
diffeomorphism of `ℝ³` that carries the first knot to the second. -/
theorem exists_diffeomorph_isSeifertSurface_iff {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.IsotopicB K') :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      K.mapDiffeo Φ = K' ∧
      (∀ F, IsSeifertSurface K' (Φ '' F) ↔ IsSeifertSurface K F) ∧
      ∀ F, IsFibreSurface K F → IsFibreSurface K' (Φ '' F) := by
  obtain ⟨Φ, -, rfl⟩ := h.exists_mapDiffeo
  exact ⟨Φ, rfl, fun F => isSeifertSurface_image_iff Φ le_rfl (Link.carrier_mapDiffeo K Φ),
    fun F hF => hF.image Φ le_rfl (Link.carrier_mapDiffeo K Φ)⟩

/-- Knots in `ℝ³` that are equivalent as unoriented knots (isotopic up to a reversal of the
orientation) have the same genus. -/
theorem genus_eq_of_unorientedEquivalent {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.UnorientedEquivalent K') : genus K = genus K' := by
  obtain ⟨σ, ε, h⟩ := h
  rw [← genus_eq_of_isotopic h]
  exact genus_congr (by simp)

/-- Knots in `ℝ³` that are equivalent as oriented knots have the same genus. -/
theorem genus_eq_of_equivalent {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.Equivalent K') : genus K = genus K' := by
  obtain ⟨σ, h⟩ := h
  rw [← genus_eq_of_isotopic h]
  exact genus_congr (by simp)

/-- Of two knots in `ℝ³` that are equivalent as unoriented knots, one is fibred if and only if
the other is. -/
theorem isFibred_iff_of_unorientedEquivalent {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.UnorientedEquivalent K') : IsFibred K ↔ IsFibred K' := by
  obtain ⟨σ, ε, h⟩ := h
  rw [← isFibred_iff_of_isotopic h]
  exact isFibred_congr (by simp)

/-! ### Knots in the 3-sphere -/

/-- Isotopic knots in the 3-sphere have the same genus. -/
theorem genus_eq_of_isotopic_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    genus K = genus K' := by
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  exact (genus_mapDiffeo K Φ).symm

/-- Of two isotopic knots in the 3-sphere, one is fibred if and only if the other is. -/
theorem isFibred_iff_of_isotopic_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    IsFibred K ↔ IsFibred K' := by
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  exact (isFibred_mapDiffeo_iff K Φ).symm

/-- The Seifert surfaces and the fibre surfaces of two isotopic knots in the 3-sphere correspond
under a diffeomorphism of the sphere that carries the first knot to the second. -/
theorem exists_diffeomorph_isSeifertSurface_iff_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      K.mapDiffeo Φ = K' ∧
      (∀ F, IsSeifertSurface K' (Φ '' F) ↔ IsSeifertSurface K F) ∧
      ∀ F, IsFibreSurface K F → IsFibreSurface K' (Φ '' F) := by
  obtain ⟨Φ, rfl⟩ := h.exists_mapDiffeo_sphere
  exact ⟨Φ, rfl, fun F => isSeifertSurface_image_iff Φ le_rfl (Link.carrier_mapDiffeo K Φ),
    fun F hF => hF.image Φ le_rfl (Link.carrier_mapDiffeo K Φ)⟩

/-- Knots in the 3-sphere that are equivalent as unoriented knots (isotopic up to a reversal of
the orientation) have the same genus. -/
theorem genus_eq_of_unorientedEquivalent_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.UnorientedEquivalent K') : genus K = genus K' := by
  obtain ⟨σ, ε, h⟩ := h
  rw [← genus_eq_of_isotopic_sphere h]
  exact genus_congr (by simp)

/-- Knots in the 3-sphere that are equivalent as oriented knots have the same genus. -/
theorem genus_eq_of_equivalent_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.Equivalent K') :
    genus K = genus K' := by
  obtain ⟨σ, h⟩ := h
  rw [← genus_eq_of_isotopic_sphere h]
  exact genus_congr (by simp)

/-- Of two knots in the 3-sphere that are equivalent as unoriented knots, one is fibred if and
only if the other is. -/
theorem isFibred_iff_of_unorientedEquivalent_sphere
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : K.UnorientedEquivalent K') : IsFibred K ↔ IsFibred K' := by
  obtain ⟨σ, ε, h⟩ := h
  rw [← isFibred_iff_of_isotopic_sphere h]
  exact isFibred_congr (by simp)

/-! ### Mirror images -/

/-- The image of the mirror image of a link of `ℝ³` is the image of the link under the
reflection `(x, y, z) ↦ (x, y, -z)`. -/
theorem Link.carrier_mirror {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    K.mirror.carrier = mirrorMap.toDiffeomorph '' K.carrier :=
  Link.carrier_map _ _ _ _ _

/-- A knot of `ℝ³` and its mirror image have the same genus. -/
theorem genus_mirror (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : genus K.mirror = genus K :=
  genus_eq_of_diffeomorph mirrorMap.toDiffeomorph le_rfl (Link.carrier_mirror K)

/-- The reflection `(x, y, z) ↦ (x, y, -z)` of `ℝ³` carries the Seifert surfaces of a knot onto
the Seifert surfaces of its mirror image. -/
theorem isSeifertSurface_mirror_iff {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3))} :
    IsSeifertSurface K.mirror (mirrorMap '' F) ↔ IsSeifertSurface K F :=
  isSeifertSurface_image_iff mirrorMap.toDiffeomorph le_rfl (Link.carrier_mirror K)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- In the 3-sphere, the image of the mirror image of a link of `ℝ³` is the image of the link
under the reflection `(x₀, x₁, x₂, x₃) ↦ (x₀, x₁, -x₂, x₃)`. -/
theorem Link.carrier_mirror_toSphere {n : ℕ} (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    K.mirror.toSphere.carrier =
      Manifold.sphereDiffeomorph (n := 3) reflectFour '' K.toSphere.carrier := by
  simp only [Link.toSphere, Link.mirror, Link.carrier_map, Set.image_image]
  exact Set.image_congr fun p _ => (sphereReflect_stereoInv p).symm

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- A knot of `ℝ³` and its mirror image have the same genus as knots of the 3-sphere. -/
theorem genus_mirror_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    genus K.mirror.toSphere = genus K.toSphere :=
  genus_eq_of_diffeomorph (Manifold.sphereDiffeomorph (n := 3) reflectFour) le_top
    (Link.carrier_mirror_toSphere K)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ in
/-- The mirror image of a knot of `ℝ³` is fibred in the 3-sphere if and only if the knot is. -/
theorem isFibred_mirror_toSphere_iff (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsFibred K.mirror.toSphere ↔ IsFibred K.toSphere :=
  isFibred_iff_of_diffeomorph (Manifold.sphereDiffeomorph (n := 3) reflectFour) le_top
    (Link.carrier_mirror_toSphere K)

/-! ### The genus in `ℝ³` and in the 3-sphere -/

/-- A chart `φ` of the 3-sphere, read through the inverse stereographic projection, does to the
preimage of a set `G` what `φ` does to `G`: if `φ` flattens `G` onto the model set `T`, so does
the chart `stereoChart.symm.trans φ` of `ℝ³` for the preimage of `G`. -/
theorem stereoChart_symm_trans_image
    (φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3)))
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hG : φ '' (φ.source ∩ G) = φ.target ∩ T) :
    stereoChart.symm.trans φ '' ((stereoChart.symm.trans φ).source ∩ stereoInv ⁻¹' G) =
      (stereoChart.symm.trans φ).target ∩ T := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxs, hxG⟩, rfl⟩
    have hx : stereoInv x ∈ φ.source := hxs.2
    have hy : φ (stereoInv x) ∈ φ.target ∩ T := hG ▸ mem_image_of_mem φ ⟨hx, hxG⟩
    refine ⟨⟨hy.1, ?_⟩, hy.2⟩
    change φ.symm (φ (stereoInv x)) ∈ stereoChart.source
    rw [φ.left_inv hx]
    exact stereoInv_mem_stereoChart_source x
  · rintro ⟨⟨hyt, hys⟩, hyT⟩
    have hy : y ∈ φ '' (φ.source ∩ G) := hG ▸ ⟨hyt, hyT⟩
    obtain ⟨p, ⟨hp, hpG⟩, rfl⟩ := hy
    have hps : p ∈ stereoChart.source := by
      have : φ.symm (φ p) ∈ stereoChart.source := hys
      rwa [φ.left_inv hp] at this
    have hpp : stereoInv (stereoChart p) = p := stereoChart.left_inv hps
    refine ⟨stereoChart p, ⟨⟨mem_univ _, ?_⟩, ?_⟩, ?_⟩
    · change stereoInv (stereoChart p) ∈ φ.source
      rwa [hpp]
    · change stereoInv (stereoChart p) ∈ G
      rwa [hpp]
    · change φ (stereoInv (stereoChart p)) = φ p
      rw [hpp]

/-- A chart of the smooth structure of the 3-sphere, read through the inverse stereographic
projection, is a chart of the smooth structure of `ℝ³`. -/
theorem stereoChart_symm_trans_mem_maximalAtlas
    {φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    stereoChart.symm.trans φ ∈
      IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp contMDiff_stereoInv.contMDiffOn
      fun y hy => hy.2
  · exact (contMDiffOn_of_mem_maximalAtlas stereoChart_mem_maximalAtlas).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun y hy => hy.1) fun y hy => hy.2

/-- **From the 3-sphere to `ℝ³`, surfaces.**  The preimage under the inverse stereographic
projection of a smooth surface without boundary of the 3-sphere is a smooth surface without
boundary of `ℝ³`. -/
theorem IsSurfaceAt.preimage_stereoInv {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {x : EuclideanSpace ℝ (Fin 3)} (h : IsSurfaceAt G (stereoInv x)) :
    IsSurfaceAt (stereoInv ⁻¹' G) x := by
  obtain ⟨φ, hφ, hx, hG⟩ := h
  exact ⟨stereoChart.symm.trans φ, stereoChart_symm_trans_mem_maximalAtlas hφ,
    ⟨mem_univ _, hx⟩, stereoChart_symm_trans_image φ hG⟩

/-- The preimage under the inverse stereographic projection of a smooth surface of the 3-sphere
with boundary curve `C` is a smooth surface of `ℝ³` with boundary curve the preimage of `C`. -/
theorem IsSurfaceWithEdgeAt.preimage_stereoInv
    {G C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {x : EuclideanSpace ℝ (Fin 3)}
    (h : IsSurfaceWithEdgeAt G C (stereoInv x)) :
    IsSurfaceWithEdgeAt (stereoInv ⁻¹' G) (stereoInv ⁻¹' C) x := by
  obtain ⟨φ, hφ, hx, hG, hC⟩ := h
  exact ⟨stereoChart.symm.trans φ, stereoChart_symm_trans_mem_maximalAtlas hφ,
    ⟨mem_univ _, hx⟩, stereoChart_symm_trans_image φ hG, stereoChart_symm_trans_image φ hC⟩

/-- A subset of the 3-sphere that misses the pole is homeomorphic to its preimage under the
inverse stereographic projection, so the two have the same topological type. -/
theorem isOfType_preimage_stereoInv {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hG : spherePole ∉ G) {g n p : ℕ} (h : Surface.IsOfType G g n p) :
    Surface.IsOfType ↥(stereoInv ⁻¹' G) g n p := by
  have himg : stereoInv '' (stereoInv ⁻¹' G) = G := by
    refine image_preimage_eq_of_subset fun y hy => ?_
    rw [range_stereoInv_eq_compl_pole]
    exact fun hyp => hG (hyp ▸ hy)
  exact h.of_homeomorph
    ((isOpenEmbedding_stereoInv.isEmbedding.homeomorphImage (stereoInv ⁻¹' G)).trans
      (Homeomorph.setCongr himg)).symm

/-- **From the 3-sphere to `ℝ³`.**  A Seifert surface of the knot `K.toSphere` of the 3-sphere
that misses the pole is the image of a Seifert surface of the knot `K` of `ℝ³`: its preimage
under the inverse stereographic projection. -/
theorem IsSeifertSurface.of_toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSeifertSurface K.toSphere G)
    (hG : spherePole ∉ G) : IsSeifertSurface K (stereoInv ⁻¹' G) := by
  obtain ⟨⟨g, hg⟩, h2, h3⟩ := h
  refine ⟨⟨g, isOfType_preimage_stereoInv hG hg⟩, ?_, ?_⟩
  · rintro x ⟨hxG, hxK⟩
    refine (h2 (stereoInv x) ⟨hxG, fun hK => hxK ?_⟩).preimage_stereoInv
    rw [Link.carrier_toSphere] at hK
    obtain ⟨x', hx', hxx⟩ := hK
    rwa [← stereoInv_injective hxx]
  · intro x hx
    have hC : stereoInv ⁻¹' K.toSphere.carrier = K.carrier := by
      rw [Link.carrier_toSphere, preimage_image_eq _ stereoInv_injective]
    have h' := (h3 (stereoInv x)
      (by rw [Link.carrier_toSphere]; exact mem_image_of_mem _ hx)).preimage_stereoInv
    rwa [hC] at h'

/-- A Seifert surface is not the whole ambient manifold. -/
theorem IsSeifertSurface.ne_univ {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Link (𝓡 3) M 1} {F : Set M}
    (h : IsSeifertSurface K F) : F ≠ univ := by
  rintro rfl
  obtain ⟨p, hp⟩ := carrier_nonempty K
  obtain ⟨φ, -, hpφ, hF, -⟩ := h.2.2 p hp
  rw [inter_univ, φ.image_source_eq_target] at hF
  have hopen := φ.open_target
  have hpt : φ p ∈ φ.target := φ.map_source hpφ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (φ p) hpt
  have h0 : (φ p) 0 = 0 := (hF ▸ hpt : φ p ∈ φ.target ∩ _).2.1
  set y : EuclideanSpace ℝ (Fin 3) := φ p + (ε / 2) • EuclideanSpace.single 0 1 with hy
  have hn : ‖(ε / 2) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))‖ = ε / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    simp
  have hyb : y ∈ ball (φ p) ε := by
    rw [mem_ball, dist_eq_norm, hy, add_sub_cancel_left, hn]
    exact half_lt_self hε
  have hy0 : y 0 = 0 := (hF ▸ hball hyb : y ∈ φ.target ∩ _).2.1
  have : y 0 = ε / 2 := by
    simp [hy, h0]
  rw [this] at hy0
  linarith

/-- **Moving a Seifert surface off the pole.**  Let `K` be a knot of `ℝ³` whose image in the
3-sphere has a Seifert surface of genus `g`.  Then some knot `k` of `ℝ³`, isotopic to `K`, has a
Seifert surface of genus `g` in `ℝ³`: a rotation of the sphere that is isotopic to the identity
moves a point off the surface to the pole, and the rotated surface is projected
stereographically. -/
theorem exists_isotopic_isSeifertSurface_of_toSphere
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {g : ℕ}
    (h : IsSeifertSurface K.toSphere G) (hg : Surface.IsOfType G g 1 0) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (F : Set (EuclideanSpace ℝ (Fin 3))),
      K.IsotopicB k ∧ IsSeifertSurface k F ∧ Surface.IsOfType F g 1 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨q, hq⟩ : ∃ q, q ∉ G := by
    by_contra hall
    push Not at hall
    exact h.ne_univ (eq_univ_of_forall hall)
  obtain ⟨B, hB, hiso⟩ := Link.exists_isometry_pole_forall_isotopic
    (q : EuclideanSpace ℝ (Fin 4)) (by simp)
  have hBq : (B.symm (q : EuclideanSpace ℝ (Fin 4))) = EuclideanSpace.single 3 1 := by
    rw [← hB, LinearIsometryEquiv.symm_apply_apply]
  -- the rotated knot
  set L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 := K.toSphere.rotate B.symm
    with hL
  obtain ⟨K', hK', hK'iso⟩ := hiso 1 L
  have hK'eq : K' = K.toSphere := by
    refine Link.ext fun i t => Subtype.ext ?_
    rw [hK', hL, Link.coe_rotate_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [hK'eq] at hK'iso
  have hLpole : ∀ i t, L i t ≠ spherePole := by
    intro i t hpole
    have h1 : (B.symm (K.toSphere i t : EuclideanSpace ℝ (Fin 4))) = EuclideanSpace.single 3 1 := by
      rw [← Link.coe_rotate_apply, ← hL, hpole]
      rfl
    have h2 : (K.toSphere i t : EuclideanSpace ℝ (Fin 4)) = q := by
      rw [← B.symm.injective.eq_iff, h1, hBq]
    have h3 : K.toSphere i t ∈ G := h.carrier_subset (mem_iUnion.2 ⟨i, mem_range_self t⟩)
    rw [Subtype.ext h2] at h3
    exact hq h3
  -- the rotated knot comes from a knot of `ℝ³`
  obtain ⟨k, hk⟩ : ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.toSphere = L := by
    have hισ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, x ≠ spherePole →
        stereoInv (stereoProj x) = x := fun _ hx => stereoInv_stereoProj_of_ne_spherePole hx
    have hσinj : Set.InjOn (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => stereoProj y)
        {spherePole}ᶜ := fun x hx y hy hxy => by
      rw [← hισ x hx, ← hισ y hy]
      exact congrArg stereoInv hxy
    have hσd := Link.injective_mfderiv_of_rightInverse (n := 3) contMDiff_stereoInv
      contMDiffOn_stereoProj_coe hισ
    obtain ⟨Kf, -, hKf⟩ := Link.exists_isSmoothFamily_comp (n := 3)
      contMDiffOn_stereoProj_coe hσinj hσd (Link.isSmoothFamily_const L) (fun _ => hLpole)
    refine ⟨Kf 0, Link.ext fun i t => ?_⟩
    rw [Link.toSphere_apply, hKf, hισ _ (hLpole i t)]
  -- the rotated surface
  set Φ := Manifold.sphereDiffeomorph (n := 3) B.symm with hΦ
  have hcar : L.carrier = Φ '' K.toSphere.carrier :=
    Link.carrier_map _ _ _ _ _
  have hLG : IsSeifertSurface L (Φ '' G) := h.image Φ (by simp) hcar
  have hpole : spherePole ∉ Φ '' G := by
    rintro ⟨x, hx, hxp⟩
    have h1 : (B.symm (x : EuclideanSpace ℝ (Fin 4))) = EuclideanSpace.single 3 1 := by
      rw [← Manifold.coe_sphereDiffeomorph (n := 3), ← hΦ, hxp]
      rfl
    have h2 : (x : EuclideanSpace ℝ (Fin 4)) = q := by
      rw [← B.symm.injective.eq_iff, h1, hBq]
    rw [Subtype.ext h2] at hx
    exact hq hx
  rw [← hk] at hLG hK'iso
  exact ⟨k, stereoInv ⁻¹' (Φ '' G), Link.isotopic_of_isotopic_toSphere hK'iso,
    hLG.of_toSphere hpole,
    isOfType_preimage_stereoInv hpole (hg.of_homeomorph (Φ.toHomeomorph.image G))⟩

/-- A knot of `ℝ³` whose image in the 3-sphere has a Seifert surface has a Seifert surface in
`ℝ³`. -/
theorem exists_isSeifertSurface_of_toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSeifertSurface K.toSphere G) :
    ∃ F : Set (EuclideanSpace ℝ (Fin 3)), IsSeifertSurface K F := by
  obtain ⟨g, hg⟩ := h.1
  obtain ⟨k, F, hiso, hF, -⟩ := exists_isotopic_isSeifertSurface_of_toSphere h hg
  obtain ⟨Φ, -, hΦ, -⟩ := exists_diffeomorph_isSeifertSurface_iff hiso.symm
  exact ⟨Φ '' F, (hΦ F).2 hF⟩

/-- The genus of a knot of `ℝ³` is at most the genus of its image in the 3-sphere, when the
image has a Seifert surface. -/
theorem genus_le_genus_toSphere {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {G : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsSeifertSurface K.toSphere G) :
    genus K ≤ genus K.toSphere := by
  obtain ⟨G', hG', hg⟩ := exists_isSeifertSurface_genus h
  obtain ⟨k, F, hiso, hF, hFg⟩ := exists_isotopic_isSeifertSurface_of_toSphere hG' hg
  rw [genus_eq_of_isotopic hiso]
  exact genus_le hF hFg

/-- **The genus is the same in `ℝ³` and in the 3-sphere.**  The genus of a knot of `ℝ³` equals
the genus of its image in the 3-sphere `ℝ³ ∪ {∞}` under the inverse stereographic projection. -/
theorem genus_toSphere (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    genus K.toSphere = genus K := by
  by_cases hex : ∃ F : Set (EuclideanSpace ℝ (Fin 3)), IsSeifertSurface K F
  · obtain ⟨F, hF⟩ := hex
    exact le_antisymm (genus_toSphere_le hF) (genus_le_genus_toSphere hF.toSphere)
  · rw [genus_eq_zero_of_forall_not fun F hF => hex ⟨F, hF⟩,
      genus_eq_zero_of_forall_not fun G hG => hex (exists_isSeifertSurface_of_toSphere hG)]

end Knot

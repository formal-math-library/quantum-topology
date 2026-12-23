import Canon.Bridge.Proofs.Knot.Genus
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.SeifertLevelSet
import Canon.Lemmas.Knot.SpanCompression
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.UnitNormalEdge
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Window.Straight
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Exterior
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior

/-!
# Spanning maps and Seifert surfaces

The proofs on sutured manifolds take a Seifert surface of a knot as a map of the complement of the
knot to the circle, with a tube about the knot in which the map is the direction in the normal disc,
and one as a regular value: `Canon.Sutured.SpanningMap`.  The page of such a map is its fibre over
one together with the knot.  The official `Knot.IsSeifertSurface` is a property of subsets of the
3-sphere.

## Main results

* `Published2.Links.SpanningMap.isSeifertSurface_iff`: for every knot, the official Seifert surfaces
  are the connected pages.  A page may have closed components besides, and then it is no Seifert
  surface.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.SpanningMap

open Canon Canon.Sutured

attribute [local instance] finrank_real_complex_fact'

/-- The fibre over one of a spanning map of a knot, together with the knot. -/
def page {K : Canon.Knot} (S : SpanningMap K) : Set SphereThree :=
  K.1.sphereImage ∪ {x | x ∉ K.1.sphereImage ∧ S.angle x = 1}

section Charts

variable {K : Canon.Knot} (S : SpanningMap K)

/-- The page is closed. -/
theorem isClosed_page : IsClosed (page S) := by
  have hK := Link.isClosed_sphereImage K.1
  have h : IsOpen (K.1.sphereImageᶜ ∩ S.angle ⁻¹' {1}ᶜ) :=
    S.contMDiffOn.continuousOn.isOpen_inter_preimage hK.isOpen_compl isOpen_compl_singleton
  rw [← isOpen_compl_iff]
  convert h using 1
  ext x
  simp only [page, mem_compl_iff, mem_union, mem_ofPred_eq, mem_inter_iff, mem_preimage,
    mem_singleton_iff]
  tauto

/-- Off the knot the page is a smooth surface. -/
theorem isSurfaceAt_page {p : SphereThree} (hp : p ∈ page S \ K.1.sphereImage) :
    Knot.IsSurfaceAt (page S) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : S.angle p = 1 := (hp.1.resolve_left hp.2).2
  refine Knot.isSurfaceAt_of_levelSet (U := K.1.sphereImageᶜ ∩ S.angle ⁻¹' {w | 0 < w.re})
    (f := fun x => (S.angle x).im)
    (S.contMDiffOn.continuousOn.isOpen_inter_preimage
      (Link.isClosed_sphereImage K.1).isOpen_compl
      (isOpen_lt continuous_const Complex.continuous_re)) ⟨hp.2, by simp [h1]⟩
    ((Complex.imCLM.contMDiff (n := ∞)).comp_contMDiffOn (S.contMDiffOn.mono inter_subset_left))
    (S.regular p hp.2 h1) ?_
  ext x
  refine ⟨fun ⟨h, hx⟩ => ⟨?_, hx⟩, fun ⟨h, hx⟩ => ⟨Or.inr ⟨hx.1, ?_⟩, hx⟩⟩
  · simp [(h.resolve_left hx.1).2]
  · have hn := S.norm_eq_one x hx.1
    have hre : 0 < (S.angle x).re := hx.2
    have him : (S.angle x).im = 0 := h
    have h2 : S.angle x = ((S.angle x).re : ℂ) := Complex.ext rfl (by simp [him])
    rw [h2, Complex.norm_real, Real.norm_of_nonneg hre.le] at hn
    rw [h2, hn, Complex.ofReal_one]

/-- In the tube the page consists of the points over the half-line of non-negative numbers. -/
theorem tube_mem_page_iff {z : Circle} {w : ℂ} : S.tube (z, w) ∈ page S ↔ w.im = 0 ∧ 0 ≤ w.re := by
  simp only [page, mem_union, mem_ofPred_eq, S.tube_mem_iff]
  by_cases hw : w = 0
  · simp [hw]
  have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  simp only [hw, false_or, not_false_eq_true, true_and, S.angle_tube z w hw, div_eq_one_iff_eq hn]
  constructor
  · intro h
    rw [h]
    simp
  · rintro ⟨h1, h2⟩
    have h3 : w = (w.re : ℂ) := Complex.ext rfl (by simp [h1])
    rw [h3, Complex.norm_real, Real.norm_of_nonneg h2]

/-- Near the knot the page is a smooth surface with boundary the knot. -/
theorem isSurfaceWithEdgeAt_page {p : SphereThree} (hp : p ∈ K.1.sphereImage) :
    Knot.IsSurfaceWithEdgeAt (page S) K.1.sphereImage p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← S.coreCircle_tube] at hp
  obtain ⟨z, rfl⟩ := hp
  set c : SphereThree → ℂ := fun x => (invFun S.tube x).2 with hc
  have hinv : ∀ q, invFun S.tube (S.tube q) = q := leftInverse_invFun S.isOpenEmbedding.injective
  have hcs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ c (range S.tube) := fun x hx =>
    (PropertyR.contMDiffOn_invFun_range S.isLocalDiffeomorph S.isOpenEmbedding.injective x hx).snd
  have hmem : S.tube (z, 0) ∈ range S.tube := ⟨_, rfl⟩
  have hnhd : range S.tube ∈ 𝓝 (S.tube (z, 0)) := S.isOpenEmbedding.isOpen_range.mem_nhds hmem
  -- differentials along the normal disc
  have hj : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z, v)) 0 :=
    (S.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp) _).comp (0 : ℂ)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hd : ∀ (ℓ : ℂ →L[ℝ] ℝ) (v : ℂ),
      mfderiv (𝓡 3) 𝓘(ℝ) (fun x => ℓ (c x)) (S.tube (z, 0))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z, v)) 0 v) = ℓ v := fun ℓ v => by
    have hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun x => ℓ (c x)) (S.tube (z, 0)) :=
      ((ℓ.contMDiff (n := ∞)).contMDiffAt.comp _ (hcs.contMDiffAt hnhd)).mdifferentiableAt (by simp)
    have h := mfderiv_comp (0 : ℂ) hg hj
    rw [show (fun x => ℓ (c x)) ∘ (fun v : ℂ => S.tube (z, v)) = ℓ from
      funext fun v => by simp [hc, hinv], ℓ.hasMFDerivAt.mfderiv] at h
    exact (DFunLike.congr_fun h v).symm
  have hpage : ∀ x ∈ range S.tube, (x ∈ page S ↔ (c x).im = 0 ∧ 0 ≤ (c x).re) := by
    rintro _ ⟨⟨t, w⟩, rfl⟩
    rw [tube_mem_page_iff]
    simp only [hc, hinv]
  have hknot : ∀ x ∈ range S.tube, (x ∈ K.1.sphereImage ↔ (c x).im = 0 ∧ (c x).re = 0) := by
    rintro _ ⟨⟨t, w⟩, rfl⟩
    rw [S.tube_mem_iff]
    simp only [hc, hinv]
    exact ⟨fun h => by simp [h], fun h => Complex.ext h.2 h.1⟩
  refine Knot.isSurfaceWithEdgeAt_of_levelSet (U := range S.tube) S.isOpenEmbedding.isOpen_range
    hmem (f := fun x => Complex.imCLM (c x)) (h := fun x => Complex.reCLM (c x))
    ((Complex.imCLM.contMDiff (n := ∞)).comp_contMDiffOn hcs)
    ((Complex.reCLM.contMDiff (n := ∞)).comp_contMDiffOn hcs)
    (v := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z, v)) 0 Complex.I)
    (w := mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun v : ℂ => S.tube (z, v)) 0 (1 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ne_of_eq_of_ne (hd Complex.imCLM Complex.I) (one_ne_zero (α := ℝ))
  · exact hd Complex.imCLM 1
  · exact ne_of_eq_of_ne (hd Complex.reCLM 1) (one_ne_zero (α := ℝ))
  · ext x
    exact ⟨fun h => ⟨(hpage x h.2).1 h.1, h.2⟩, fun h => ⟨(hpage x h.2).2 h.1, h.2⟩⟩
  · ext x
    exact ⟨fun h => ⟨(hknot x h.2).1 h.1, h.2⟩, fun h => ⟨(hknot x h.2).2 h.1, h.2⟩⟩

/-- A spanning map moved by a diffeomorphism that keeps the knot has the page moved by it. -/
theorem page_transport (D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hD : IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D)
    (hK : D '' K.1.sphereImage = K.1.sphereImage) :
    page (S.transport D hD hK) = D '' page S := by
  have h : ∀ x, D x ∈ K.1.sphereImage ↔ x ∈ K.1.sphereImage := fun x => by
    conv_lhs => rw [← hK]
    exact D.injective.mem_set_image
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, D x = y := ⟨D.symm y, D.apply_symm_apply y⟩
  rw [(show Injective D from D.injective).mem_set_image]
  simp only [page, mem_union, mem_ofPred_eq, h]
  rw [show (S.transport D hD hK).angle (D x) = S.angle x from
    congrArg S.angle (D.symm_apply_apply x)]

/-- The page of the spanning map that a Seifert surface of space gives is that surface. -/
theorem page_eq_image {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
    {E : Piece SphereThree} {φ : SphereThree → ℂ} (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) : page S = toSphereThree '' F.carrier := by
  ext x
  by_cases hx : x ∈ E.side
  · have hxK : x ∉ K.1.sphereImage := fun h => by
      rw [hX.side_eq] at hx
      rw [← hX.isSeifertFramedTube.1.range_core] at h
      obtain ⟨z, rfl⟩ := h
      exact hx ⟨(z, 0), ⟨mem_univ _, mem_ball_self one_pos⟩, rfl⟩
    have h1 : x ∈ page S ↔ x ∈ E.sheet φ := by
      simp only [page, mem_union, mem_ofPred_eq, hxK, false_or, not_false_eq_true, true_and,
        hA x hx]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    rw [h1, hX.sheet_eq]
    refine ⟨fun h => image_mono sdiff_subset h, ?_⟩
    rintro ⟨y, hy, rfl⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rintro ⟨p, hp, rfl⟩
    rw [hX.side_eq] at hx
    exact hx ⟨p, hp, rfl⟩
  · rw [hX.side_eq, notMem_compl_iff] at hx
    obtain ⟨⟨z, v⟩, ⟨-, hv⟩, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hv
    obtain ⟨w, rfl⟩ := exists_squeeze_two (v := v) (by linarith)
    rw [comp_apply, toSphereThree_injective.mem_set_image, hX.mem_carrier_iff, ← hS,
      tube_mem_page_iff]
    have hpos : (0 : ℝ) < 2 * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    rw [show BorromeanTubes.squeeze 2 w = (2 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) • w by
      rw [BorromeanTubes.squeeze, OpenPartialHomeomorph.univUnitBall_apply, smul_smul]]
    simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul, mul_eq_zero, hpos.ne', false_or,
      mul_nonneg_iff_of_pos_left hpos]

end Charts

/-- Some orientation preserving diffeomorphism of the sphere keeps a knot pointwise and moves a
given point off the knot to the pole. -/
theorem exists_diffeomorph_apply_eq_pole (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {q : SphereThree} (hq : q ∉ K.toSphere.carrier) :
    ∃ D : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
        (∀ x ∈ K.toSphere.carrier, D x = x) ∧ D q = Knot.spherePole := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : IsPathConnected K.toSphere.carrierᶜ := by
    rw [K.carrier_toSphere]
    exact Knot.isPathConnected_compl_image_stereoInv (isCompact_iUnion fun i =>
      (K.periodic i).compact_of_continuous Real.two_pi_pos.ne' (K.contMDiff i).continuous)
      K.isPathConnected_carrier_compl
  have hp : Knot.spherePole ∈ K.toSphere.carrierᶜ := fun h =>
    K.apply_three_ne_one_of_mem_carrier_toSphere h (by simp [Knot.spherePole])
  obtain ⟨g, hg, hgq⟩ := exists_isIsotopicToIdIn_apply_eq (n := 3)
    K.toSphere.isClosed_carrier.isOpen_compl hc.isConnected.isPreconnected hq hp
  obtain ⟨D, rfl⟩ := hg.exists_diffeomorph
  have hx : K.toSphere 0 0 ∈ K.toSphere.carrier := K.toSphere.apply_mem_carrier 0 0
  obtain ⟨U, hU, hUo, hxU⟩ :=
    _root_.eventually_nhds_iff.1 (hg.eventually_eq_self (not_not.2 hx))
  exact ⟨D, GordonLuecke.isOrientationPreserving_of_eqOn_id hUo ⟨_, hxU⟩ hU,
    fun x hx => hg.apply_of_notMem (not_not.2 hx), hgq⟩

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A connected page that misses the pole is a surface with one boundary circle. -/
theorem exists_isOfType_page_of_notMem (S : SpanningMap K.toPeriodOneKnot)
    (hS : IsConnected (page S)) (hp : Knot.spherePole ∉ page S) :
    ∃ g, Surface.IsOfType (page S) g 1 0 := by
  have hKS : K.toPeriodOneKnot.1.sphereImage = K.toSphere.carrier := K.sphereImage_toPeriodOne
  have hsub : page S ⊆ range Knot.stereoInv := fun y hy => by
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact fun h => hp (h ▸ hy)
  have hKK : Knot.stereoInv ⁻¹' K.toPeriodOneKnot.1.sphereImage = K.carrier := by
    rw [hKS, K.carrier_toSphere, preimage_image_eq _ Knot.stereoInv_injective]
  have hmem : ∀ y, Knot.stereoInv y ∈ K.toPeriodOneKnot.1.sphereImage ↔ y ∈ K.carrier :=
    fun y => by rw [← hKK, mem_preimage]
  have hint : ∀ y ∈ Knot.stereoInv ⁻¹' page S \ K.carrier,
      Knot.IsSurfaceAt (Knot.stereoInv ⁻¹' page S) y := fun y hy =>
    (isSurfaceAt_page S ⟨hy.1, fun h => hy.2 ((hmem y).1 h)⟩).preimage_stereoInv
  have hedge : ∀ y ∈ K.carrier,
      Knot.IsSurfaceWithEdgeAt (Knot.stereoInv ⁻¹' page S) K.carrier y := fun y hy =>
    hKK ▸ (isSurfaceWithEdgeAt_page S ((hmem y).2 hy)).preimage_stereoInv
  -- the normals off the knot
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => (S.angle (Knot.stereoInv y)).im with hf
  have hV : IsOpen K.carrierᶜ := K.isClosed_carrier.isOpen_compl
  have hfs : ContDiffOn ℝ ∞ f K.carrierᶜ := contMDiffOn_iff_contDiffOn.1
    ((Complex.imCLM.contMDiff (n := ∞)).comp_contMDiffOn (S.contMDiffOn.comp
      Knot.contMDiff_stereoInv.contMDiffOn fun y hy h => hy ((hmem y).1 h)))
  have hone : ∀ y ∈ Knot.stereoInv ⁻¹' page S \ K.carrier, S.angle (Knot.stereoInv y) = 1 :=
    fun y hy => (hy.1.resolve_left fun h => hy.2 ((hmem y).1 h)).2
  have hd : ∀ y ∈ Knot.stereoInv ⁻¹' page S \ K.carrier, fderiv ℝ f y ≠ 0 := fun y hy h0 => by
    have hy' : Knot.stereoInv y ∉ K.toPeriodOneKnot.1.sphereImage := fun h => hy.2 ((hmem y).1 h)
    refine S.regular _ hy' (hone y hy) (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨u, rfl⟩ := (Knot.mfderiv_stereoInv_bijective y).2 v
    have h := mfderiv_comp y (g := fun p => (S.angle p).im) (f := Knot.stereoInv)
      (((Complex.imCLM.contMDiff (n := ∞)).contMDiffAt.comp _
        (S.contMDiffAt_angle hy')).mdifferentiableAt (by simp))
      (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    rw [show (fun p => (S.angle p).im) ∘ Knot.stereoInv = f from rfl, mfderiv_eq_fderiv, h0] at h
    exact (DFunLike.congr_fun h u).symm
  obtain ⟨ν, hν⟩ := Knot.exists_isUnitNormal_of_diff hint hedge
    (ν := fun q => ‖gradient f q‖⁻¹ • gradient f q)
    ⟨fun y hy => (Knot.continuousAt_inv_norm_smul_gradient hV hfs hy.2
        (hd y hy)).continuousWithinAt,
      fun y hy => Knot.norm_inv_norm_smul_gradient (hd y hy),
      fun γ w hγ hw => Knot.inner_inv_norm_smul_gradient_eq_zero hV
        (fun q hq _ => by simp [hf, hone q hq]) hγ (hγ 0 le_rfl).2
        ((hfs.contDiffAt (hV.mem_nhds (hγ 0 le_rfl).2)).differentiableAt (by simp)) hw⟩
  have hspan : Knot.IsOrientedSpan K (Knot.stereoInv ⁻¹' page S) ν :=
    { isCompact := Knot.isOpenEmbedding_stereoInv.isEmbedding.isInducing.isCompact_preimage'
        (isClosed_page S).isCompact hsub
      isConnected := by
        refine ⟨hS.nonempty.preimage' hsub, ?_⟩
        rw [← Knot.isOpenEmbedding_stereoInv.isEmbedding.isInducing.isPreconnected_image,
          image_preimage_eq_of_subset hsub]
        exact hS.isPreconnected
      isSurfaceAt := hint
      isSurfaceWithEdgeAt := hedge
      continuousOn := hν.continuousOn
      norm_eq_one := hν.norm_eq_one
      inner_eq_zero := hν.inner_eq_zero }
  obtain ⟨g, hg⟩ := hspan.exists_isOfType_link
  have := Knot.isOfType_stereoInv_image hg
  rw [image_preimage_eq_of_subset hsub] at this
  exact ⟨g, this⟩

/-- A connected page of a spanning map is a Seifert surface. -/
theorem isSeifertSurface_page (S : SpanningMap K.toPeriodOneKnot) (hS : IsConnected (page S)) :
    Knot.IsSeifertSurface K.toSphere (page S) := by
  have hKS : K.toPeriodOneKnot.1.sphereImage = K.toSphere.carrier := K.sphereImage_toPeriodOne
  refine ⟨?_, hKS ▸ fun p => isSurfaceAt_page S, hKS ▸ fun p => isSurfaceWithEdgeAt_page S⟩
  have hq : S.tube (1, -1) ∉ page S := by
    rw [tube_mem_page_iff]
    norm_num
  obtain ⟨D, hD, hfix, hDq⟩ := exists_diffeomorph_apply_eq_pole K (q := S.tube (1, -1))
    fun h => hq (.inl (hKS ▸ h))
  have hDK : D '' K.toPeriodOneKnot.1.sphereImage = K.toPeriodOneKnot.1.sphereImage := by
    rw [hKS, image_congr hfix, image_id']
  have hpage := page_transport S D hD hDK
  obtain ⟨g, hg⟩ := exists_isOfType_page_of_notMem (S.transport D hD hDK)
    (hpage ▸ hS.image _ D.continuous.continuousOn) (by
      rwa [hpage, ← hDq, (show Injective D from D.injective).mem_set_image])
  rw [hpage] at hg
  exact ⟨g, hg.of_homeomorph (D.toHomeomorph.image _).symm⟩

/-- Every Seifert surface of a knot is the page of a spanning map. -/
theorem exists_page_eq {G : Set SphereThree} (h : Knot.IsSeifertSurface K.toSphere G) :
    ∃ S : SpanningMap K.toPeriodOneKnot, page S = G := by
  have hKS : K.toPeriodOneKnot.1.sphereImage = K.toSphere.carrier := K.sphereImage_toPeriodOne
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem G).1 h.ne_univ
  obtain ⟨D, hD, hfix, hDq⟩ := exists_diffeomorph_apply_eq_pole K (q := q)
    fun hqK => hq (h.carrier_subset hqK)
  have hDK : D '' K.toSphere.carrier = K.toSphere.carrier := by
    rw [image_congr hfix, image_id']
  have hG : Knot.IsSeifertSurface K.toSphere (D '' G) := h.image D le_rfl hDK.symm
  have hpole : Knot.spherePole ∉ D '' G := by
    rwa [← hDq, (show Injective D from D.injective).mem_set_image]
  obtain ⟨g, hg⟩ := (hG.of_toSphere hpole).1
  obtain ⟨F, hF, -⟩ := Knot.Link.exists_other_of_isSeifertSurface (hG.of_toSphere hpole) hg
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior (K := K.toPeriodOneKnot) F
  obtain ⟨S, hS, hA⟩ := hX.exists_spanningMap
  have hpage : page S = D '' G := by
    rw [page_eq_image S hX hS hA, hF, Knot.toSphereThree_eq_stereoInv]
    refine image_preimage_eq_of_subset fun y hy => ?_
    rw [Knot.range_stereoInv_eq_compl_pole]
    exact fun h => hpole (h ▸ hy)
  have hDK' : D.symm '' K.toPeriodOneKnot.1.sphereImage = K.toPeriodOneKnot.1.sphereImage := by
    rw [hKS]
    conv_lhs => rw [← hDK]
    rw [image_image]
    simp
  refine ⟨S.transport D.symm hD.symm_diffeomorph hDK', ?_⟩
  rw [page_transport, hpage, image_image]
  simp

/-- A subset of the 3-sphere is an official Seifert surface of a knot exactly when it is connected
and is the page of some spanning map of the knot, for every knot. -/
theorem isSeifertSurface_iff {G : Set SphereThree} :
    Knot.IsSeifertSurface K.toSphere G ↔
      IsConnected G ∧ ∃ S : SpanningMap K.toPeriodOneKnot, page S = G := by
  refine ⟨fun h => ⟨h.isConnected, exists_page_eq h⟩, ?_⟩
  rintro ⟨hG, S, rfl⟩
  exact isSeifertSurface_page S hG

end Published2.Links.SpanningMap

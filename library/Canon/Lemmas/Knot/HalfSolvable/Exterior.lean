/-
The complement of a closed tube of a knot of space, in the zero surgery.
-/
import Canon.Lemmas.Duality.OrientationExistence
import Canon.Lemmas.Knot.CrowellMurasugi.MeridianGeneration
import Canon.Lemmas.Knot.HalfSolvable.CurveClass
import Canon.Lemmas.Knot.Solvable.CapSurgery
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Canon.Lemmas.Knot.TubeBoundary

/-!
# The open exterior of a knot of space

Let `T` be a tube of a knot of `ℝ³`.  The complement `U` of the closed tube is connected, a closed
curve of `U` that does not link the knot bounds a chain in `U`, and `U` lies openly in the zero
surgery.  The zero surgery is path connected, and orientable: its first homology is carried by a
meridian, which can be moved into a chart.

## Main results

* `Knot.HalfSolvable.isPathConnected_compl_closedTube`,
  `Knot.HalfSolvable.isPreconnected_compl_closedTube`.
* `Knot.HalfSolvable.exists_boundary_eq_loopChain`.
* `Knot.HalfSolvable.exists_isOpenEmbedding_toSurgery`.
* `Knot.HalfSolvable.exists_isOrientation_zeroSurgerySpace`.
-/

open CategoryTheory AlgebraicTopology Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot.HalfSolvable

/-- The complement of the closed tube of a link of space is path connected. -/
theorem isPathConnected_compl_closedTube {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Tube L) :
    IsPathConnected T.closedTubeᶜ := by
  obtain ⟨h⟩ := T.nonempty_complement_homeomorph_interior_exterior
  rw [← T.interior_exterior]
  have : PathConnectedSpace L.complement :=
    isPathConnected_iff_pathConnectedSpace.1 L.isPathConnected_carrier_compl
  exact isPathConnected_iff_pathConnectedSpace.2 (h.surjective.pathConnectedSpace h.continuous)

/-- The complement of the closed tube of a link of space is connected. -/
theorem isPreconnected_compl_closedTube {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Tube L) :
    IsPreconnected T.closedTubeᶜ :=
  (isPathConnected_compl_closedTube T).isConnected.isPreconnected

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A point off a closed tube is off the knot. -/
theorem notMem_range_of_notMem_closedTube (T : Tube k) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ T.closedTubeᶜ) :
    x ∉ range (k 0) := by
  rintro ⟨t, rfl⟩
  rw [← T.core 0 t] at hx
  exact hx (T.apply_mem_closedTube_iff.2 (by simp))

/-- A meridian outside the closed tube with linking number not zero. -/
theorem exists_meridian_outside (T : Tube k) {μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1}
    (hμ : IsVanishingOn (singularCoboundary ℤ _ ℤ 1 μ) (range (k 0))ᶜ)
    (hμv : ∀ a : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => a (Circle.exp t)) →
      (∀ w, a w ∉ range (k 0)) →
        Finsupp.linearCombination ℤ μ (loopChain a) =
          curveLinkingNumber (k 0) fun t => a (Circle.exp t)) :
    ∃ m : C(Circle, ↥T.closedTubeᶜ), Finsupp.linearCombination ℤ μ
      (loopChain ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥T.closedTubeᶜ, EuclideanSpace ℝ (Fin 3))).comp m)) ≠ 0 := by
  have hmap : ∀ (w : Circle) (v : ℂ), ∀ t : ℝ, Circle.exp t = w →
      T.circleTubeMap (w, v) = T 0 (t, v) := fun w v t ht => by rw [← ht, T.circleTubeMap_exp]
  have hout : ∀ z : Circle, T.circleTubeMap (1, 2 * (z : ℂ)) ∈ T.closedTubeᶜ := fun z h => by
    rw [hmap 1 _ 0 Circle.exp_zero, T.apply_mem_closedTube_iff, norm_mul, Circle.norm_coe] at h
    norm_num at h
  have hmiss : ∀ v : ℂ, v ≠ 0 → T.circleTubeMap (1, v) ∉ range (k 0) := fun v hv h => by
    obtain ⟨t, ht⟩ := h
    rw [hmap 1 v 0 Circle.exp_zero, ← T.core 0 t] at ht
    exact hv (T.disc_eq_of_apply_eq ht).symm
  refine ⟨⟨fun z => ⟨_, hout z⟩, Continuous.subtype_mk (by fun_prop) _⟩, ?_⟩
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) := T.circleTubeMap.comp
      ⟨fun z => (1, (z : ℂ)), by fun_prop⟩
  have hct : ∀ t, c (Circle.exp t) = T.meridian 0 0 t := fun t => by
    show T.circleTubeMap (1, (Circle.exp t : ℂ)) = T 0 (0, Complex.exp (t * Complex.I))
    rw [hmap 1 _ 0 Circle.exp_zero, Circle.coe_exp]
  have hc1 : ContDiff ℝ 1 fun t => c (Circle.exp t) := by
    rw [funext hct]
    exact ((T.meridian 0).contDiff 0).of_le ENat.LEInfty.out
  let G : C(unitInterval × Circle, EuclideanSpace ℝ (Fin 3)) := T.circleTubeMap.comp
    ⟨fun q => (1, ((1 + (q.1 : ℝ) : ℝ) : ℂ) * (q.2 : ℂ)), by fun_prop⟩
  have hG : ∀ q, G q ∈ (range (k 0))ᶜ := fun q => hmiss _
    (mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [q.1.2.1] : (1 + (q.1 : ℝ)) ≠ 0))
      (Circle.coe_ne_zero _))
  rw [← linearCombination_loopChain_eq hμ G hG c _ (fun z => by simp [G, c])
    (fun z => by simp [G]; norm_num), hμv c hc1 fun w => hmiss _ (Circle.coe_ne_zero w),
    funext hct, curveLinkingNumber, T.linkingIntegral_meridian 0,
    mul_div_assoc, mul_div_left_comm, div_self (by positivity), mul_one]
  rcases lt_or_gt_of_ne (T.coreFrameDet_ne_zero 0) with h | h
  · rw [Real.sign_of_neg h]; norm_num
  · rw [Real.sign_of_pos h]; norm_num

/-- **A curve off the tube that does not link the knot bounds off the tube.** -/
theorem exists_boundary_eq_loopChain (T : Tube k) (c : C(Circle, ↥T.closedTubeᶜ))
    {μ : singularCochain (EuclideanSpace ℝ (Fin 3)) ℤ 1}
    (hμ : IsVanishingOn (singularCoboundary ℤ _ ℤ 1 μ) (range (k 0))ᶜ)
    (hμv : ∀ a : C(Circle, EuclideanSpace ℝ (Fin 3)), ContDiff ℝ 1 (fun t => a (Circle.exp t)) →
      (∀ w, a w ∉ range (k 0)) →
        Finsupp.linearCombination ℤ μ (loopChain a) =
          curveLinkingNumber (k 0) fun t => a (Circle.exp t))
    (h0 : Finsupp.linearCombination ℤ μ
      (loopChain ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥T.closedTubeᶜ, EuclideanSpace ℝ (Fin 3))).comp c)) = 0) :
    ∃ A : singularChain ↥T.closedTubeᶜ 2, singularChainBoundary _ 2 A = loopChain c := by
  set incl : C(↥T.closedTubeᶜ, EuclideanSpace ℝ (Fin 3)) := ⟨Subtype.val, continuous_subtype_val⟩
      with hincl
  obtain ⟨m, hm⟩ := exists_meridian_outside T hμ hμv
  obtain ⟨h⟩ := T.nonempty_complement_homeomorph_interior_exterior
  let h' : k.complement ≃ₜ ↥T.closedTubeᶜ := h.trans (Homeomorph.setCongr T.interior_exterior)
  have : PathConnectedSpace k.complement :=
    isPathConnected_iff_pathConnectedSpace.1 k.isPathConnected_carrier_compl
  let f : C(↥T.closedTubeᶜ, k.complement) := h'.symm
  let g : C(k.complement, ↥T.closedTubeᶜ) := h'
  have hgf : ∀ d : C(Circle, ↥T.closedTubeᶜ), g.comp (f.comp d) = d := fun d =>
    ContinuousMap.ext fun z => h'.apply_symm_apply _
  let x : k.complement := f (c 1)
  obtain ⟨ga, hga⟩ := FundamentalGroup.exists_representsLoop x (f.comp c)
  obtain ⟨gb, hgb⟩ := FundamentalGroup.exists_representsLoop x (f.comp m)
  obtain ⟨e⟩ := k.nonempty_abelianization_fundamentalGroup_complement_addEquiv x
  set a := e (Additive.ofMul (Abelianization.of ga)) 0 with ha
  set b := e (Additive.ofMul (Abelianization.of gb)) 0 with hb
  -- a combination of the curve and the meridian bounds
  obtain ⟨w, hw⟩ := exists_boundary_eq_sum_loopChain (x := x) Finset.univ ![b, -a]
    ![f.comp c, f.comp m] ![ga, gb] (fun i _ => by fin_cases i <;> assumption) (by
      apply e.injective
      rw [map_sum, map_zero]
      funext i
      rw [Subsingleton.elim i 0]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_zsmul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ← ha, ← hb]
      ring)
  have hpush : ∀ d, singularChainPush 1 g (loopChain (f.comp d)) = loopChain d := fun d => by
    rw [singularChainPush, lmapDomain_loopChain, hgf]
  have hw' : singularChainBoundary _ 2 (singularChainPush 2 g w) =
      b • loopChain c - a • loopChain m := by
    rw [singularChainBoundary_singularChainPush, hw]
    simp [Fin.sum_univ_two, hpush, sub_eq_add_neg]
  have hval := linearCombination_singularCoboundary_eq (R := ℤ) 1 μ
    (singularChainPush 2 incl (singularChainPush 2 g w))
  rw [hμ.linearCombination_eq_zero (singularChainPush_mem_singularChainsIn_of_forall 2 incl
      (fun y => notMem_range_of_notMem_closedTube T y.2) _),
    singularChainBoundary_singularChainPush, hw', map_sub, map_zsmul, map_zsmul,
    singularChainPush, lmapDomain_loopChain, lmapDomain_loopChain, map_sub, map_zsmul, map_zsmul,
    h0, smul_zero, zero_sub, zero_eq_neg, smul_eq_zero] at hval
  have ha0 : a = 0 := hval.resolve_right hm
  obtain ⟨v, hv⟩ := exists_boundary_eq_sum_loopChain (x := x) Finset.univ ![(1 : ℤ)]
    ![f.comp c] ![ga] (fun i _ => by fin_cases i; exact hga) (by
      apply e.injective
      rw [map_sum, map_zero]
      funext i
      rw [Subsingleton.elim i 0]
      simp [← ha, ha0])
  refine ⟨singularChainPush 2 g v, ?_⟩
  rw [singularChainBoundary_singularChainPush, hv]
  simp [hpush]

/-- The closed tube in the sphere, pulled back to space. -/
theorem preimage_stereoInv_closedTube (T : Tube k) :
    stereoInv ⁻¹' T.toSphere.closedTube = T.closedTube := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, p, hp, hxp⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, p, hp, stereoInv_injective hxp⟩
  · intro hx
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨i, p, hp, rfl⟩

/-- An open part of space that misses a closed tube in the sphere lies openly in the zero
surgery. -/
theorem exists_isOpenEmbedding_of_mapsTo {K : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube K)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (h : MapsTo stereoInv U T.closedTubeᶜ) :
    ∃ e : C(U, T.ZeroSurgerySpace), IsOpenEmbedding e ∧
      ∀ (x : U) (hx : stereoInv x.1 ∈ T.exterior), e x = T.toSurgery ⟨stereoInv x.1, hx⟩ := by
  have hmem : ∀ x : U, stereoInv x.1 ∈ T.exterior := fun x hx => by
    refine h x.2 ?_
    rw [T.closedTube_eq]
    exact Or.inl hx
  have hσ : IsOpenEmbedding fun x : U => stereoInv x.1 :=
    isOpenEmbedding_stereoInv.comp hU.isOpenEmbedding_subtypeVal
  let i : C(U, T.exterior) := ⟨fun x => ⟨stereoInv x.1, hmem x⟩, hσ.continuous.subtype_mk _⟩
  have hi : IsEmbedding i := hσ.isEmbedding.codRestrict _ hmem
  have hri : IsOpen (range i) := by
    have : range i = Subtype.val ⁻¹' range fun x : U => stereoInv x.1 := by
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x, congrArg Subtype.val hx⟩, fun ⟨x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    rw [this]
    exact hσ.isOpen_range.preimage continuous_subtype_val
  have hopen : IsOpen (range fun x => T.toSurgery (i x)) := by
    -- the image misses the glued solid torus
    refine (GluedSpace.isOpen_iff).2 ⟨?_, ?_⟩
    · convert hri using 1
      ext y
      exact ⟨fun ⟨x, hx⟩ => ⟨x, T.isClosedEmbedding_toSurgery.injective hx⟩,
        fun ⟨x, hx⟩ => ⟨x, congrArg T.toSurgery hx⟩⟩
    · convert isOpen_empty using 1
      refine eq_empty_of_forall_notMem fun p ⟨x, hx⟩ => ?_
      obtain ⟨t, ht, -⟩ := (T.toSurgery_eq_newTorus_iff (p := p)).1 hx
      refine h x.2 ?_
      rw [show stereoInv x.1 = _ from ht]
      exact T.apply_mem_closedTube_iff.2 (Circle.norm_coe _).le
  exact ⟨T.toSurgery.comp i,
    ⟨T.isClosedEmbedding_toSurgery.isEmbedding.comp hi, hopen⟩, fun x _ => rfl⟩

/-- **The open exterior in the zero surgery.** -/
theorem exists_isOpenEmbedding_toSurgery (T : Tube k) :
    ∃ e : C(↥T.closedTubeᶜ, T.toSphere.ZeroSurgerySpace), IsOpenEmbedding e ∧
      ∀ (x : ↥T.closedTubeᶜ) (hx : stereoInv x.1 ∈ T.toSphere.exterior),
        e x = T.toSphere.toSurgery ⟨stereoInv x.1, hx⟩ :=
  exists_isOpenEmbedding_of_mapsTo T.toSphere T.isClosed_closedTube.isOpen_compl fun x hx h =>
    hx ((Set.ext_iff.1 (preimage_stereoInv_closedTube T) x).1 h)

/-- The zero surgery on a knot is path connected. -/
theorem pathConnectedSpace_zeroSurgerySpace {K : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube K) :
    PathConnectedSpace T.ZeroSurgerySpace := by
  have := K.pathConnectedSpace_complement_knot
  have : PathConnectedSpace T.exterior := Function.Surjective.pathConnectedSpace
    (fun x => ⟨T.exteriorInclusion x, T.exteriorRetraction_exteriorInclusion x⟩)
    T.exteriorRetraction.continuous
  have : PathConnectedSpace (closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  rw [pathConnectedSpace_iff_univ]
  have h : (range T.toSurgery ∪ range T.newTorus) = univ :=
    eq_univ_of_forall fun m => T.surgery_cases m
  rw [← h]
  refine (isPathConnected_range T.toSurgery.continuous).union
    (isPathConnected_range T.newTorus.continuous) ⟨T.toSurgery (T.framingTorus (1, 1)), ⟨_, rfl⟩,
      ⟨Manifold3.torusToSolidTorus (1, 1), (GluedSpace.inl_seam (1, 1)).symm⟩⟩

/-- The first homology of the zero surgery is carried by a curve in the open part of space. -/
theorem exists_curve_surjective_homology {K : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube K)
    (hT : T.IsZeroFramed) : ∃ m : C(Circle, T.exterior),
        (∀ u, (m u : CappedTube.Sphere₃) ∉ T.closedTube
      ∧ (m u : CappedTube.Sphere₃) ≠ spherePole) ∧
      Function.Surjective (SingularHomology.integralH1.map (T.toSurgery.comp m)) := by
  let μ : C(Circle, T.exterior) := ⟨fun u => ⟨T 0 (0, (u : ℂ)),
    T.apply_mem_exterior_iff.2 (Circle.norm_coe u).ge⟩,
    Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _⟩
  -- the radius `2` or the radius `3` avoids the pole
  obtain ⟨r, hr, hpole⟩ : ∃ r : ℝ, 1 < r ∧
      ∀ u : Circle, T 0 (0, (r : ℂ) * (u : ℂ)) ≠ spherePole := by
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ := h 2 one_lt_two
    obtain ⟨v, hv⟩ := h 3 (by norm_num)
    have := congrArg (fun z : ℂ => ‖z‖) (T.disc_eq_of_apply_eq (hu.trans hv.symm))
    simp [Circle.norm_coe] at this
  have hmem : ∀ u : Circle, T 0 (0, (r : ℂ) * (u : ℂ)) ∈ T.exterior := fun u => by
    refine T.apply_mem_exterior_iff.2 ?_
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  let m : C(Circle, T.exterior) :=
    ⟨fun u => ⟨T 0 (0, (r : ℂ) * (u : ℂ)), hmem u⟩, Continuous.subtype_mk
        ((T.continuous 0).comp (by fun_prop)) _⟩
  have hout : ∀ u, (m u : CappedTube.Sphere₃) ∉ T.closedTube := fun u h => by
    have h1 := T.apply_mem_closedTube_iff.1 h
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    linarith
  have hmem' : ∀ q : unitInterval × Circle,
      T 0 (0, ((1 + (q.1 : ℝ) * (r - 1) : ℝ) : ℂ) * (q.2 : ℂ)) ∈ T.exterior := fun q => by
    refine T.apply_mem_exterior_iff.2 ?_
    have : 0 ≤ (q.1 : ℝ) * (r - 1) := mul_nonneg q.1.2.1 (by linarith)
    rw [norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hhom : μ.Homotopic m := ⟨{
    toFun := fun q => ⟨T 0 (0, ((1 + (q.1 : ℝ) * (r - 1) : ℝ) : ℂ) * (q.2 : ℂ)), hmem' q⟩
    continuous_toFun := Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _
    map_zero_left := fun u => Subtype.ext (by simp [μ])
    map_one_left := fun u => Subtype.ext (by simp [m]) }⟩
  have hvia : Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) T.toSurgery
      (fun _ => T.newTorus) := by
    refine ⟨fun _ u => T.framingTorus (u, 1), fun i u => ?_, ?_⟩
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨t, rfl⟩ : ∃ t : ℝ, Circle.exp t = u := ⟨_, Circle.exp_arg u⟩
      rw [T.framingTorus_exp, Manifold3.tubeCurve_exp]
      simp
    · have h := Manifold3.isDehnFillingGluing_gluedSpace_of_unique (ι := Fin 1)
        T.isClosedEmbedding_framingTorus
      rwa [show (fun _ : Fin 1 => range T.framingTorus) =
        fun i => Subtype.val ⁻¹' T.boundaryTorus i from funext fun i => by
          rw [Subsingleton.elim i 0, T.range_framingTorus]] at h
  refine ⟨m, fun u => ⟨hout u, hpole u⟩, ?_⟩
  rw [← SingularHomology.integralH1.map_eq_of_homotopic
    (ContinuousMap.Homotopic.comp (.refl T.toSurgery) hhom)]
  exact (hvia.bijective_map_meridian T.isDehnSurgery_zeroSurgerySpace hT μ (fun _ => rfl)
    (T.toSurgery.comp μ) fun _ => rfl).2

/-- **The zero surgery on a knot is orientable.** -/
theorem exists_isOrientation_zeroSurgerySpace {K : Link (𝓡 3) CappedTube.Sphere₃ 1} (T : Tube K)
    (hT : T.IsZeroFramed) :
    ∃ O : singularChain T.ZeroSurgerySpace 3 → T.ZeroSurgerySpace → Prop, IsOrientation O := by
  have := pathConnectedSpace_zeroSurgerySpace T
  obtain ⟨m, hm, hsurj⟩ := exists_curve_surjective_homology T hT
  obtain ⟨i⟩ := T.isDehnSurgery_zeroSurgerySpace.nonempty_chartedSpace
  -- the part of space off the tube is one chart
  set U : Set (EuclideanSpace ℝ (Fin 3)) := (stereoInv ⁻¹' T.closedTube)ᶜ with hUdef
  have hU : IsOpen U :=
    (T.isClosed_closedTube.preimage continuous_stereoInv).isOpen_compl
  obtain ⟨j, hj, hjv⟩ := exists_isOpenEmbedding_of_mapsTo T hU fun x hx => hx
  have hne : Nonempty U := by
    obtain ⟨x, hx⟩ : (m 1 : CappedTube.Sphere₃) ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact (hm 1).2
    exact ⟨⟨x, fun h => (hm 1).1 (hx ▸ h)⟩⟩
  let c := (hj.toOpenPartialHomeomorph j).symm.trans
    (hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)
  refine exists_isOrientation_of_surjective_homology three_ne_zero
    (fun x => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source (EuclideanSpace ℝ (Fin 3))
        x⟩) (T.toSurgery.comp m) c (fun u => ?_) ?_
  · obtain ⟨x, hx⟩ : (m u : CappedTube.Sphere₃) ∈ range stereoInv := by
      rw [range_stereoInv_eq_compl_pole]
      exact (hm u).2
    have hxU : x ∈ (stereoInv ⁻¹' T.closedTube)ᶜ := fun h => (hm u).1 (hx ▸ h)
    have he : j ⟨x, hxU⟩ = T.toSurgery (m u) :=
      (hjv ⟨x, hxU⟩ (hx ▸ (m u).2)).trans (congrArg T.toSurgery (Subtype.ext hx))
    show T.toSurgery (m u) ∈ c.source
    rw [← he, OpenPartialHomeomorph.trans_source]
    simp
  · -- change of the coefficient group
    intro y
    let e := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let α := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map e.hom
    let β := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).map e.inv
    obtain ⟨z, hz⟩ := hsurj ((β.app (TopCat.of T.ZeroSurgerySpace)).hom y)
    have hid : β ≫ α = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
    have h1 := congrArg (fun φ => φ.hom z) (α.naturality (TopCat.ofHom (T.toSurgery.comp m)))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
    refine ⟨_, h1.symm.trans ?_⟩
    refine (congrArg (α.app (TopCat.of T.ZeroSurgerySpace)).hom hz).trans ?_
    exact congrArg (fun φ => (φ.app (TopCat.of T.ZeroSurgerySpace)).hom y) hid

end Knot.HalfSolvable

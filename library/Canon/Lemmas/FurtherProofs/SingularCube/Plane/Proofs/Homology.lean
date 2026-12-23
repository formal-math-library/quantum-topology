/-
The instanton homology of circles on a graph below a Hopf link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Track
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.MeridianLink
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SaddleMaps
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Slab
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes
import Canon.Lemmas.FurtherProofs.SingularModel.Meridian
import Canon.Lemmas.FurtherProofs.SplitCircles.Proofs.Unlink

/-!
# The homology of circles on a graph below a Hopf link

A knot without crossings has a meridian circle, and an arc joins them.  Below them there is a graph
over the plane, with circles on it.  The knot and these circles are an unlink, so each circle gives
two generators.

## Main results

* `FurtherProofs.Orbifold.Ground.IsSlice.isModelled`
* `FurtherProofs.Orbifold.Ground.LinkSlice.nonempty_equiv_planeLink`
-/

open scoped Manifold ContDiff
open Set Filter SingularInstanton Diagram FurtherProofs.SingularCube

noncomputable section

namespace FurtherProofs.Orbifold

/-- The circles of a curve in the plane are the components of a link over it. -/
private theorem nonempty_equiv_isCircleOf {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n}
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hL : L.carrier = range (L i) ∪ B)
    (hB : Disjoint (range (L i)) B) (hs : InjOn shadow B) :
    Nonempty ({j // j ≠ i} ≃ {C // IsCircleOf (shadow '' B) C}) := by
  have hd : Pairwise (Function.onFun Disjoint fun j => range (L j)) := fun j k hjk =>
    disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hjk (L.injective (hs.trans ht.symm)).1
  have hd' : Pairwise (Function.onFun Disjoint fun j : {j // j ≠ i} => range (L j)) :=
    fun j k hjk => hd (Subtype.coe_injective.ne hjk)
  have h1 : B = ⋃ j : {j // j ≠ i}, range (L j) := by
    ext q
    constructor
    · intro hq
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hL.ge (.inr hq))
      refine mem_iUnion.2 ⟨⟨j, ?_⟩, hj⟩
      rintro rfl
      exact disjoint_left.1 hB hj hq
    · intro hq
      obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      exact (hL.le (mem_iUnion.2 ⟨_, hj⟩)).resolve_left (disjoint_left.1 (hd j.2) hj)
  subst h1
  have h2 {C} := isCircleOf_shadow_iff (C := C) (fun j : {j // j ≠ i} =>
    ⟨_, (L.contMDiff_toCircle _).continuous, L.injective_toCircle _, L.range_toCircle j⟩) hd' hs
  refine ⟨.ofBijective (fun j => ⟨_, h2.2 ⟨j, rfl⟩⟩) ⟨fun j k hjk => ?_, fun C => ?_⟩⟩
  · by_contra h3
    have h4 := congrArg Subtype.val hjk
    have h5 : shadow (L j 0) ∈ shadow '' range (L j) := ⟨_, ⟨0, rfl⟩, rfl⟩
    exact disjoint_left.1 (pairwise_disjoint_shadow hd' hs h3) h5 (h4.le h5)
  · obtain ⟨j, hj⟩ := h2.1 C.2
    exact ⟨j, Subtype.ext hj⟩

section Graph

variable {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {n : ℕ}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {B : Set (EuclideanSpace ℝ (Fin 3))}
  (hB : IsClosed B) (hKB : Disjoint K.carrier B) (hL : L.carrier = K.carrier ∪ B)
include hB hKB hL

/-- The knot `K` is the component of the link `L` which meets it. -/
private theorem range_eq_carrier {i : Fin n} {t : ℝ} (h : L i t ∈ K.carrier) :
    range (L i) = K.carrier := by
  have hK : K.carrier = range (K 0) := iSup_unique fun j => range (K j)
  have h1 : IsClosed (L.carrier \ K.carrier) := by
    rwa [hL, union_sdiff_left, hKB.symm.sdiff_eq_left]
  have h2 : Pairwise (Function.onFun Disjoint fun j => range (L j)) := fun j k hjk =>
    disjoint_left.2 fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hjk (L.injective (hs.trans ht.symm)).1
  refine subset_antisymm (subset_of_isPreconnected (isPreconnected_range (L.contDiff i).continuous)
    (subset_iUnion (fun j => range (L j)) i) ?_ h1 ⟨_, ⟨t, rfl⟩, h⟩) (subset_of_isPreconnected ?_
      (subset_union_left.trans hL.ge) (L.isCompact_range i).isClosed
        (isClosed_iUnion_sdiff (fun j => (L.isCompact_range j).isClosed) h2 i) ⟨_, h, t, rfl⟩)
  · exact hK ▸ (K.isCompact_range 0).isClosed
  · exact hK ▸ isPreconnected_range (K.contDiff 0).continuous

/-- **A knot without crossings above a graph**, with circles on the graph, is an unlink. -/
private theorem isotopicB_unlink (hK : InjOn vertProj K.carrier)
    (hK' : ∀ s, vertProj (deriv (K 0) s) ≠ 0) {H : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hH : ContDiff ℝ ∞ H) (hKH : ∀ q ∈ K.carrier, H (vertProj q) < q 2)
    (hBH : ∀ q ∈ B, q 2 = H (vertProj q)) : L.IsotopicB (Knot.unlink n) := by
  have h0 : K.carrier = range (K 0) := iSup_unique fun j => range (K j)
  refine isotopicB_unlink_of_graph hH (h0 ▸ (K.isCompact_range 0).isClosed) hK (fun i t h => ?_) hKH
    fun q hq => hBH q ((hL.le hq.1).resolve_left hq.2)
  obtain ⟨s, c, -, hc, h1⟩ := Knot.Link.exists_ne_zero_smul_deriv_of_range_subset (K.contDiff 0)
    (K.periodic 0) (K.deriv_ne_zero 0) (fun _ _ h => (K.injective h).2) (L.contDiff i)
      (h0 ▸ (range_eq_carrier hB hKB hL h).le) (L.deriv_ne_zero i t)
  have h2 : vertProj (c • deriv (K 0) s) = c • vertProj (deriv (K 0) s) :=
    map_smul vertProjL c _
  rw [h1, h2]
  exact smul_ne_zero hc (hK' s)

end Graph

/-- The closed three-orbifold of a link, if the bundles on the ground are those of model
connections. -/
theorem Ground.IsSlice.isModelled {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} {C : ConeStructure (𝓡 3) Y} {N : SliceDatum (𝓡 3)} {q : N.Slice ≃ₜ Y}
    (h : G.IsSlice C N q) {m : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hG : ∀ {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      F.IsModelled Γ) : N.bundle.IsModelled Γ := by
  obtain ⟨S, B, hB, hN⟩ := h
  obtain ⟨ζ, T', F', j, U, hF', hs, ht, hj, hU, hBF⟩ := hG hB
  let q' : N.Slice ≃ₜ ConeManifold C := q
  have h1 : N.bundle.AgreesAlong B.toMetricBundle q'.toOpenPartialHomeomorph :=
    .of_forall fun x _ => (hN x).2
  exact ⟨ζ, T', F', q'.toOpenPartialHomeomorph.trans j, _, hF', by simp [hs], by simp [ht],
    h1.isPositive.trans hj, fun x => hU (q' x), h1.isCovered.trans hBF⟩

/-- The link of a meridian disk without the boundary of the disk. -/
private theorem carrier_arcLink_sdiff {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {K : Knot.Link (𝓡 3) M n} {i : Fin n}
    {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) :
    D.arcLink.link.carrier \ D '' Metric.sphere 0 1 = K.carrier := by
  rw [carrier_arcLink, union_sdiff_right, Disjoint.sdiff_eq_left]
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨w, hw, rfl⟩ := hx'
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx
  rw [mem_sphere_zero_iff_norm] at hw
  simp [D.eq_zero_of_apply_eq hw.le hs.symm] at hw

/-- A diffeomorphism carries meridian disks to meridian disks. -/
theorem exists_meridianDisk_mapDiffeo
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {i : Fin n} {t : ℝ}
    {v : TangentSpace (𝓡 3) (K i t)} (D : MeridianDisk K i t v) :
    ∃ (v' : TangentSpace (𝓡 3) (K.mapDiffeo Φ i t)) (D' : MeridianDisk (K.mapDiffeo Φ) i t v'),
      ∀ w, D' w = Φ (D w) :=
  ⟨_, D.map Φ Φ.contMDiff Φ.injective fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective, fun _ => rfl⟩

/-- **The homology of circles on a graph** below a knot without crossings, which has the meridian
disk `D`. -/
theorem Ground.LinkSlice.nonempty_equiv_planeLink
    {G : Ground (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : InjOn vertProj K.carrier)
    (hK' : ∀ s, vertProj (deriv (K 0) s) ≠ 0) {t : ℝ} {v : TangentSpace (𝓡 3) (K.toSphere 0 t)}
    (D : MeridianDisk K.toSphere 0 t v) {H : EuclideanSpace ℝ (Fin 2) → ℝ} (hH : ContDiff ℝ ∞ H)
    (hKH : ∀ q ∈ K.carrier, H (vertProj q) < q 2)
    (hDH : ∀ w : ℂ, ‖w‖ ≤ 1 → ∀ q, Knot.stereoInv q = D w → q 2 ≠ H (vertProj q))
    (hG : ∀ {C : ConeStructure (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T}, G.IsLink F →
      ∀ {m : ℕ} {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A : Form},
      IsSingularModel Γ A → C.zeros = Γ.link.carrier →
      Γ.arc '' Icc 0 1 = Φ '' (D.arcLink.arc '' Icc 0 1) → F.IsModelled Γ)
    {N : G.LinkSlice FloerSlice} {δ : ℝ} {o f : ℂ → ℝ} (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hf : IsPicture o f)
    (hN : N.link.zeros = planeLink (Φ ∘ Knot.stereoInv ∘ slab H δ) (Φ '' D.arcLink.link.carrier)
      (f ⁻¹' {0})) :
    Nonempty (N.slice.homology ≃+ (({C // IsCircleOf (f ⁻¹' {0}) C} → Bool) → ℤ)) := by
  -- the circles on the graph
  let g (z : ℂ) : EuclideanSpace ℝ (Fin 3) := slab H δ (z, 0)
  have hg2 (z) : g z 2 = H (vertProj (g z)) := by simp [g, slab, overGraph_apply_two]
  have hgs (z) : shadow (g z) = z := shadow_slab _
  set B := g '' (f ⁻¹' {0})
  have hBf : shadow '' B = f ⁻¹' {0} := by
    rw [image_image]
    simp [hgs]
  have hBc : IsCompact B := by
    obtain ⟨A, hA, hAo⟩ := mem_cocompact.1 (ho.and hf.eventuallyEq)
    refine (hA.of_isClosed_subset hf.isClosed fun z hz => ?_).image ?_
    · by_contra h
      exact (hAo h).1 ((hAo h).2.symm.trans hz)
    · exact (isLocalDiffeomorph_overGraph hH).contMDiff.continuous.comp (by fun_prop)
  have hBH : ∀ q ∈ B, q 2 = H (vertProj q) := by
    rintro _ ⟨z, -, rfl⟩
    exact hg2 z
  have hs : InjOn shadow B := by
    rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
    rw [hgs, hgs] at h
    rw [h]
  have hKB : Disjoint K.carrier B := disjoint_left.2 fun q hq hq' => (hKH q hq).ne' (hBH q hq')
  have hB : IsClosed (Φ '' (Knot.stereoInv '' B)) :=
    ((hBc.image Knot.continuous_stereoInv).image Φ.continuous).isClosed
  have hDB {w : ℂ} (hw : ‖w‖ ≤ 1) : D w ∉ Knot.stereoInv '' B := by
    rintro ⟨q, hq, h⟩
    exact hDH w hw q h (hBH q hq)
  have hN' : N.link.zeros = Φ '' D.arcLink.link.carrier ∪ Φ '' (Knot.stereoInv '' B) := by
    rw [hN, planeLink, image_image, image_image]
    rfl
  -- the link with the disk
  obtain ⟨v₁, D₁, hD₁⟩ := exists_meridianDisk_mapDiffeo Φ D
  obtain ⟨h1, h2⟩ := image_arcLink (fun _ _ => rfl) (.inl fun w _ => (hD₁ w).symm)
  obtain ⟨n, L, i, s, w, D', hD', hDD'⟩ :=
    exists_meridianDisk_of_isSubmanifoldAt D₁ hB.isOpen_compl (by
      rintro _ ⟨w, hw, rfl⟩ ⟨q, hq, h⟩
      exact hDB (mem_closedBall_zero_iff.1 hw) (Φ.injective (h.trans (hD₁ w)) ▸ hq))
    N.link.isSubmanifoldAt fun x hx => by
      rw [hN', h1, mem_union, or_iff_left hx]
  -- the link without the meridian, in space
  have hL : L.carrier = Φ '' (Knot.stereoInv '' (K.carrier ∪ B)) := by
    have h3 : D' '' Metric.sphere 0 1 = Φ '' (D '' Metric.sphere 0 1) := by
      rw [image_image]
      exact image_congr fun w _ => (hDD' w).trans (hD₁ w)
    have h4 : Function.Injective Φ := Φ.injective
    rw [← carrier_arcLink_sdiff D', hD', hN', h3, ← image_union, ← image_sdiff h4,
      union_sdiff_distrib, carrier_arcLink_sdiff D, Disjoint.sdiff_eq_left (a := _ '' B),
      Knot.Link.carrier_toSphere, ← image_union]
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨w, hw, rfl⟩ := hx'
    exact hDB (mem_sphere_zero_iff_norm.1 hw).le hx
  obtain ⟨M, hM, -⟩ := (L.mapDiffeo Φ.symm).exists_toSphere_eq fun j u => by
    obtain ⟨_, ⟨q, -, rfl⟩, hq⟩ := hL.le (mem_iUnion.2 ⟨j, u, rfl⟩)
    rw [Knot.Link.mapDiffeo_apply, ← hq, Φ.symm_apply_apply]
    exact Knot.stereoInv_ne_spherePole q
  have hMK : M.carrier = K.carrier ∪ B := by
    refine Knot.stereoInv_injective.image_injective ?_
    rw [← Knot.Link.carrier_toSphere, hM, Knot.Link.carrier_mapDiffeo, hL, image_image]
    simp
  have hi : M i s ∈ K.carrier := by
    have h3 : Knot.stereoInv (M i s) = Knot.stereoInv (K 0 t) := by
      rw [← Knot.Link.toSphere_apply, hM, Knot.Link.mapDiffeo_apply, ← D'.apply_zero, hDD', hD₁,
        Φ.symm_apply_apply, D.apply_zero, Knot.Link.toSphere_apply]
    exact Knot.stereoInv_injective h3 ▸ mem_iUnion.2 ⟨0, t, rfl⟩
  have hr := range_eq_carrier hBc.isClosed hKB hMK hi
  obtain ⟨e⟩ := nonempty_equiv_isCircleOf (hr.symm ▸ hMK) (hr.symm ▸ hKB) hs
  rw [hBf] at e
  -- the link is an unlink
  have hU := isotopicB_unlink hBc.isClosed hKB hMK hK hK' hH hKH hBH
  obtain ⟨A, hA⟩ := SingularModel.exists_isSingularModel D'
  have hA' : N.slice.bundle.IsModelled D'.arcLink := N.isSlice.isModelled fun hF =>
    hG hF hA hD'.symm (h2.symm ▸ image_congr fun u _ => hDD' u)
  obtain ⟨v₂, D₂, hD₂⟩ := exists_meridianDisk_mapDiffeo Φ.symm D'
  obtain ⟨h3, h4⟩ := image_arcLink (fun _ _ => rfl) (.inl fun w _ => (hD₂ w).symm)
  obtain ⟨e'⟩ := FloerSlice.nonempty_equiv_of_unlink (hM ▸ hU.symm.toSphere) D₂
    (hA'.map hΦ.diffeomorph_symm h3 h4)
  exact ⟨e'.trans (AddEquiv.arrowCongr (Equiv.arrowCongr e (.refl _)) (.refl ℤ))⟩

end FurtherProofs.Orbifold

/-
Lemmas only: extensions over closed sectors at points of the region and of its boundary.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Placing.LineCrossings

/-!
# Extensions at the points of closed sectors

In the open region an extension over a sector is the map near a point.  At a point of the closed
sector outside the open region an exposed face of the sector passes.  Extensions that agree inside
a cube near a point of it agree at the point with their differentials.

## Main results

* `FloerLinks.Lattice.eventually_mem_sectorBox`
* `FloerLinks.Lattice.exists_exposed_faceBox`
* `FloerLinks.Lattice.fderiv_eq_of_eventually_eq_octantBox`
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

variable {N : ℕ} {sheets : Set Square} {c₀ v : Vertex} {o a : Octant} {y : Space}

/-- Near a point of the open region near the vertex only the closed sector of its octant is
present. -/
theorem eventually_mem_sectorBox (hac : ∀ u, IsAcuteAt sheets u)
    (hy : y ∈ openRegion N sheets c₀) (hv : IsNear v (latticeCoords N y))
    (ho : y ∈ octantBox N v o) (hs : SameSector sheets v a o) :
    ∀ᶠ z in 𝓝 y, z ∈ sectorBox N sheets v a ∩ openRegion N sheets c₀ := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  filter_upwards [(T.continuous.tendsto y).eventually (eventually_cubesAt_subset (T y)),
    (isOpen_openRegion hac).mem_nhds hy, eventually_isNear_latticeCoords hv] with z hsub hzU hzv
  obtain ⟨b, hb⟩ := exists_octantCube_mem hzv
  rw [hT] at hsub
  exact ⟨mem_iUnion₂.2 ⟨b, hs.trans ((hy v o ho).2 b (mem_octantBox_iff.2 (hsub hb))),
    mem_octantBox_iff.2 hb⟩, hzU⟩

/-- In the open region an extension over the sector is the map near the point. -/
theorem eventuallyEq_of_eqOn_sectorBox {X : Type*} (hac : ∀ u, IsAcuteAt sheets u)
    (hy : y ∈ openRegion N sheets c₀) (hv : IsNear v (latticeCoords N y))
    (ho : y ∈ octantBox N v o) (hs : SameSector sheets v a o) {G g : Space → X}
    (he : EqOn G g (sectorBox N sheets v a ∩ openRegion N sheets c₀)) : G =ᶠ[𝓝 y] g :=
  (eventually_mem_sectorBox hac hy hv ho hs).mono fun _ hz => he hz

/-- **At a point of the boundary an exposed face of the sector passes.** -/
theorem exists_exposed_faceBox (hac : ∀ u, IsAcuteAt sheets u)
    (hr : SameRegion sheets c₀ (octantCube v o)) (hv : IsNear v (latticeCoords N y))
    (ho : y ∈ octantBox N v o) (hy : y ∉ openRegion N sheets c₀) :
    ∃ a p, SameSector sheets v o a ∧ IsExposed sheets v a p ∧ y ∈ faceBox N v a p := by
  by_contra! hno
  -- otherwise all octants at the point are in the sector
  have hall : ∀ b, y ∈ octantBox N v b → SameSector sheets v o b := by
    intro b hb
    have hstep : ∀ x q, SameSector sheets v o x ∧ y ∈ octantBox N v x →
        ∃ x', (SameSector sheets v o x' ∧ y ∈ octantBox N v x') ∧ x'.side q = b.side q ∧
          ∀ r, r ≠ q → x'.side r = x.side r := by
      rintro x q ⟨hxs, hxy⟩
      by_cases hq : x.side q = b.side q
      · exact ⟨x, ⟨hxs, hxy⟩, hq, fun r _ => rfl⟩
      have h0 : y (axisIndex q) * N = normalCoord q v := by
        have h₁ := hxy q
        have h₂ := hb q
        cases hx : x.side q <;> cases hb' : b.side q <;>
          simp [hx, hb'] at hq h₁ h₂ <;> linarith
      have hne : ¬IsExposed sheets v x q := fun he => hno x q hxs he ⟨hxy, h0⟩
      refine ⟨x.flip q, ⟨hxs.trans (SameSector.flip hne), fun r => ?_⟩, ?_,
        fun r hr => x.side_flip_of_ne hr⟩
      · rcases eq_or_ne r q with rfl | hr
        · simp only [h0, sub_self]
          split_ifs <;> exact ⟨by norm_num, by norm_num⟩
        · rw [x.side_flip_of_ne hr]
          exact hxy r
      · rw [Octant.side_flip_self]
        cases hx : x.side q <;> cases hb' : b.side q <;> simp [hx, hb'] at hq ⊢
    obtain ⟨x₁, h₁, e₁, -⟩ := hstep o .yz ⟨.refl, ho⟩
    obtain ⟨x₂, h₂, e₂, k₂⟩ := hstep x₁ .xz h₁
    obtain ⟨x₃, h₃, e₃, k₃⟩ := hstep x₂ .xy h₂
    have : x₃ = b := Octant.ext_side fun r => by
      cases r
      exacts [e₃, (k₃ _ (by decide)).trans e₂,
        ((k₃ _ (by decide)).trans (k₂ _ (by decide))).trans e₁]
    exact this ▸ h₃.1
  refine hy ?_
  rw [openRegion_eq hac]
  refine ⟨fun c hc => ?_, fun c hc c' hc' _ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_octant_of_isNear hv hc
    exact hr.trans (hall b (mem_octantBox_iff.2 hc)).sameRegion
  · obtain ⟨b, rfl⟩ := exists_octant_of_isNear hv hc
    obtain ⟨b', rfl⟩ := exists_octant_of_isNear hv hc'
    exact (inSector_iff hac).2
      ((hall b (mem_octantBox_iff.2 hc)).symm.trans (hall b' (mem_octantBox_iff.2 hc')))

/-- **Continuous maps that agree inside a cube near a point of it agree there.** -/
theorem eq_of_eventually_eq_octantBox {X : Type*} [TopologicalSpace X] [T2Space X] (hN : 0 < N)
    (hy : y ∈ octantBox N v a) {f f' : Space → X} (hf : ContinuousAt f y)
    (hf' : ContinuousAt f' y)
    (he : ∀ᶠ z in 𝓝 y, z ∈ latticeCoords N ⁻¹' openCube (octantCube v a) → f z = f' z) :
    f y = f' y := by
  obtain ⟨T, hT, -⟩ := exists_latticeEquiv hN
  have hcl : y ∈ closure (latticeCoords N ⁻¹' openCube (octantCube v a)) := by
    rw [← hT, ← T.coe_toHomeomorph, ← T.toHomeomorph.preimage_closure, mem_preimage,
      T.coe_toHomeomorph, hT]
    exact mem_closure_openCube (mem_octantBox_iff.1 hy)
  have : (𝓝[latticeCoords N ⁻¹' openCube (octantCube v a)] y).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine tendsto_nhds_unique (l := 𝓝[latticeCoords N ⁻¹' openCube (octantCube v a)] y)
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    (hf'.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he] with z hz hz' using hz' hz

/-- **Smooth maps that agree on a cube near a point of it share the differential there.** -/
theorem fderiv_eq_of_eventually_eq_octantBox (hN : 0 < N) (hy : y ∈ octantBox N v a)
    {f f' : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hf' : ContDiff ℝ ∞ f')
    (he : ∀ᶠ z in 𝓝 y, z ∈ octantBox N v a → f z = f' z) : fderiv ℝ f y = fderiv ℝ f' y := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  refine eq_of_eventually_eq_octantBox hN hy (hf.continuous_fderiv (by simp)).continuousAt
    (hf'.continuous_fderiv (by simp)).continuousAt ?_
  filter_upwards [he.eventually_nhds] with z hz hzc
  have hop : IsOpen (latticeCoords N ⁻¹' openCube (octantCube v a)) := by
    refine IsOpen.preimage (hT ▸ T.continuous) ?_
    have e : openCube (octantCube v a) = ⋂ q ∈ planes, {p |
        (normalCoord q (octantCube v a) : ℝ) < pointCoord q p ∧
          pointCoord q p < normalCoord q (octantCube v a) + 1} := by
      ext p; simp [openCube, mem_planes]
    rw [e]
    exact isOpen_biInter_finset fun q _ =>
      (isOpen_lt continuous_const (contDiff_pointCoord q).continuous).inter
        (isOpen_lt (contDiff_pointCoord q).continuous continuous_const)
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hz, hop.mem_nhds hzc] with w hw hwc
  exact hw (mem_octantBox_iff.2 fun q => ⟨(hwc q).1.le, (hwc q).2.le⟩)

/-- Moving a point along an axis changes that coordinate alone. -/
theorem add_smul_single_apply (y : Space) (t : ℝ) (r q : Plane) :
    (y + t • EuclideanSpace.single (axisIndex r) (1 : ℝ)) (axisIndex q) =
      y (axisIndex q) + if q = r then t else 0 := by
  simp [axisIndex_injective.eq_iff]

end FloerLinks.Lattice

end

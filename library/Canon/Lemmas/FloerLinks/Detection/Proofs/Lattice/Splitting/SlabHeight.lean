/-
Lemmas only: the height of a slab against that of the region that holds it.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Zone

/-!
# The height of a slab near the rounding of its region

Near a point where the indicator of an old sector exceeds `7 / 8` the rounding function of the
slab is the cut-off indicator of the new sector of the cubes in the slab, or zero if there are
none.  Its differential is then a nonnegative multiple of that of the new indicator, and along
coarse axes at a sector with old faces of that of the old one.

## Main results

* `FloerLinks.Lattice.overlapFun_slab_of_mem`, `overlapFun_slab_of_notMem`
* `FloerLinks.Lattice.exists_spaceSlope_coarse`: the differential along coarse axes.
* `FloerLinks.Lattice.roundedHeight_local`: the height of the region in the refined lattice.
* `FloerLinks.Lattice.not_isPureAt_of_face`: purity does not depend on the vertex.
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {L : Layout} {M K N : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {κ : ℝ}
  {v : Vertex} {o a : Octant} {c₀ : Vertex} {z : Space}

/-- Without a cube of the slab in the sector the rounding function of the slab vanishes. -/
theorem overlapFun_slab_of_notMem (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w) (hn : IsNear v (latticeCoords K z))
    (hU : 7 / 8 ≤ sectorValue K κ (L.refined M).sheets v o z)
    (hno : ∀ b, SameSector (L.refined M).sheets v o b → octantCube v b ∉ slab) :
    overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K z) = 0 := by
  classical
  rw [overlapFun_eq_sum hκ hκ₁ hac' Layout.isRegion_slab hn]
  refine Finset.sum_eq_zero fun b hb => ?_
  have hs : ¬SameSector (L.refined M).sheets v o b := fun h =>
    hno b h (by simpa using hb)
  have h₁ := sectorFun_add_sectorFun_le (p := magnifyAt κ v (latticeCoords K z)) hs
  have h₂ : sectorFun (L.split M slab above).sheets v b (magnifyAt κ v (latticeCoords K z)) ≤
      sectorFun (L.refined M).sheets v b (magnifyAt κ v (latticeCoords K z)) :=
    sectorFun_le_of_subset Layout.subset_split
  rw [sectorValue_eq_magnifyAt] at hU
  rw [cutoff_of_le (by linarith), mul_zero]

/-- With a cube of the slab in the sector it is the cut-off indicator of the new sector of that
cube. -/
theorem overlapFun_slab_of_mem (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hstill : L.IsStillAt M slab v) (hn : IsNear v (latticeCoords K z))
    (hU : 7 / 8 ≤ sectorValue K κ (L.refined M).sheets v o z)
    (ha : SameSector (L.refined M).sheets v o a) (hsa : octantCube v a ∈ slab) :
    overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K z) =
      sectorValue K κ (L.split M slab above).sheets v a z *
        cutoff (sectorValue K κ (L.split M slab above).sheets v a z) := by
  classical
  have hacr : IsAcuteAt (L.refined M).sheets v := (hac _).refine hM (Layout.mem_refined hM)
  rw [overlapFun_eq_sum hκ hκ₁ hac' Layout.isRegion_slab hn, sectorValue_eq_magnifyAt]
  set p := magnifyAt κ v (latticeCoords K z)
  set S' := (L.split M slab above).sheets
  have hiff := fun b => Layout.sameSector_split_iff (L := L) (slab := slab) (above := above)
    (o := a) (a := b) hM hacr hunate hstill
  refine (Finset.sum_subset (s₁ := sector S' v a) (fun b hb => ?_) fun b hb hbn => ?_).symm.trans ?_
  · simpa using ((hiff b).1 (mem_sector.1 hb)).2.2 hsa
  rotate_left
  · rw [sectorFun, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [sectorFun, sector_eq_of_sameSector (mem_sector.1 hb)]
  · have hs : ¬SameSector (L.refined M).sheets v o b := fun h => hbn <| mem_sector.2 <|
      (hiff b).2 ⟨ha.symm.trans h, iff_of_true (by simpa using hb) hsa⟩
    have h₁ := sectorFun_add_sectorFun_le (p := p) hs
    have h₂ : sectorFun S' v b p ≤ sectorFun (L.refined M).sheets v b p :=
      sectorFun_le_of_subset Layout.subset_split
    rw [sectorValue_eq_magnifyAt] at hU
    rw [cutoff_of_le (by linarith), mul_zero]

variable {u : SphereThree → ℝ}

/-- Without a cube of the slab in the sector the height of the slab is constant near the point. -/
theorem fderiv_slab_eq_zero (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K y) - 15 / 16)
    (hn : IsNear v (latticeCoords K z))
    (hU : 7 / 8 < sectorValue K κ (L.refined M).sheets v o z)
    (hno : ∀ b, SameSector (L.refined M).sheets v o b → octantCube v b ∉ slab) :
    fderiv ℝ (fun y => u (Canon.toSphereThree y)) z = 0 := by
  have he : (fun y => u (Canon.toSphereThree y)) =ᶠ[𝓝 z] fun _ => (-(15 / 16) : ℝ) := by
    filter_upwards [eventually_isNear_latticeCoords hn,
      (contDiff_sectorValue.continuous.tendsto z).eventually (lt_mem_nhds hU)] with y h₁ h₂
    rw [hu, overlapFun_slab_of_notMem hκ hκ₁ hac' h₁ h₂.le hno, zero_sub]
  rw [he.fderiv_eq, fderiv_const_apply]

/-- With a cube of the slab in the sector the differential of the height of the slab is a
nonnegative multiple of that of the new indicator. -/
theorem exists_slope_slab (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hstill : L.IsStillAt M slab v)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K y) - 15 / 16)
    (hn : IsNear v (latticeCoords K z))
    (hU : 7 / 8 < sectorValue K κ (L.refined M).sheets v o z)
    (ha : SameSector (L.refined M).sheets v o a) (hsa : octantCube v a ∈ slab) :
    ∃ k : ℝ, 0 ≤ k ∧ fderiv ℝ (fun y => u (Canon.toSphereThree y)) z =
      k • fderiv ℝ (sectorValue K κ (L.split M slab above).sheets v a) z := by
  set F := sectorValue K κ (L.split M slab above).sheets v a
  have hc : HasDerivAt (fun t => t * cutoff t - 15 / 16)
      (cutoff (F z) + F z * deriv cutoff (F z)) (F z) := by
    simpa using ((hasDerivAt_id' (F z)).mul
      (contDiff_cutoff.differentiable (by simp) (F z)).hasDerivAt).sub_const (15 / 16)
  refine ⟨cutoff (F z) + F z * deriv cutoff (F z), add_nonneg (Real.smoothTransition.nonneg _)
    (mul_nonneg (sectorFun_nonneg _) monotone_cutoff.deriv_nonneg), ?_⟩
  have he : (fun y => u (Canon.toSphereThree y)) =ᶠ[𝓝 z]
      (fun t => t * cutoff t - 15 / 16) ∘ F := by
    filter_upwards [eventually_isNear_latticeCoords hn,
      (contDiff_sectorValue.continuous.tendsto z).eventually (lt_mem_nhds hU)] with y h₁ h₂
    rw [hu, overlapFun_slab_of_mem hM hκ hκ₁ hac hac' hunate hstill h₁ h₂.le ha hsa]
    rfl
  rw [he.fderiv_eq]
  exact (hc.comp_hasFDerivAt z (contDiff_sectorValue.differentiable (by simp) z).hasFDerivAt).fderiv

/-- An axis vector has no component on the others. -/
theorem pointCoord_axis_of_ne (κ : ℝ) {q r : Plane} (h : r ≠ q) :
    pointCoord r (κ⁻¹ • latticeCoords K (EuclideanSpace.single (axisIndex q) (1 : ℝ))) = 0 := by
  cases r <;> cases q <;> simp [axisIndex, latticeCoords, pointCoord] at h ⊢

/-- An axis off the coarse planes keeps the old indicator. -/
theorem fderiv_sectorValue_axis_free (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w) {q : Plane}
    (hq : (∃ b p, SameSector (L.refined M).sheets v o b ∧ IsExposed (L.refined M).sheets v b p) →
      ¬OnCoarse M v q) :
    fderiv ℝ (sectorValue K κ (L.refined M).sheets v o) z
      (EuclideanSpace.single (axisIndex q) 1) = 0 := by
  rw [fderiv_sectorValue]
  refine fderiv_sectorFun_eq_zero_of_free ((hac _).refine hM (Layout.mem_refined hM))
    fun r ⟨b, hb, he⟩ => pointCoord_axis_of_ne κ fun e => ?_
  exact hq ⟨b, r, hb, he⟩ (e ▸ Layout.onCoarse_of_isExposed hM he)

/-- Along coarse axes the differential of the new indicator is a nonnegative multiple of that of
the old, in a sector that reaches old sheets. -/
theorem exists_slope_coarse (hM : 0 < M) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w) (hstill : L.IsStillAt M slab v)
    (hexp : ∃ b p, SameSector (L.refined M).sheets v a b ∧
      IsExposed (L.refined M).sheets v b p) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ q, OnCoarse M v q →
      fderiv ℝ (sectorValue K κ (L.split M slab above).sheets v a) z
          (EuclideanSpace.single (axisIndex q) 1) =
        k * fderiv ℝ (sectorValue K κ (L.refined M).sheets v a) z
          (EuclideanSpace.single (axisIndex q) 1) := by
  refine ⟨freeWeight (L.refined M).sheets (L.split M slab above).sheets v a (magnified K κ v z),
    freeWeight_nonneg, fun q hq => ?_⟩
  obtain ⟨b, p, hb, hbp⟩ := hexp
  have hsub : (L.refined M).sheets ⊆ (L.split M slab above).sheets := Layout.subset_split
  rw [fderiv_sectorValue, fderiv_sectorValue]
  by_cases hr : IsReached (L.refined M).sheets v a q
  · exact fderiv_sectorFun_eq_freeWeight_mul hsub
      (fun x y hx hy h => Layout.sameSector_split_of_agree hM hac hstill hx hy h)
      fun r hr' => pointCoord_axis_of_ne κ fun e => hr' (by rw [e]; exact hr)
  · rw [fderiv_sectorFun_eq_zero_of_free ((hac _).refine hM (Layout.mem_refined hM))
      fun r hr' => pointCoord_axis_of_ne κ fun e => hr (by rw [← e]; exact hr'), mul_zero]
    obtain ⟨d, hd⟩ := (hac' v).exists_direction a
    have hd0 : d q = 0 := (hd.1 q).2 fun x hx he => by
      have hne : ¬IsExposed (L.refined M).sheets v x q := fun h =>
        hr ⟨x, hx.of_subset hsub, h⟩
      exact Layout.not_onCoarse_of_added hM hstill hb hbp (hx.of_subset hsub) he hne hq
    rw [fderiv_sectorFun_axis hd fun r hr' => pointCoord_axis_of_ne κ hr', hd0]
    simp

/-- **Along coarse axes the height of the slab follows that of the region.** -/
theorem exists_spaceSlope_coarse (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hunate : ∀ o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hstill : L.IsStillAt M slab v)
    (hu : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K y) - 15 / 16)
    (hn : IsNear v (latticeCoords K z))
    (hU : 7 / 8 < sectorValue K κ (L.refined M).sheets v o z)
    (hexp : ∃ b p, SameSector (L.refined M).sheets v o b ∧
      IsExposed (L.refined M).sheets v b p) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ q, OnCoarse M v q →
      fderiv ℝ (fun y => u (Canon.toSphereThree y)) z (EuclideanSpace.single (axisIndex q) 1) =
        k * fderiv ℝ (sectorValue K κ (L.refined M).sheets v o) z
          (EuclideanSpace.single (axisIndex q) 1) := by
  by_cases hsee : ∃ a, SameSector (L.refined M).sheets v o a ∧ octantCube v a ∈ slab
  · obtain ⟨a, ha, hsa⟩ := hsee
    obtain ⟨k, hk, hd⟩ := exists_slope_slab hM hκ hκ₁ hac hac' hunate hstill hu hn hU ha hsa
    obtain ⟨b, p, hb, hbp⟩ := hexp
    obtain ⟨k', hk', hd'⟩ := exists_slope_coarse (K := K) (κ := κ) (z := z) hM hac hac' hstill
      ⟨b, p, ha.symm.trans hb, hbp⟩
    refine ⟨k * k', mul_nonneg hk hk', fun q hq => ?_⟩
    rw [hd, smul_apply, smul_eq_mul, hd' q hq, ← mul_assoc,
      show sectorValue K κ (L.refined M).sheets v a = sectorValue K κ (L.refined M).sheets v o from
        funext (sectorValue_eq_of_sameSector ha)]
  · push Not at hsee
    exact ⟨0, le_rfl, fun q _ => by rw [fderiv_slab_eq_zero hκ hκ₁ hac' hu hn hU hsee]; simp⟩

/-- Where the height of the slab is not negative it is read in the new sector of the point, whose
cube is in the slab. -/
theorem slabHeight_local (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (h : 15 / 16 ≤ overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K z)) :
    cubeOf K z ∈ slab ∧ overlapFun κ (L.split M slab above).sheets ↑slab (latticeCoords K z) =
      sectorValue K κ (L.split M slab above).sheets (vertexNear K z) (octantOf K z) z := by
  have hR : IsRegion (L.split M slab above).sheets ↑slab := Layout.isRegion_slab
  have hc := mem_closedCube_cubeOf K z
  have hv : IsNear (vertexNear K z) (latticeCoords K z) := isNear_nearestVertex _
  refine ⟨mem_of_lt_overlapFun hκ hac' hR (by linarith) hc, ?_⟩
  obtain ⟨b, -, hF, he⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hac' hR hv (by linarith)
  rw [← sectorValue_eq_magnifyAt] at hF he
  obtain ⟨x, hx, hs⟩ := exists_sameSector_of_mem_closedCube hκ hκ₁ hv hF hc
  rw [he, ← sectorValue_eq_of_octantCube_eq hac' hκ hκ₁ hv hx, sectorValue_eq_of_sameSector hs]

/-- **The height of the region in the refined lattice**, near a point of its side. -/
theorem roundedHeight_local (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w)
    (hH : 0 ≤ roundedHeight N (κ / M) L.sheets c₀ (Canon.toSphereThree z)) :
    z ∈ openRegion N L.sheets c₀ ∧
      15 / 16 ≤ sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) z)
        (octantOf (N * M) z) z ∧
      (fun y => roundedHeight N (κ / M) L.sheets c₀ (Canon.toSphereThree y)) =ᶠ[𝓝 z]
        fun y => sectorValue (N * M) κ (L.refined M).sheets (vertexNear (N * M) z)
          (octantOf (N * M) z) y - 15 / 16 := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hκ' : 0 < κ / M := by positivity
  have hκM : κ / M * M = κ := div_mul_cancel₀ _ hM'.ne'
  have hκ'₁ : κ / M ≤ 1 :=
    (div_le_self hκ.le (by exact_mod_cast hM)).trans hκ₁
  have hmem : z ∈ roundedPart N (κ / M) L.sheets c₀ := by
    rw [← toSphereThree_mem_roundedSide_iff hac hκ' hκ'₁,
      ← setOf_roundedHeight_nonneg hκ' hκ'₁ hac]
    exact hH
  have href := sectorValue_refine (c₀ := c₀) (isExtension_refined (L := L) hM) hac hκ'
    (hκM.trans_le hκ₁) (y := z) (N := N) (.inr rfl)
  rw [hκM] at href
  have hF : 15 / 16 ≤ sectorValue N (κ / M) L.sheets (vertexNear N z) (octantOf N z) z := hmem.2
  refine ⟨roundedPart_subset_openRegion hac hκ' hκ'₁ hmem, href.eq_of_nhds ▸ hF, ?_⟩
  have hv : IsNear (vertexNear N z) (latticeCoords N z) := isNear_nearestVertex _
  filter_upwards [href, ((contDiff_latticeCoords N).continuous.tendsto z).eventually
      (eventually_overlapFun_eq hκ' hκ'₁ hac (isRegion_sameRegion L.sheets c₀) hv
        (o := octantOf N z) hmem.1 (by rw [← sectorValue_eq_magnifyAt]; linarith)),
    (contDiff_sectorValue.continuous.tendsto z).eventually
      (lt_mem_nhds (show (7 / 8 : ℝ) < sectorValue N (κ / M) L.sheets (vertexNear N z)
        (octantOf N z) z by linarith))] with y h₁ h₂ h₃
  rw [roundedHeight_toSphereThree, h₂, h₁, ← sectorValue_eq_magnifyAt, cutoff_of_ge h₃.le, mul_one]

/-- **Purity does not depend on the vertex.**  A weighted face of the other sign in a heavy
sector at a near vertex makes a point impure. -/
theorem not_isPureAt_of_face (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt L.sheets w)
    (hn : IsNear v (latticeCoords K z)) (hU : 7 / 8 < sectorValue K κ L.sheets v o z) {r : Plane}
    (ha : SameSector L.sheets v o a) (he : IsExposed L.sheets v a r)
    (hw : 0 < octantWeight v a (magnified K κ v z))
    (hw' : 0 < octantWeight v (a.flip r) (magnified K κ v z)) {b : Bool}
    (hb : ¬(IsNegFace L.sheets L.neg v a r ↔ b = true)) : ¬IsPureAt K κ L z b := by
  intro hpure
  have hv : IsNear (vertexNear K z) (latticeCoords K z) := isNear_nearestVertex _
  obtain ⟨o', ho', hso⟩ :=
    exists_sameSector_of_mem_closedCube hκ hκ₁ hn hU (mem_closedCube_cubeOf K z)
  have hweight : ∀ {w : Vertex} (x : Octant), IsNear w (latticeCoords K z) →
      cubeWeight (octantCube w x) (shrinkPoint κ (latticeCoords K z)) =
        octantWeight w x (magnified K κ w z) := fun x hx => by
    rw [cubeWeight_octantCube (isNear_shrinkPoint hκ hκ₁ hx), octantWeight_shrinkPoint hκ hκ₁ hx]
    rfl
  obtain ⟨a', ha'⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero (isNear_shrinkPoint hκ hκ₁ hv)
    ((hweight a hn).trans_ne hw.ne')
  obtain ⟨a'', ha''⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero (isNear_shrinkPoint hκ hκ₁ hv)
    ((hweight (a.flip r) hn).trans_ne hw'.ne')
  obtain ⟨hflip, hface⟩ := sameSector_of_octantCube_eq.flip_eq
    (a := a) (b := a.flip r) (p := r) (by simp [Octant.side_flip_self]) ha' ha''
  have hside : a.side r = a'.side r := by
    have e₁ := congrArg (normalCoord r) ha'
    have e₂ := congrArg (normalCoord r) hflip
    simp only [normalCoord_octantCube, Octant.side_flip_self] at e₁ e₂
    cases h₁ : a.side r <;> cases h₂ : a'.side r <;> simp [h₁, h₂] at e₁ e₂ ⊢ <;> omega
  refine hb ?_
  have := hpure a' r (sameSector_of_octantCube_eq (hac _) (hso.symm.trans ha) ho' ha')
    (by simpa only [IsExposed, ← hface] using he)
    (by rwa [← hweight a' hv, ← ha', hweight a hn])
    (by rwa [← hweight (a'.flip r) hv, ← hflip, hweight (a.flip r) hn])
  simpa only [IsNegFace, IsExposed, ← hface, ← hside] using this

/-- **Next to faces of both signs two axes are in the overlap.** -/
theorem exists_two_overlap_axes (hac : ∀ w, IsAcuteAt L.sheets w)
    (hneg : ¬IsPureAt K κ L z true) (hpos : ¬IsPureAt K κ L z false) :
    ∃ s s', s ≠ s' ∧ IsInOverlap K κ z s ∧ IsInOverlap K κ z s' := by
  simp only [IsPureAt, not_forall] at hneg hpos
  obtain ⟨a, p, ha, he, hw, hw', hs⟩ := hneg
  obtain ⟨a', p', ha', he', hu, hu', hs'⟩ := hpos
  rcases eq_or_ne p p' with rfl | hne
  swap
  · exact ⟨p, p', hne, abs_sub_lt_of_octantWeight_pos hw hw',
      abs_sub_lt_of_octantWeight_pos hu hu'⟩
  obtain ⟨d, hd⟩ := (hac _).exists_direction (octantOf K z)
  have e : a.side p = a'.side p := by
    have h := (hd.2 a p ha he).symm.trans (hd.2 a' p ha' he')
    revert h
    cases a.side p <;> cases a'.side p <;> simp
  obtain ⟨q, hq⟩ : ∃ q, a.side q ≠ a'.side q := by
    by_contra! hall
    rw [Octant.ext_side hall] at hs
    simp only [iff_true, Bool.false_eq_true, iff_false, not_not] at hs hs'
    exact hs hs'
  exact ⟨p, q, fun h => hq (h ▸ e), abs_sub_lt_of_octantWeight_pos hw hw',
    abs_sub_lt_of_octantWeight_pos hw (octantWeight_pos_flip hw hu hq)⟩

/-- An axis in the overlap of the coarse lattice is a coarse one at the nearest fine vertex. -/
theorem onCoarse_of_isInOverlap (hM : 0 < M) (hκ : 0 < κ) (hκM : κ * M ≤ 1) {q : Plane}
    (hq : IsInOverlap N κ z q) : OnCoarse M (vertexNear (N * M) z) q := by
  by_contra hd
  have h := quarter_lt_abs (N := N) (y := z) hκ hκM hM (p := q) (by cases q <;> exact hd)
  unfold IsInOverlap at hq
  rw [magnified_sub, abs_lt] at hq
  split_ifs at h <;> linarith

/-- On a face added next to a cube of the slab the side of the other cube gives the sign. -/
theorem Layout.isNegFace_split_iff_of_mem {r : Plane} (ha : octantCube v a ∈ slab)
    (he : IsExposed (L.split M slab above).sheets v a r)
    (hne : ¬IsExposed (L.refined M).sheets v a r) :
    IsNegFace (L.split M slab above).sheets (L.split M slab above).neg v a r ↔
      above (octantCube v (a.flip r)) = false := by
  have hout : octantCube v (a.flip r) ∉ slab := fun h =>
    (Layout.mem_slab_flip_iff (above := above) he hne).1 h ha
  rw [IsNegFace, and_iff_right he, Layout.split_neg_of_notMem hne]
  have hc := cubeOn_octantFace v a r
  have hd := cubeOn_octantFace v (a.flip r) r
  rw [octantFace_flip, Octant.side_flip_self] at hd
  cases hs : a.side r <;> rw [hs] at hc hd <;> simp only [Bool.not_true, Bool.not_false] at hd <;>
    simp [hc, hd, ha, hout]

end FloerLinks.Lattice

end

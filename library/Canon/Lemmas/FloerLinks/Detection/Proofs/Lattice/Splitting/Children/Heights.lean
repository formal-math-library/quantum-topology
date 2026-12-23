/-
Lemmas only: the height of a cut parent and that of its regions off the slab.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Exact
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Wiring
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SheetClose
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.Children.Zone

/-!
# The heights of a parent and of its children

The height of the parent is the rounding of the cubes over the region in the subdivided layout,
that of the children the rounding of those off the slab in the split layout.  The latter is at
most the former where it is not far below zero.  Where the parent's height is positive and the
children's is not, the octants of the old sector off the slab form one new sector of share at
most fifteen sixteenths, whose cut off share is the children's height.

## Main results

* `FloerLinks.Lattice.offSlabFun_eq_of_lt`: the children's rounding in an old sector.
* `FloerLinks.Lattice.exists_childHeights`: the two heights compared.
-/

noncomputable section

open Set Filter Topology Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {N M : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {slab : Finset Vertex}
  {above : Vertex → Bool} {v : Vertex} {o b : Octant} {p : ℝ × ℝ × ℝ}

/-- The cubes over a region form one region of the subdivided layout. -/
theorem setOf_sameRegion_scaled (hM : 0 < M) :
    {c | SameRegion (L.refined M).sheets (Detection.scaled M c₀) c} =
      {c | SameRegion L.sheets c₀ (coarseCube M c)} := by
  ext c
  rw [mem_ofPred_eq, mem_ofPred_eq, Layout.sameRegion_refined_iff hM,
    (Detection.coarseCube_scaled hM c₀).1]

/-- In an old sector of share above seven eighths the other sectors are cut off. -/
theorem cutoff_sectorFun_split_eq_zero (h : 7 / 8 < sectorFun (L.refined M).sheets v o p)
    (hb : ¬SameSector (L.refined M).sheets v o b) :
    cutoff (sectorFun (L.split M slab above).sheets v b p) = 0 := by
  refine cutoff_of_le ?_
  linarith [sectorFun_add_sectorFun_le (p := p) hb,
    sectorFun_le_of_subset (v := v) (o := b) (p := p)
      (Layout.subset_split (L := L) (M := M) (slab := slab) (above := above))]

/-- **The children's rounding in an old sector** of share above seven eighths is the cut off
share of the new sector off the slab. -/
theorem offSlabFun_eq_of_lt (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w)
    (hstill : ∀ v, L.IsStillAt M slab v)
    (hunate : ∀ v o, ∃ Q, IsUnateAt Q v ∧ ∀ a, SameSector (L.refined M).sheets v o a →
      (octantCube v a ∈ slab ↔ octantCube v a ∈ Q))
    (hv : IsNear v p) (h : 7 / 8 < sectorFun (L.refined M).sheets v o (magnifyAt κ v p))
    (hb : SameSector (L.refined M).sheets v o b) (hbs : octantCube v b ∉ slab)
    (hreg : SameRegion L.sheets c₀ (coarseCube M (octantCube v b))) :
    overlapFun κ (L.split M slab above).sheets
        {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab} p =
      sectorFun (L.split M slab above).sheets v b (magnifyAt κ v p) *
        cutoff (sectorFun (L.split M slab above).sheets v b (magnifyAt κ v p)) := by
  classical
  set S' := (L.split M slab above).sheets
  set x := magnifyAt κ v p
  have hacM : IsAcuteAt (L.refined M).sheets v := (hac _).refine hM (Layout.mem_refined hM)
  have hiff := fun a => Layout.sameSector_split_iff (o := b) (a := a) (above := above) hM hacM
    (hunate v) (hstill v)
  rw [overlapFun_eq_sum hκ hκ₁ hac' (Layout.isRegion_notMem_slab hM) hv]
  have hR := Layout.isRegion_notMem_slab (L := L) (M := M) (slab := slab) (above := above)
    (c₀ := c₀) hM
  refine ((Finset.sum_subset (s₁ := sector S' v b) (fun a ha => ?_) fun a ha hn => ?_).symm.trans
    ?_)
  · simp only [Finset.mem_filter]
    exact ⟨Finset.mem_univ a, (hR.mem_iff_of_sameSector (mem_sector.1 ha)).1 ⟨hreg, hbs⟩⟩
  · simp only [Finset.mem_filter] at ha
    rw [cutoff_sectorFun_split_eq_zero h fun hs => hn (mem_sector.2 ((hiff a).2
      ⟨hb.symm.trans hs, iff_of_false ha.2.2 hbs⟩)), mul_zero]
  · rw [sectorFun, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [sectorFun, sector_eq_of_sameSector (mem_sector.1 ha)]

/-- In an old sector in the slab of share above seven eighths the children's rounding is zero. -/
theorem offSlabFun_eq_zero (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac' : ∀ w, IsAcuteAt (L.split M slab above).sheets w) (hv : IsNear v p)
    (h : 7 / 8 < sectorFun (L.refined M).sheets v o (magnifyAt κ v p))
    (hall : ∀ b, SameSector (L.refined M).sheets v o b → octantCube v b ∈ slab) :
    overlapFun κ (L.split M slab above).sheets
        {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab} p = 0 := by
  classical
  rw [overlapFun_eq_sum hκ hκ₁ hac' (Layout.isRegion_notMem_slab hM) hv]
  refine Finset.sum_eq_zero fun a ha => ?_
  simp only [Finset.mem_filter] at ha
  rw [cutoff_sectorFun_split_eq_zero h fun hs => ha.2.2 (hall a hs), mul_zero]

/-- The share times its cut off has a slope that is not negative. -/
theorem deriv_mul_cutoff_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ deriv (fun s => s * cutoff s) t := by
  have hd : DifferentiableAt ℝ cutoff t := contDiff_cutoff.differentiable (by simp) t
  rw [((hasDerivAt_id' t).fun_mul hd.hasDerivAt).deriv]
  exact add_nonneg (mul_nonneg zero_le_one (Real.smoothTransition.nonneg _))
    (mul_nonneg ht monotone_cutoff.deriv_nonneg)

/-- At a point of a rounding the own sector has the share. -/
theorem exists_ownSector {sheets : Set Square} {R : Set Vertex} {K : ℕ} {y : Space} (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (h : 7 / 8 < overlapFun κ sheets R (latticeCoords K y)) :
    cubeOf K y ∈ R ∧
      overlapFun κ sheets R (latticeCoords K y) =
        sectorValue K κ sheets (vertexNear K y) (octantOf K y) y := by
  have hv : IsNear (vertexNear K y) (latticeCoords K y) := isNear_nearestVertex _
  obtain ⟨o, ho, hF, e⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hac hR hv h
  rw [← sectorValue_eq_magnifyAt] at hF e
  obtain ⟨a, ha, hs⟩ :=
    exists_sameSector_of_mem_closedCube hκ hκ₁ hv hF (mem_closedCube_cubeOf K y)
  obtain rfl : a = octantOf K y := octantCube_injective _ ha
  exact ⟨(hR.mem_iff_of_sameSector hs).1 ho, by rw [e, sectorValue_eq_of_sameSector hs]⟩

/-- Near a point of a rounding the rounding function is the share of the own sector. -/
theorem eventually_overlapFun_eq_sectorValue {sheets : Set Square} {R : Set Vertex} {K : ℕ}
    {y : Space} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (hc : cubeOf K y ∈ R)
    (h : 7 / 8 < sectorValue K κ sheets (vertexNear K y) (octantOf K y) y) :
    (fun z => overlapFun κ sheets R (latticeCoords K z)) =ᶠ[𝓝 y]
      sectorValue K κ sheets (vertexNear K y) (octantOf K y) := by
  have hv : IsNear (vertexNear K y) (latticeCoords K y) := isNear_nearestVertex _
  filter_upwards [((contDiff_latticeCoords K).continuous.tendsto y).eventually
      (eventually_overlapFun_eq (o := octantOf K y) hκ hκ₁ hac hR hv hc
        (by rw [← sectorValue_eq_magnifyAt]; linarith)),
    (contDiff_sectorValue.continuous.tendsto y).eventually (lt_mem_nhds h)] with z hz hz'
  rw [sectorValue_eq_magnifyAt] at hz'
  rw [hz, cutoff_of_ge hz'.le, mul_one, sectorValue_eq_magnifyAt]

/-- **The heights of a parent and of its children.**  The height of the regions off the slab of
a split has their roundings as components and is compared with that of the subdivided parent. -/
theorem exists_childHeights (hN : 0 < N) (hM : 0 < M) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt L.sheets w) (hreg : (L.split M slab above).IsRegular)
    (hstill : ∀ v, L.IsStillAt M slab v)
    (hunate : ∀ v o, ∃ Q, IsUnateAt Q v ∧ ∀ a, SameSector (L.refined M).sheets v o a →
      (octantCube v a ∈ slab ↔ octantCube v a ∈ Q)) :
    let K := N * M
    let S := (L.refined M).sheets
    let S' := (L.split M slab above).sheets
    let R := {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab}
    let H := roundedHeight K κ S (Detection.scaled M c₀)
    ∃ u : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0) ∧ u SphereThree.northPole ≠ 0 ∧
      (∀ x, 0 ≤ u x → ∃ c ∈ R, x ∈ roundedSide K κ S' c) ∧
      (∀ c ∈ R, ∃ x₀, 0 ≤ u x₀ ∧
        roundedSide K κ S' c = connectedComponentIn {x | 0 ≤ u x} x₀ ∧
        frontier (roundedSide K κ S' c) =
          connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0} ∧
        ∀ y w, Canon.toSphereThree y ∈ frontier (roundedSide K κ S' c) →
          fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0 →
            fderiv ℝ (sectorValue K κ S' (vertexNear K y) (octantOf K y)) y w = 0) ∧
      (0 < H SphereThree.northPole → 0 < u SphereThree.northPole) ∧
      (∀ x, 0 ≤ u x → 0 ≤ H x ∧ x ∈ closure (Canon.toSphereThree ''
        {y | 0 ≤ H (Canon.toSphereThree y) ∧ cubeOf K y ∉ slab})) ∧
      (∀ x, 0 < u x → 0 < H x) ∧
      (∀ x, u x = 0 → H x = 0 → ∀ᶠ z in 𝓝 x, u z ≤ H z) ∧
      (∀ y, 0 ≤ H (Canon.toSphereThree y) → y ∈ openRegion N L.sheets c₀ ∧
        (fun z => H (Canon.toSphereThree z)) =ᶠ[𝓝 y]
          fun z => sectorValue K κ S (vertexNear K y) (octantOf K y) z - 15 / 16) ∧
      (∀ y, 0 < H (Canon.toSphereThree y) → u (Canon.toSphereThree y) ≤ 0 →
        (∀ b, SameSector S (vertexNear K y) (octantOf K y) b →
          octantCube (vertexNear K y) b ∉ slab →
          let U' := sectorValue K κ S' (vertexNear K y) b
          U' y ≤ 15 / 16 ∧
            (∀ w, fderiv ℝ U' y w = 0 → fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w = 0) ∧
            ∀ w, 0 ≤ fderiv ℝ U' y w → 0 ≤ fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w) ∧
        ((∀ b, SameSector S (vertexNear K y) (octantOf K y) b →
          octantCube (vertexNear K y) b ∈ slab) →
            fderiv ℝ (fun z => u (Canon.toSphereThree z)) y = 0)) ∧
      (∀ y, u (Canon.toSphereThree y) = 0 → cubeOf K y ∉ slab ∧
        sectorValue K κ S' (vertexNear K y) (octantOf K y) y = 15 / 16 ∧
        (fun z => u (Canon.toSphereThree z)) =ᶠ[𝓝 y]
          fun z => sectorValue K κ S' (vertexNear K y) (octantOf K y) z - 15 / 16) := by
  intro K S S' R H
  have hK : 0 < K := Nat.mul_pos hN hM
  have hac' : ∀ w, IsAcuteAt S' w := hreg.acute
  have hacM : ∀ w, IsAcuteAt S w := fun w => (hac _).refine hM (Layout.mem_refined hM)
  have hR : IsRegion S' R := Layout.isRegion_notMem_slab hM
  have hclass := setOf_sameRegion_scaled (L := L) (c₀ := c₀) hM
  have hR₀ : IsRegion S {c | SameRegion L.sheets c₀ (coarseCube M c)} :=
    hclass ▸ isRegion_sameRegion S (Detection.scaled M c₀)
  have hfin : S.Finite := (L.refined M).squares.finite_toSet
  obtain ⟨u, hu, hform, hnorth, hu0, hcover, hcomp⟩ :=
    exists_offSlabHeight (L := L) (c₀ := c₀) (slab := slab) (above := above) hN hM hκ hκ₁ hreg
  replace hform : ∀ y, u (Canon.toSphereThree y) =
      overlapFun κ S' R (latticeCoords K y) - 15 / 16 := hform
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H := contMDiff_roundedHeight hK hκ hκ₁ hacM hfin
  have hHy : ∀ y, H (Canon.toSphereThree y) = overlapFun κ S
      {c | SameRegion L.sheets c₀ (coarseCube M c)} (latticeCoords K y) - 15 / 16 := fun y => by
    rw [show H (Canon.toSphereThree y) = _ from roundedHeight_toSphereThree y, hclass]
  -- where the children's height is not far below zero it is below the parent's
  have hle : ∀ y, -(1 / 16) < u (Canon.toSphereThree y) →
      u (Canon.toSphereThree y) ≤ H (Canon.toSphereThree y) ∧ cubeOf K y ∈ R := fun y hy => by
    rw [hform] at hy ⊢
    obtain ⟨hc, e⟩ := exists_ownSector (K := K) (y := y) hκ hκ₁ hac' hR (by linarith)
    rw [e] at hy ⊢
    have hsub := sectorFun_le_of_subset (v := vertexNear K y) (o := octantOf K y)
      (p := magnified K κ (vertexNear K y) y)
      (Layout.subset_split (L := L) (M := M) (slab := slab) (above := above))
    change sectorValue K κ S' _ _ y ≤ sectorValue K κ S _ _ y at hsub
    refine ⟨?_, hc⟩
    rw [hHy, (eventually_overlapFun_eq_sectorValue hκ hκ₁ hacM hR₀ hc.1
      (by linarith)).eq_of_nhds]
    linarith
  have hpart : ∀ y, 0 ≤ H (Canon.toSphereThree y) → y ∈ openRegion N L.sheets c₀ := fun y hy => by
    have hκM : κ / M * M = κ := div_mul_cancel₀ _ (by exact_mod_cast hM.ne')
    have hκN : κ / M ≤ 1 := (div_le_self hκ.le (by exact_mod_cast hM)).trans hκ₁
    have h0 : 0 < κ / M := div_pos hκ (by exact_mod_cast hM)
    have hside : {x | 0 ≤ H x} = roundedSide N (κ / M) L.sheets c₀ := by
      rw [show {x | 0 ≤ H x} = _ from setOf_roundedHeight_nonneg hκ hκ₁ hacM]
      have := roundedSide_refined (N := N) (M := M) (c := Detection.scaled M c₀) hM hac h0
        (hκM.trans_le hκ₁)
      rwa [hκM, (Detection.coarseCube_scaled hM c₀).1] at this
    exact roundedPart_subset_openRegion hac h0 hκN
      ((toSphereThree_mem_roundedSide_iff hac h0 hκN).1 (hside.le hy))
  have hownH : ∀ y, 0 ≤ H (Canon.toSphereThree y) →
      cubeOf K y ∈ {c | SameRegion L.sheets c₀ (coarseCube M c)} ∧
      H (Canon.toSphereThree y) =
        sectorValue K κ S (vertexNear K y) (octantOf K y) y - 15 / 16 := fun y hy => by
    rw [hHy] at hy ⊢
    obtain ⟨hc, e⟩ := exists_ownSector (K := K) (y := y) hκ hκ₁ hacM hR₀ (by linarith)
    exact ⟨hc, by rw [e]⟩
  have hspace : ∀ x : SphereThree, x ≠ SphereThree.northPole →
      ∃ y, Canon.toSphereThree y = x := fun x hx => by
    have : x ∈ range Canon.toSphereThree := by
      rw [Canon.range_toSphereThree]
      exact hx
    exact this
  have hgood : ∀ x, 0 ≤ u x → x ≠ SphereThree.northPole → 0 ≤ H x ∧
      x ∈ Canon.toSphereThree '' {y | 0 ≤ H (Canon.toSphereThree y) ∧ cubeOf K y ∉ slab} :=
    fun x hx hne => by
      obtain ⟨y, rfl⟩ := hspace x hne
      obtain ⟨h₁, h₂⟩ := hle y (by linarith)
      exact ⟨hx.trans h₁, y, ⟨hx.trans h₁, h₂.2⟩, rfl⟩
  have hpole : ∀ {q : Space → Prop}, (∀ᶠ y in cocompact Space, q y) →
      ∀ F : SphereThree → ℝ, Continuous F → ∀ r, (∀ y, q y → r ≤ F (Canon.toSphereThree y)) →
        r ≤ F SphereThree.northPole := fun hq F hF r hr =>
    ge_of_tendsto ((hF.tendsto _).comp Canon.tendsto_toSphereThree_cocompact) (hq.mono hr)
  have hnorthgood : 0 ≤ u SphereThree.northPole → 0 ≤ H SphereThree.northPole ∧
      SphereThree.northPole ∈ closure (Canon.toSphereThree ''
        {y | 0 ≤ H (Canon.toSphereThree y) ∧ cubeOf K y ∉ slab}) := fun h => by
    have hpos : 0 < u SphereThree.northPole := by
      rcases hnorth with e | e <;> linarith
    have hev : ∀ᶠ y in cocompact Space, 0 < u (Canon.toSphereThree y) :=
      Canon.tendsto_toSphereThree_cocompact.eventually
        (hu.continuous.continuousAt.eventually_const_lt hpos)
    refine ⟨hpole hev H hH.continuous 0 fun y hy =>
      (hgood _ hy.le (Canon.toSphereThree_ne_northPole y)).1, ?_⟩
    exact mem_closure_of_tendsto Canon.tendsto_toSphereThree_cocompact
      (hev.mono fun y hy => (hgood _ hy.le (Canon.toSphereThree_ne_northPole y)).2)
  have hnorthH : H SphereThree.northPole = -(15 / 16) ∨ H SphereThree.northPole = 1 / 16 := by
    classical
    rw [show H SphereThree.northPole = _ from roundedHeight_northPole]
    split_ifs <;> norm_num
  refine ⟨u, hu, hu0, by rcases hnorth with e | e <;> rw [e] <;> norm_num, hcover, hcomp,
    fun h => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hx' => ?_, fun y hy => ?_,
    fun y hy hy' => ?_, fun y hy => ?_⟩
  · obtain ⟨r, hr⟩ := exists_radius_of_sectorValue_lt_one (κ := κ) hK
      (L.split M slab above).squares.finite_toSet
    obtain ⟨r', hr'⟩ : ∃ r' : ℝ, ∀ y, cubeOf K y ∈ slab → ‖y‖ ≤ r' := by
      have hcpt := (slab.finite_toSet.isCompact_biUnion fun c _ => isCompact_closedCube c).image
        (contDiff_latticeSpace (N := K)).continuous
      obtain ⟨r', hr'⟩ := hcpt.isBounded.exists_norm_le
      exact ⟨r', fun y hy => hr' y ⟨latticeCoords K y,
        mem_biUnion hy (mem_closedCube_cubeOf K y), latticeSpace_latticeCoords hK y⟩⟩
    have hev : ∀ᶠ y in cocompact Space, max r r' < ‖y‖ ∧ 0 < H (Canon.toSphereThree y) :=
      (tendsto_norm_cocompact_atTop.eventually_gt_atTop _).and
        (Canon.tendsto_toSphereThree_cocompact.eventually
          (hH.continuous.continuousAt.eventually_const_lt h))
    have h16 : (1 : ℝ) / 16 ≤ u SphereThree.northPole := by
      refine hpole hev u hu.continuous _ fun y ⟨hy, hyH⟩ => ?_
      have hone : sectorValue K κ S' (vertexNear K y) (octantOf K y) y = 1 :=
        le_antisymm (sectorFun_le_one _) (not_lt.1 fun e =>
          ((le_max_left _ _).trans_lt hy).not_ge (hr y e))
      have hc : cubeOf K y ∈ R :=
        ⟨(hownH y hyH.le).1, fun e => ((le_max_right _ _).trans_lt hy).not_ge (hr' y e)⟩
      rw [hform, (eventually_overlapFun_eq_sectorValue hκ hκ₁ hac' hR hc
        (by rw [hone]; norm_num)).eq_of_nhds, hone]
      norm_num
    linarith
  · by_cases hne : x = SphereThree.northPole
    · subst hne
      exact hnorthgood hx
    · exact ⟨(hgood x hx hne).1, subset_closure (hgood x hx hne).2⟩
  · by_cases hne : x = SphereThree.northPole
    · subst hne
      rcases hnorthH with e | e
      · linarith [(hnorthgood hx.le).1]
      · rw [e]; norm_num
    · obtain ⟨y, rfl⟩ := hspace x hne
      exact hx.trans_le (hle y (by linarith)).1
  · have hne : x ≠ SphereThree.northPole := fun e => by
      rw [e] at hx
      rcases hnorth with e' | e' <;> rw [e'] at hx <;> norm_num at hx
    filter_upwards [isOpen_compl_singleton.mem_nhds hne,
      hu.continuous.continuousAt.eventually_const_lt
        (show -(1 / 16 : ℝ) < u x by rw [hx]; norm_num)] with z hz hz'
    obtain ⟨y, rfl⟩ := hspace z hz
    exact (hle y hz').1
  · obtain ⟨hc, e⟩ := hownH y hy
    refine ⟨hpart y hy, ?_⟩
    filter_upwards [eventually_overlapFun_eq_sectorValue hκ hκ₁ hacM hR₀ hc
      (by linarith)] with z hz
    rw [hHy, hz]
  · obtain ⟨hc, e⟩ := hownH y hy.le
    have hv : IsNear (vertexNear K y) (latticeCoords K y) := isNear_nearestVertex _
    have hnear : ∀ᶠ z in 𝓝 y, IsNear (vertexNear K y) (latticeCoords K z) ∧
        7 / 8 < sectorFun S (vertexNear K y) (octantOf K y)
          (magnifyAt κ (vertexNear K y) (latticeCoords K z)) :=
      (eventually_isNear_latticeCoords hv).and
        ((contDiff_sectorValue.continuous.tendsto y).eventually (lt_mem_nhds (by linarith)))
    have hregb : ∀ b, SameSector S (vertexNear K y) (octantOf K y) b →
        SameRegion L.sheets c₀ (coarseCube M (octantCube (vertexNear K y) b)) := fun b hb =>
      (hR₀.mem_iff_of_sameSector hb).1 hc
    refine ⟨fun b hb hbs => ?_, fun hall => ?_⟩
    · intro U'
      have hev : (fun z => u (Canon.toSphereThree z)) =ᶠ[𝓝 y]
          fun z => U' z * cutoff (U' z) - 15 / 16 := by
        filter_upwards [hnear] with z hz
        rw [hform, offSlabFun_eq_of_lt hM hκ hκ₁ hac hac' hstill hunate hz.1 hz.2 hb hbs
          (hregb b hb), ← sectorValue_eq_magnifyAt]
      have hU : U' y ≤ 15 / 16 := by
        by_contra! hlt
        have := hev.eq_of_nhds
        rw [cutoff_of_ge (by linarith), mul_one] at this
        linarith
      have hd : ∀ w, fderiv ℝ (fun z => u (Canon.toSphereThree z)) y w =
          deriv (fun s => s * cutoff s) (U' y) * fderiv ℝ U' y w := fun w => by
        have hψ : HasDerivAt (fun s => s * cutoff s) (deriv (fun s => s * cutoff s) (U' y))
            (U' y) :=
          ((differentiableAt_id.mul (contDiff_cutoff.differentiable (by simp) _)) :
            DifferentiableAt ℝ (fun s => s * cutoff s) (U' y)).hasDerivAt
        have hU' : HasFDerivAt U' (fderiv ℝ U' y) y :=
          ((contDiff_sectorValue.differentiable (by simp)) y).hasFDerivAt
        rw [hev.fderiv_eq, fderiv_sub_const,
          show (fun z => U' z * cutoff (U' z)) = (fun s => s * cutoff s) ∘ U' from rfl,
          (hψ.comp_hasFDerivAt y hU').fderiv, smul_apply, smul_eq_mul]
      exact ⟨hU, fun w hw => by rw [hd, hw, mul_zero], fun w hw => by
        rw [hd]; exact mul_nonneg (deriv_mul_cutoff_nonneg (sectorFun_nonneg _)) hw⟩
    · rw [(show (fun z => u (Canon.toSphereThree z)) =ᶠ[𝓝 y] fun _ => -(15 / 16 : ℝ) by
        filter_upwards [hnear] with z hz
        rw [hform, offSlabFun_eq_zero hM hκ hκ₁ hac' hz.1 hz.2 hall]
        norm_num).fderiv_eq]
      exact fderiv_const_apply _
  · rw [hform] at hy
    obtain ⟨hc, e⟩ := exists_ownSector (K := K) (y := y) hκ hκ₁ hac' hR (by linarith)
    rw [e] at hy
    refine ⟨hc.2, by linarith, ?_⟩
    filter_upwards [eventually_overlapFun_eq_sectorValue hκ hκ₁ hac' hR hc
      (by linarith)] with z hz
    rw [hform, hz]

end FloerLinks.Lattice

end

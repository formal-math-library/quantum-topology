/-
Lemmas only: the regions of a layout split by a slab.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitLayout
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Components

/-!
# The regions of a split layout

In a layout split by a slab the sheets are the old ones and the squares between the slab and the
other cubes.  So the regions after the split are the classes in the slab and off it under the
steps across no old sheet.  Above and below the slab may meet away from it, so they are one class
where they do.  A rounding of fewer cubes is the part of a rounding over them.

## Main results

* `FloerLinks.Lattice.Layout.isRegionStep_split_iff`: the steps after the split.
* `FloerLinks.Lattice.Layout.isRegion_notMem_slab`: the old region off the slab.
* `FloerLinks.Lattice.mem_rounding_subset_iff`: a rounding of fewer cubes.
-/

open Grid.Cubical

namespace FloerLinks.Lattice

variable {κ : ℝ} {sheets : Set Square} {R R' : Set Vertex}

/-- A rounding of fewer cubes is the part of the rounding over those cubes. -/
theorem mem_rounding_subset_iff (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (hR' : IsRegion sheets R') (hsub : R' ⊆ R) {p : ℝ × ℝ × ℝ} :
    p ∈ rounding κ sheets R' ↔ p ∈ rounding κ sheets R ∧ cubeAt p ∈ R' := by
  have hv := isNear_shrinkPoint hκ hκ₁ (isNear_nearestVertex p)
  refine ⟨fun (h : 15 / 16 ≤ roundFun sheets R' (shrinkPoint κ p)) => ?_, fun ⟨h, hc⟩ => ?_⟩
  · obtain ⟨o, ho, hF, e⟩ := exists_sector_of_lt hac hR' hv (lt_of_lt_of_le (by norm_num) h)
    exact ⟨h.trans (e.trans (roundFun_eq_sectorFun hac hR hv (hsub ho) hF.le).symm).le,
      mem_of_lt_roundFun hac hR' (lt_of_lt_of_le (by norm_num) h)
        (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt p))⟩
  · replace h : 15 / 16 ≤ roundFun sheets R (shrinkPoint κ p) := h
    obtain ⟨o, -, hF, e⟩ := exists_sector_of_lt hac hR hv (lt_of_lt_of_le (by norm_num) h)
    obtain ⟨a, ha, hs⟩ := exists_octant_of_mem_closedCube hv hF
      (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt p))
    have ho : octantCube (nearestVertex p) o ∈ R' := (hR'.mem_iff_of_sameSector hs).2 (ha ▸ hc)
    exact h.trans (e.trans (roundFun_eq_sectorFun hac hR' hv ho hF.le).symm).le

namespace Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₀ c c' : Vertex}

/-- The subdivided sheets as a set. -/
theorem refined_sheets (hM : 0 < M) : (L.refined M).sheets = subsheets M L.sheets :=
  Set.ext fun s => mem_refined hM s

/-- The split layout keeps the subdivided sheets. -/
theorem subset_split : (L.refined M).sheets ⊆ (L.split M slab above).sheets :=
  fun _ h => mem_split.2 (.inl h)

/-- The regions of the refined layout are over those of the layout. -/
theorem sameRegion_refined_iff (hM : 0 < M) :
    SameRegion (L.refined M).sheets c c' ↔
      SameRegion L.sheets (coarseCube M c) (coarseCube M c') := by
  rw [refined_sheets hM]
  exact sameRegion_subsheets_iff hM

/-- The slab is a region of the split layout. -/
theorem isRegion_slab : IsRegion (L.split M slab above).sheets ↑slab := fun s hs => by
  rw [mem_split, not_or, not_ne_iff, decide_eq_decide] at hs
  exact hs.2

/-- The cubes over the old region are a region of the split layout. -/
theorem isRegion_coarse (hM : 0 < M) :
    IsRegion (L.split M slab above).sheets
      {c | SameRegion L.sheets c₀ (coarseCube M c)} := fun s hs => by
  have h : IsRegionStep (L.refined M).sheets (s.cubeOn true) (s.cubeOn false) :=
    ⟨s, fun h => hs (subset_split h), true, rfl, rfl⟩
  have h₁ := (sameRegion_refined_iff hM).1 (Relation.ReflTransGen.single h)
  exact ⟨fun hc => hc.trans h₁, fun hc => hc.trans h₁.symm⟩

/-- The old region off the slab is a region of the split layout. -/
theorem isRegion_notMem_slab (hM : 0 < M) :
    IsRegion (L.split M slab above).sheets
      {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ c ∉ slab} := fun s hs =>
  and_congr (isRegion_coarse hM s hs) (not_congr (isRegion_slab s hs))

/-- A step of the split layout is a step across no old sheet that stays in the slab or off it. -/
theorem isRegionStep_split_iff :
    IsRegionStep (L.split M slab above).sheets c c' ↔
      IsRegionStep (L.refined M).sheets c c' ∧ (c ∈ slab ↔ c' ∈ slab) := by
  constructor
  · rintro ⟨s, hs, up, rfl, rfl⟩
    refine ⟨⟨s, fun h => hs (subset_split h), up, rfl, rfl⟩, ?_⟩
    cases up
    exacts [(isRegion_slab s hs).symm, isRegion_slab s hs]
  · rintro ⟨⟨s, hs, up, rfl, rfl⟩, he⟩
    refine ⟨s, ?_, up, rfl, rfl⟩
    rw [mem_split, not_or, not_ne_iff, decide_eq_decide]
    refine ⟨hs, ?_⟩
    cases up
    exacts [he.symm, he]

/-- A region after the split is in the slab or off it. -/
theorem mem_slab_iff_of_sameRegion (h : SameRegion (L.split M slab above).sheets c c') :
    c' ∈ slab ↔ c ∈ slab := by
  induction h with
  | refl => rfl
  | tail _ hab ih => exact (isRegionStep_split_iff.1 hab).2.symm.trans ih

end Layout

end FloerLinks.Lattice

/-
Lemmas only: segments in the rounding of a region.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Layout
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Paths in a rounding

Every point of a rounding is joined in it by a segment to the centre of a cube of the region in
the sector of the point, and centres of neighbours across no sheet by a segment.  So centres of
cubes in one class under the steps off the sheets are joined in the rounding.

## Main results

* `FloerLinks.Lattice.exists_segment_subset_rounding`: segments to centres.
* `FloerLinks.Lattice.joinedIn_centre`: centres of one class are joined.
-/

open Grid.Cubical Finset

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {v : Vertex} {o o' : Octant}
  {p p' : ℝ × ℝ × ℝ} {c c' : Vertex} {κ : ℝ}

/-- A region contains the cubes of the regions of its cubes. -/
theorem IsRegion.mem_of_sameRegion (hR : IsRegion sheets R) (h : SameRegion sheets c c')
    (hc : c ∈ R) : c' ∈ R := by
  induction h with
  | refl => exact hc
  | tail _ hab ih =>
    obtain ⟨s, hs, up, rfl, rfl⟩ := hab
    cases up
    exacts [(hR s hs).2 ih, (hR s hs).1 ih]

/-- The cubes of one region between the sheets are a region. -/
theorem isRegion_sameRegion (sheets : Set Square) (c : Vertex) :
    IsRegion sheets {c' | SameRegion sheets c c'} := fun s hs =>
  ⟨fun h => h.tail ⟨s, hs, true, rfl, rfl⟩, fun h => h.tail ⟨s, hs, false, rfl, rfl⟩⟩

/-- The centre lies in its cube. -/
theorem centre_mem_closedCube (c : Vertex) : centre c ∈ closedCube c := fun q => by
  cases q <;> simp [centre, pointCoord, normalCoord] <;> norm_num

/-- Closed cubes are closed. -/
theorem isClosed_closedCube (c : Vertex) : IsClosed (closedCube c) := by
  simp only [closedCube, Set.ofPred_forall]
  exact isClosed_iInter fun q =>
    (isClosed_le continuous_const (contDiff_pointCoord q).continuous).inter
    (isClosed_le (contDiff_pointCoord q).continuous continuous_const)

/-- Centres of the cubes of a region lie in its rounding. -/
theorem centre_mem_rounding (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R)
    (hc : c ∈ R) : centre c ∈ rounding κ sheets R := by
  show (15 / 16 : ℝ) ≤ _
  rw [overlapFun_centre hκ hκ₁ hac hR hc]
  norm_num

/-- **Segments to centres.** A point of the rounding is joined in it by a segment to the centre
of a cube of the region in one region between the sheets with the cubes of the point. -/
theorem exists_segment_subset_rounding (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (hp : p ∈ rounding κ sheets R) :
    ∃ c ∈ R, segment ℝ p (centre c) ⊆ rounding κ sheets R ∧
      SameRegion sheets c (cubeAt p) := by
  set v := nearestVertex p with hv
  have hn : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 2 := abs_sub_nearestVertex p
  obtain ⟨o, ho, hF, heq⟩ := exists_sector_of_lt_overlapFun hκ hκ₁ hac hR (isNear_nearestVertex p)
    (lt_of_lt_of_le (by norm_num) hp)
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  let a : Octant := (decide (d .yz = -1), decide (d .xz = -1), decide (d .xy = -1))
  have ha : ∀ q, a.side q = decide (d q = -1) := fun q => by cases q <;> rfl
  set z := centre (octantCube v a)
  have hz : ∀ q, pointCoord q z - normalCoord q v =
      if d q = -1 then (1 / 2 : ℝ) else -1 / 2 := fun q => by
    have e : pointCoord q z = (normalCoord q (octantCube v a) : ℝ) + 1 / 2 := by cases q <;> rfl
    rw [e, normalCoord_octantCube, ha]
    by_cases h : d q = -1
    · simp [h]
    · simp [h]
      ring
  have he : ∀ q, pointCoord q (z - p) * d q ≤ 0 := fun q => by
    have e : pointCoord q (z - p) = pointCoord q z - pointCoord q p := by cases q <;> rfl
    have h₁ := hz q
    obtain ⟨h₂, h₃⟩ := abs_le.1 (hn q)
    rcases eq_or_ne (d q) 0 with h0 | h0
    · simp [h0]
    · obtain ⟨o', hs, hx⟩ : ∃ o', SameSector sheets v o o' ∧ IsExposed sheets v o' q := by
        by_contra! hne
        exact h0 ((hd.1 q).2 hne)
      rw [hd.2 o' q hs hx] at h₁ ⊢
      cases hside : o'.side q <;> simp [e, hside] at h₁ ⊢ <;> linarith
  have hline : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsNear v (p + t • (z - p)) ∧
        15 / 16 ≤ sectorFun sheets v o (magnifyAt κ v (p + t • (z - p))) := by
    intro t h0 h1
    refine ⟨fun q => ?_, ?_⟩
    · have e : pointCoord q (p + t • (z - p)) - normalCoord q v =
          (1 - t) * (pointCoord q p - normalCoord q v) +
            t * (pointCoord q z - normalCoord q v) := by
        rw [pointCoord_add_smul, show pointCoord q (z - p) = pointCoord q z - pointCoord q p by
          cases q <;> rfl]
        ring
      have hzq : |pointCoord q z - normalCoord q v| ≤ 1 / 2 := by
        rw [hz]; split_ifs <;> norm_num
      rw [e]
      refine lt_of_le_of_lt (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 h1)]
      nlinarith [mul_le_mul_of_nonneg_left hzq h0,
        mul_le_mul_of_nonneg_left (hn q) (sub_nonneg.2 h1)]
    · have e : magnifyAt κ v (p + t • (z - p)) = magnifyAt κ v p + t • (κ⁻¹ • (z - p)) := by
        refine ext_pointCoord fun q => ?_
        rw [magnifyAt, pointCoord_ofCoord, pointCoord_add_smul, pointCoord_add_smul, magnifyAt,
          pointCoord_ofCoord, show pointCoord q (κ⁻¹ • (z - p)) = κ⁻¹ * pointCoord q (z - p) by
            cases q <;> rfl, div_eq_mul_inv, div_eq_mul_inv]
        ring
      rw [e]
      refine le_trans ?_ (sectorFun_le_sectorFun_add hd _ (fun q => ?_) h0)
      · rw [zero_smul, add_zero, ← heq]
        exact hp
      · rw [show pointCoord q (κ⁻¹ • (z - p)) = κ⁻¹ * pointCoord q (z - p) by cases q <;> rfl,
          mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hκ.le) (he q)
  have hseg : segment ℝ p z ⊆ rounding κ sheets R := by
    rw [segment_eq_image']
    rintro y ⟨t, ht, rfl⟩
    obtain ⟨hy, hy'⟩ := hline t ht.1 ht.2
    refine hy'.trans_eq ?_
    rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hy ho (by linarith), cutoff_of_ge (by linarith), mul_one]
  obtain ⟨hz₁, hz₂⟩ := hline 1 zero_le_one le_rfl
  rw [one_smul, add_sub_cancel, ← sectorFun_shrinkPoint hκ hκ₁ (by simpa using hz₁)] at hz₂
  rw [one_smul, add_sub_cancel] at hz₁
  rw [← sectorFun_shrinkPoint hκ hκ₁ (isNear_nearestVertex p)] at hF
  obtain ⟨b, hb, hsb⟩ := exists_octant_of_mem_closedCube (isNear_shrinkPoint hκ hκ₁ hz₁)
    (show 7 / 8 < sectorFun sheets v o (shrinkPoint κ z) by linarith)
    (shrinkPoint_mem_closedCube hκ (centre_mem_closedCube (octantCube v a)))
  obtain ⟨b', hb', hsb'⟩ := exists_octant_of_mem_closedCube
    (isNear_shrinkPoint hκ hκ₁ (isNear_nearestVertex p)) hF
    (shrinkPoint_mem_closedCube hκ (mem_closedCube_cubeAt p))
  refine ⟨_, hb ▸ (hR.mem_iff_of_sameSector hsb).1 ho, hseg, ?_⟩
  rw [hb, hb']
  exact SameSector.sameRegion (hsb.symm.trans hsb')

/-- The segment between the centres on both sides of a free square lies in the rounding. -/
theorem segment_centre_subset_rounding (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) {s : Square} (hs : s ∉ sheets) (hc : s.cubeOn true ∈ R) :
    segment ℝ (centre (s.cubeOn true)) (centre (s.cubeOn false)) ⊆ rounding κ sheets R := by
  set v := s.base
  set a : Octant := (true, true, true) with ha
  have e₁ : octantCube v a = s.cubeOn true := by simp [v, a, octantCube, Square.cubeOn]
  have e₃ : octantFace v a s.plane = s := by
    obtain ⟨⟨x, y, z⟩, P⟩ := s
    cases P <;> simp [v, a, octantFace]
  have hflip : SameSector sheets v a (a.flip s.plane) :=
    SameSector.flip (by rwa [IsExposed, e₃])
  rw [segment_eq_image']
  rintro y ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
  set y := centre (s.cubeOn true) + t • (centre (s.cubeOn false) - centre (s.cubeOn true))
  have hy : ∀ q, pointCoord q y - normalCoord q v =
      if q = s.plane then 1 / 2 - t else (1 / 2 : ℝ) := fun q => by
    obtain ⟨⟨x₀, y₀, z₀⟩, P⟩ := s
    cases P <;> cases q <;>
      simp [y, v, centre, pointCoord, normalCoord, Square.cubeOn, Plane.normal] <;> ring
  have hn : IsNear v y := fun q => by
    rw [hy, abs_lt]
    split_ifs <;> constructor <;> linarith
  have hF : 1 ≤ sectorFun sheets v a (magnifyAt κ v y) := by
    have hsub : ({a, a.flip s.plane} : Finset Octant) ⊆ sector sheets v a := fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact mem_sector_self
      · exact mem_sector.2 (Finset.mem_singleton.1 hb ▸ hflip)
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub
      fun b _ _ => octantWeight_nonneg v b (magnifyAt κ v y))
    rw [sum_pair fun e => by
      simpa using congrArg (fun b : Octant => b.side s.plane) e]
    have hone : ∀ q ∈ planes.erase s.plane,
        step (pointCoord q (magnifyAt κ v y) - normalCoord q v) = 1 := fun q hq => by
      rw [magnifyAt, pointCoord_ofCoord, add_sub_cancel_left, hy, if_neg (ne_of_mem_erase hq)]
      exact step_of_ge (by rw [le_div_iff₀ hκ]; linarith)
    have hside : ∀ q, a.side q = true := fun q => by cases q <;> rfl
    rw [octantWeight, octantWeight, ← mul_prod_erase _ _ (mem_planes s.plane),
      ← mul_prod_erase _ _ (mem_planes s.plane), prod_eq_one fun q hq => ?_,
      prod_eq_one fun q hq => ?_, mul_one, mul_one, Octant.side_flip_self, sideWeight_add]
    · rw [Octant.side_flip_of_ne _ (ne_of_mem_erase hq), hside]
      exact hone q hq
    · rw [hside]
      exact hone q hq
  show (15 / 16 : ℝ) ≤ _
  rw [overlapFun_eq_of_lt hκ hκ₁ hac hR hn (e₁ ▸ hc) (by linarith), cutoff_of_ge (by linarith),
    mul_one]
  linarith

/-- The centres of cubes in one region between the sheets are joined in the rounding. -/
theorem joinedIn_centre (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R)
    (h : SameRegion sheets c c') (hc : c ∈ R) :
    JoinedIn (rounding κ sheets R) (centre c) (centre c') := by
  induction h with
  | refl => exact JoinedIn.refl (centre_mem_rounding hκ hκ₁ hac hR hc)
  | @tail a b hca hab ih =>
    refine ih.trans ?_
    have ha := hR.mem_of_sameRegion hca hc
    obtain ⟨s, hs, up, rfl, rfl⟩ := hab
    cases up
    · exact (JoinedIn.of_segment_subset
        (segment_centre_subset_rounding hκ hκ₁ hac hR hs ((hR s hs).2 ha))).symm
    · exact JoinedIn.of_segment_subset (segment_centre_subset_rounding hκ hκ₁ hac hR hs ha)

/-- The rounding of one region between the sheets is path connected. -/
theorem isPathConnected_rounding (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R)
    (hc : c ∈ R) (hlink : ∀ c' ∈ R, SameRegion sheets c c') :
    IsPathConnected (rounding κ sheets R) := by
  refine ⟨centre c, centre_mem_rounding hκ hκ₁ hac hR hc, fun {y} hy => ?_⟩
  obtain ⟨c', hc', hseg, -⟩ := exists_segment_subset_rounding hκ hκ₁ hac hR hy
  exact (joinedIn_centre hκ hκ₁ hac hR (hlink c' hc') hc).trans
    (JoinedIn.of_segment_subset hseg).symm

end FloerLinks.Lattice

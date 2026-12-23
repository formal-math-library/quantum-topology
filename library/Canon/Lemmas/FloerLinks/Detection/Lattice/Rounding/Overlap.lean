/-
Lemmas only: the roundings of a region for narrower overlaps.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Function
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Roundings with narrow overlaps

For an overlap `κ ≤ 1` a point is moved away from its nearest vertex by the factor `1 / κ`, no
further than the middle of its cube on each axis.  The rounding function there is, near each
vertex, the cut-off weight of a sector in the coordinates magnified about the vertex, so it keeps
all properties of the rounding function.

## Main results

* `FloerLinks.Lattice.eventually_overlapFun_eq`: the local form.
* `FloerLinks.Lattice.fderiv_overlapFun_ne_zero`: the levels are regular.
* `FloerLinks.Lattice.mem_of_lt_overlapFun`: above `7/8` only cubes of the region.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The point with the given coordinates. -/
def ofCoord (f : Plane → ℝ) : ℝ × ℝ × ℝ := (f .yz, f .xz, f .xy)

/-- The coordinates of the point with given coordinates. -/
@[simp] theorem pointCoord_ofCoord (f : Plane → ℝ) (q : Plane) :
    pointCoord q (ofCoord f) = f q := by
  cases q <;> rfl

/-- A point is given by its coordinates. -/
theorem ext_pointCoord {p p' : ℝ × ℝ × ℝ} (h : ∀ q, pointCoord q p = pointCoord q p') : p = p' :=
  Prod.ext (h .yz) (Prod.ext (h .xz) (h .xy))

/-- A coordinate magnified about the nearest lattice point, up to the middle of its cell. -/
def shrinkCoord (κ x : ℝ) : ℝ :=
  ⌊x + 1 / 2⌋ + max (-1 / 2) (min (1 / 2) ((x - ⌊x + 1 / 2⌋) / κ))

/-- A point magnified about its nearest vertex, up to the middle of its cube on each axis. -/
def shrinkPoint (κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ofCoord fun q => shrinkCoord κ (pointCoord q p)

/-- The coordinates magnified about a vertex. -/
def magnifyAt (κ : ℝ) (v : Vertex) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ofCoord fun q => normalCoord q v + (pointCoord q p - normalCoord q v) / κ

/-- The rounding function with overlap `κ`. -/
def overlapFun (κ : ℝ) (sheets : Set Square) (R : Set Vertex) (p : ℝ × ℝ × ℝ) : ℝ :=
  roundFun sheets R (shrinkPoint κ p)

/-- The rounding of a region with overlap `κ`. -/
def rounding (κ : ℝ) (sheets : Set Square) (R : Set Vertex) : Set (ℝ × ℝ × ℝ) :=
  {p | 15 / 16 ≤ overlapFun κ sheets R p}

variable {κ : ℝ} {sheets : Set Square} {R : Set Vertex} {v : Vertex} {o o' : Octant}
  {p : ℝ × ℝ × ℝ}

/-- Near a lattice point the shrunk coordinate is near it and has the step of the magnified one. -/
theorem shrinkCoord_spec (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {x : ℝ} {n : ℤ} (h : |x - n| < 3 / 4) :
    |shrinkCoord κ x - n| < 3 / 4 ∧ step (shrinkCoord κ x - n) = step ((x - n) / κ) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have f₁ := Int.floor_le (x + 1 / 2)
  have f₂ := Int.lt_floor_add_one (x + 1 / 2)
  set m := ⌊x + 1 / 2⌋ with hm
  have clampLe : ∀ t : ℝ, max (-1 / 2) (min (1 / 2) t) ≤ 1 / 2 := fun t =>
    max_le (by norm_num) (min_le_left _ _)
  have leClamp : ∀ t : ℝ, (-1 / 2 : ℝ) ≤ max (-1 / 2) (min (1 / 2) t) := fun t => le_max_left _ _
  have hcases : m = n ∨ m = n + 1 ∨ m = n - 1 := by
    have e₁ : (n : ℝ) - 2 < m := by linarith
    have e₂ : (m : ℝ) < n + 2 := by linarith
    have e₁' : n - 2 < m := by exact_mod_cast e₁
    have e₂' : m < n + 2 := by exact_mod_cast e₂
    omega
  rcases hcases with e | e | e
  · rw [shrinkCoord, ← hm, e, add_sub_cancel_left]
    refine ⟨abs_lt.2 ⟨by linarith [leClamp ((x - n) / κ)], by linarith [clampLe ((x - n) / κ)]⟩, ?_⟩
    rcases le_total ((x - n) / κ) (-1 / 2) with h' | h'
    · rw [min_eq_right (by linarith), max_eq_left h', step_of_le (by norm_num),
        step_of_le (by linarith)]
    · rcases le_total (1 / 2) ((x - n) / κ) with h'' | h''
      · rw [min_eq_left h'', max_eq_right (by norm_num), step_of_ge (by norm_num),
          step_of_ge (by linarith)]
      · rw [min_eq_right h'', max_eq_right h']
  · have ec : (m : ℝ) = n + 1 := by rw [e]; push_cast; ring
    have hneg : x - m < -1 / 4 := by linarith
    have ht : (x - m) / κ ≤ x - m := by
      rw [div_le_iff₀ hκ]; nlinarith
    have hlt : max (-1 / 2) (min (1 / 2) ((x - m) / κ)) < (-1 / 4 : ℝ) :=
      max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [shrinkCoord, ← hm]
    refine ⟨abs_lt.2 ⟨by linarith [leClamp ((x - m) / κ)], by linarith⟩, ?_⟩
    rw [step_of_ge (by linarith [leClamp ((x - m) / κ)]),
      step_of_ge (le_trans (show (1 / 4 : ℝ) ≤ x - n by linarith) ?_)]
    rw [le_div_iff₀ hκ]; nlinarith
  · have ec : (m : ℝ) = n - 1 := by rw [e]; push_cast; ring
    have hpos : 1 / 4 < x - m := by linarith
    have ht : x - m ≤ (x - m) / κ := by
      rw [le_div_iff₀ hκ]; nlinarith
    have hgt : (1 / 4 : ℝ) < max (-1 / 2) (min (1 / 2) ((x - m) / κ)) :=
      lt_of_lt_of_le (lt_min (by norm_num) (by linarith)) (le_max_right _ _)
    rw [shrinkCoord, ← hm]
    refine ⟨abs_lt.2 ⟨by linarith, by linarith [clampLe ((x - m) / κ)]⟩, ?_⟩
    rw [step_of_le (by linarith [clampLe ((x - m) / κ)]),
      step_of_le (le_trans ?_ (show x - n ≤ (-1 / 4 : ℝ) by linarith))]
    rw [div_le_iff₀ hκ]; nlinarith

/-- Shrinking keeps the cells. -/
theorem shrinkCoord_mem_cell (hκ : 0 < κ) {x : ℝ} {i : ℤ} (h₁ : (i : ℝ) ≤ x) (h₂ : x ≤ i + 1) :
    (i : ℝ) ≤ shrinkCoord κ x ∧ shrinkCoord κ x ≤ i + 1 := by
  have f₁ := Int.floor_le (x + 1 / 2)
  have f₂ := Int.lt_floor_add_one (x + 1 / 2)
  have hcases : ⌊x + 1 / 2⌋ = i ∨ ⌊x + 1 / 2⌋ = i + 1 := by
    have e₁ : (i : ℝ) - 1 < ⌊x + 1 / 2⌋ := by linarith
    have e₂ : (⌊x + 1 / 2⌋ : ℝ) < i + 2 := by linarith
    have e₁' : i - 1 < ⌊x + 1 / 2⌋ := by exact_mod_cast e₁
    have e₂' : ⌊x + 1 / 2⌋ < i + 2 := by exact_mod_cast e₂
    omega
  rw [shrinkCoord]
  rcases hcases with e | e
  · rw [e]
    have h0 : 0 ≤ (x - i) / κ := div_nonneg (by linarith) hκ.le
    have : 0 ≤ max (-1 / 2 : ℝ) (min (1 / 2) ((x - i) / κ)) :=
      le_max_of_le_right (le_min (by norm_num) h0)
    have := max_le (show (-1 / 2 : ℝ) ≤ 1 / 2 by norm_num) (min_le_left (1 / 2) ((x - i) / κ))
    constructor <;> linarith
  · rw [e]
    push_cast
    have h0 : (x - (i + 1)) / κ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hκ.le
    have := max_le (show (-1 / 2 : ℝ) ≤ 0 by norm_num) ((min_le_right (1 / 2) _).trans h0)
    have := le_max_left (-1 / 2 : ℝ) (min (1 / 2) ((x - (i + 1)) / κ))
    constructor <;> linarith

/-- A point near a vertex is shrunk near it. -/
theorem isNear_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (h : IsNear v p) :
    IsNear v (shrinkPoint κ p) := fun q => by
  rw [shrinkPoint, pointCoord_ofCoord]
  exact (shrinkCoord_spec hκ hκ₁ (h q)).1

/-- Shrinking keeps the closed cubes. -/
theorem shrinkPoint_mem_closedCube (hκ : 0 < κ) {c : Vertex} (h : p ∈ closedCube c) :
    shrinkPoint κ p ∈ closedCube c := fun q => by
  rw [shrinkPoint, pointCoord_ofCoord]
  exact shrinkCoord_mem_cell hκ (h q).1 (h q).2

/-- Near a vertex a shrunk point has the weights of the magnified one. -/
theorem octantWeight_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (h : IsNear v p) (o : Octant) :
    octantWeight v o (shrinkPoint κ p) = octantWeight v o (magnifyAt κ v p) :=
  prod_congr rfl fun q _ => by
    rw [shrinkPoint, magnifyAt, pointCoord_ofCoord, pointCoord_ofCoord, add_sub_cancel_left]
    simp only [sideWeight, (shrinkCoord_spec hκ hκ₁ (h q)).2]

/-- Near a vertex a shrunk point has the sector weights of the magnified one. -/
theorem sectorFun_shrinkPoint (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (h : IsNear v p) (o : Octant) :
    sectorFun sheets v o (shrinkPoint κ p) = sectorFun sheets v o (magnifyAt κ v p) :=
  sum_congr rfl fun a _ => octantWeight_shrinkPoint hκ hκ₁ h a

/-- Magnifying is smooth. -/
theorem contDiff_magnifyAt (κ : ℝ) (v : Vertex) : ContDiff ℝ ∞ (magnifyAt κ v) := by
  have h : ∀ q, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ =>
      (normalCoord q v : ℝ) + (pointCoord q p - normalCoord q v) / κ := fun q =>
    contDiff_const.add (((contDiff_pointCoord q).sub contDiff_const).div_const κ)
  exact (h .yz).prodMk ((h .xz).prodMk (h .xy))

open Classical in
/-- **The rounding function near a vertex.** -/
theorem overlapFun_eq_sum (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : IsNear v p) :
    overlapFun κ sheets R p = ∑ o ∈ univ.filter (fun o => octantCube v o ∈ R),
      octantWeight v o (magnifyAt κ v p) * cutoff (sectorFun sheets v o (magnifyAt κ v p)) := by
  rw [overlapFun, roundFun_eq_sum hac hR (isNear_shrinkPoint hκ hκ₁ h)]
  exact sum_congr rfl fun o _ => by
    rw [octantWeight_shrinkPoint hκ hκ₁ h, sectorFun_shrinkPoint hκ hκ₁ h]

/-- The rounding functions are smooth. -/
theorem contDiff_overlapFun (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) : ContDiff ℝ ∞ (overlapFun κ sheets R) := by
  classical
  refine contDiff_iff_contDiffAt.2 fun p => ContDiffAt.congr_of_eventuallyEq ?_
    ((eventually_isNear (isNear_nearestVertex p)).mono fun _ h =>
      overlapFun_eq_sum hκ hκ₁ hac hR h)
  exact (ContDiff.sum fun (o : Octant) _ => ((contDiff_octantWeight _ o).mul
    (contDiff_cutoff.comp contDiff_sectorFun)).comp (contDiff_magnifyAt κ _)).contDiffAt

/-- **The local form.** -/
theorem overlapFun_eq_of_lt (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : IsNear v p) (ho : octantCube v o ∈ R)
    (hF : 3 / 4 < sectorFun sheets v o (magnifyAt κ v p)) :
    overlapFun κ sheets R p = sectorFun sheets v o (magnifyAt κ v p) *
      cutoff (sectorFun sheets v o (magnifyAt κ v p)) := by
  rw [← sectorFun_shrinkPoint hκ hκ₁ h] at hF ⊢
  exact roundFun_eq_of_lt hac hR (isNear_shrinkPoint hκ hκ₁ h) ho hF

/-- **The local form holds near the point.** -/
theorem eventually_overlapFun_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : IsNear v p) (ho : octantCube v o ∈ R)
    (hF : 3 / 4 < sectorFun sheets v o (magnifyAt κ v p)) :
    overlapFun κ sheets R =ᶠ[nhds p] fun p' => sectorFun sheets v o (magnifyAt κ v p') *
      cutoff (sectorFun sheets v o (magnifyAt κ v p')) := by
  filter_upwards [eventually_isNear h, continuousAt_const.eventually_lt
    (contDiff_sectorFun.continuous.comp (contDiff_magnifyAt κ v).continuous).continuousAt hF]
    with p' h₁ h₂
  exact overlapFun_eq_of_lt hκ hκ₁ hac hR h₁ ho h₂

/-- Where the rounding function is positive, a sector of the region weighs more than `3/4`. -/
theorem exists_sector_of_overlapFun_pos (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R) (h : IsNear v p)
    (hpos : 0 < overlapFun κ sheets R p) :
    ∃ o, octantCube v o ∈ R ∧ 3 / 4 < sectorFun sheets v o (magnifyAt κ v p) := by
  obtain ⟨o, ho, hF⟩ := exists_sector_of_pos hac hR (isNear_shrinkPoint hκ hκ₁ h) hpos
  exact ⟨o, ho, by rwa [← sectorFun_shrinkPoint hκ hκ₁ h]⟩

/-- Where the rounding function exceeds `7/8`, it is the weight of a sector of the region. -/
theorem exists_sector_of_lt_overlapFun (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R) (h : IsNear v p)
    (hlt : 7 / 8 < overlapFun κ sheets R p) :
    ∃ o, octantCube v o ∈ R ∧ 7 / 8 < sectorFun sheets v o (magnifyAt κ v p) ∧
      overlapFun κ sheets R p = sectorFun sheets v o (magnifyAt κ v p) := by
  obtain ⟨o, ho, hF, e⟩ := exists_sector_of_lt hac hR (isNear_shrinkPoint hκ hκ₁ h) hlt
  rw [sectorFun_shrinkPoint hκ hκ₁ h] at hF e
  exact ⟨o, ho, hF, e⟩

/-- **Growth against the direction.** -/
theorem fderiv_overlapFun_pos (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : IsNear v p) (h₁ : overlapFun κ sheets R p < 1)
    (ho : octantCube v o ∈ R) (hF : 3 / 4 < sectorFun sheets v o (magnifyAt κ v p))
    {d : Plane → ℤ} (hd : IsDirection sheets v o d) {e : ℝ × ℝ × ℝ}
    (hW : ∀ q, d q ≠ 0 → pointCoord q e * d q < 0) :
    0 < fderiv ℝ (overlapFun κ sheets R) p e := by
  have hlt : sectorFun sheets v o (magnifyAt κ v p) < 1 := by
    refine lt_of_le_of_ne (sectorFun_le_one _) fun heq => h₁.ne ?_
    rw [overlapFun_eq_of_lt hκ hκ₁ hac hR h ho hF, heq, cutoff_of_ge (by norm_num), one_mul]
  set g := fun p' => sectorFun sheets v o p' * cutoff (sectorFun sheets v o p')
  have hm : HasFDerivAt (magnifyAt κ v) (fderiv ℝ (magnifyAt κ v) p) p :=
    ((contDiff_magnifyAt κ v).differentiable (by simp) p).hasFDerivAt
  have hg : HasFDerivAt g (fderiv ℝ g (magnifyAt κ v p)) (magnifyAt κ v p) :=
    ((contDiff_sectorFun.mul (contDiff_cutoff.comp contDiff_sectorFun)).differentiable
      (by simp) _).hasFDerivAt
  have he : fderiv ℝ (magnifyAt κ v) p e = κ⁻¹ • e := by
    have hl : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add p
    have h₀ : HasDerivAt (fun t : ℝ => magnifyAt κ v (p + t • e))
        (fderiv ℝ (magnifyAt κ v) p e) 0 := by
      have hm' : HasFDerivAt (magnifyAt κ v) (fderiv ℝ (magnifyAt κ v) p)
          ((fun t : ℝ => p + t • e) 0) := by simpa using hm
      exact hm'.comp_hasDerivAt (f := fun t : ℝ => p + t • e) (0 : ℝ) hl
    refine h₀.unique ?_
    have e' : (fun t : ℝ => magnifyAt κ v (p + t • e)) =
        fun t => magnifyAt κ v p + t • (κ⁻¹ • e) := by
      funext t
      refine ext_pointCoord fun q => ?_
      rw [magnifyAt, pointCoord_ofCoord, pointCoord_add_smul, pointCoord_add_smul, magnifyAt,
        pointCoord_ofCoord, show pointCoord q (κ⁻¹ • e) = κ⁻¹ * pointCoord q e by cases q <;> rfl,
        div_eq_mul_inv, div_eq_mul_inv]
      ring
    rw [e']
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (κ⁻¹ • e)).const_add (magnifyAt κ v p)
  rw [(eventually_overlapFun_eq hκ hκ₁ hac hR h ho hF).fderiv_eq,
    show (fun p' => sectorFun sheets v o (magnifyAt κ v p') *
      cutoff (sectorFun sheets v o (magnifyAt κ v p'))) = g ∘ magnifyAt κ v from rfl,
    (hg.comp p hm).fderiv, ContinuousLinearMap.comp_apply, he, map_smul, smul_eq_mul]
  exact mul_pos (inv_pos.2 hκ) (fderiv_cutoffSector_pos hd hF hlt hW)

/-- **Levels strictly between zero and one are regular.** -/
theorem fderiv_overlapFun_ne_zero (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h₀ : 0 < overlapFun κ sheets R p)
    (h₁ : overlapFun κ sheets R p < 1) : fderiv ℝ (overlapFun κ sheets R) p ≠ 0 := by
  obtain ⟨o, ho, hF⟩ := exists_sector_of_overlapFun_pos hκ hκ₁ hac hR (isNear_nearestVertex p) h₀
  obtain ⟨d, hd⟩ := (hac _).exists_direction o
  intro h
  have := fderiv_overlapFun_pos hκ hκ₁ hac hR (isNear_nearestVertex p) h₁ ho hF hd
    (e := -directionVec d) fun q hq => by
      have : pointCoord q (-directionVec d) = -(d q : ℝ) := by
        rw [← pointCoord_directionVec]; cases q <;> rfl
      rw [this, neg_mul, neg_lt_zero, mul_self_pos]
      exact_mod_cast hq
  simp [h] at this

/-- **Above `7/8` only cubes of the region.** -/
theorem mem_of_lt_overlapFun (hκ : 0 < κ) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) (h : 7 / 8 < overlapFun κ sheets R p) {c : Vertex}
    (hc : p ∈ closedCube c) : c ∈ R :=
  mem_of_lt_roundFun hac hR h (shrinkPoint_mem_closedCube hκ hc)

/-- The centre of a cube is fixed. -/
theorem shrinkPoint_centre (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (c : Vertex) :
    shrinkPoint κ (centre c) = centre c := by
  refine ext_pointCoord fun q => ?_
  rw [shrinkPoint, pointCoord_ofCoord,
    show pointCoord q (centre c) = (normalCoord q c : ℝ) + 1 / 2 by cases q <;> rfl, shrinkCoord]
  have e : ⌊(normalCoord q c : ℝ) + 1 / 2 + 1 / 2⌋ = normalCoord q c + 1 := by
    rw [add_assoc]; norm_num
  rw [e]
  push_cast
  have ht : ((normalCoord q c : ℝ) + 1 / 2 - (normalCoord q c + 1)) / κ ≤ -1 / 2 := by
    rw [div_le_iff₀ hκ]; nlinarith
  rw [min_eq_right (by linarith), max_eq_left ht]
  ring

/-- The centre of a cube of the region has the value one. -/
theorem overlapFun_centre (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hac : ∀ w, IsAcuteAt sheets w)
    (hR : IsRegion sheets R) {c : Vertex} (hc : c ∈ R) :
    overlapFun κ sheets R (centre c) = 1 := by
  rw [overlapFun, shrinkPoint_centre hκ hκ₁, roundFun_centre hac hR hc]

/-- Every point lies in the cube of its integral parts. -/
theorem mem_closedCube_cubeAt (p : ℝ × ℝ × ℝ) : p ∈ closedCube (cubeAt p) := fun q => by
  cases q <;> exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩

/-- Closed cubes are compact. -/
theorem isCompact_closedCube (c : Vertex) : IsCompact (closedCube c) := by
  have e : closedCube c = Set.Icc ((c.x : ℝ), (c.y : ℝ), (c.z : ℝ))
      ((c.x + 1 : ℝ), (c.y + 1 : ℝ), (c.z + 1 : ℝ)) := by
    ext p
    exact ⟨fun h => ⟨⟨(h .yz).1, (h .xz).1, (h .xy).1⟩, (h .yz).2, (h .xz).2, (h .xy).2⟩,
      fun ⟨⟨a, b, c'⟩, a', b', d⟩ q => by cases q; exacts [⟨c', d⟩, ⟨b, b'⟩, ⟨a, a'⟩]⟩
  exact e ▸ isCompact_Icc

end FloerLinks.Lattice

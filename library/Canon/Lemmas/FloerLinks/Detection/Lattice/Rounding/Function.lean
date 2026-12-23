/-
Lemmas only: the rounding of a region between acute sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Slope
import Canon.Lemmas.Grid.CubicalTiles.RegionExactness

/-!
# The rounding of a region

The rounding function of a region adds, over its cubes at the vertex nearest to a point, the
weight of the cube cut off where the sector of the cube has weight at most `3/4`.  Any near vertex
gives the same sum, which is the cut off smoothed indicator of one sector of the region.  So its
levels strictly between zero and one are regular, and above `7/8` it avoids the cubes outside the
region.  The region may be infinite.

## Main results

* `FloerLinks.Lattice.roundFun_eq_of_lt`: the local form.
* `FloerLinks.Lattice.fderiv_cutoffSector_pos`: growth against the direction of the sector.
* `FloerLinks.Lattice.mem_of_lt_roundFun`: above `7/8` only cubes of the region.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The cut-off: zero up to `3/4`, one from `7/8`. -/
def cutoff (t : ℝ) : ℝ := Real.smoothTransition (8 * t - 6)

/-- The cut-off is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The cut-off vanishes up to `3/4`. -/
theorem cutoff_of_le {t : ℝ} (h : t ≤ 3 / 4) : cutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is one from `7/8`. -/
theorem cutoff_of_ge {t : ℝ} (h : 7 / 8 ≤ t) : cutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is monotone. -/
theorem monotone_cutoff : Monotone cutoff := fun s t h =>
  Real.smoothTransition.monotone (by linarith)

open Classical in
/-- The rounding function of a region. -/
def roundFun (sheets : Set Square) (R : Set Vertex) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ o ∈ univ.filter (fun o => octantCube (nearestVertex p) o ∈ R),
    octantWeight (nearestVertex p) o p * cutoff (sectorFun sheets (nearestVertex p) o p)

variable {sheets : Set Square} {R : Set Vertex} {v : Vertex} {o o' : Octant}
  {p : ℝ × ℝ × ℝ}

/-- An octant is in its sector. -/
theorem mem_sector_self : o ∈ sector sheets v o := mem_sector.2 .refl

/-- The octants of one sector have one sector. -/
theorem sector_eq_of_sameSector (h : SameSector sheets v o o') :
    sector sheets v o' = sector sheets v o := by
  ext a
  simp only [mem_sector]
  exact ⟨h.trans, h.symm.trans⟩

/-- Octants outside a sector bound its weight. -/
theorem sectorFun_add_octantWeight_le (h : ¬SameSector sheets v o o') :
    sectorFun sheets v o p + octantWeight v o' p ≤ 1 := by
  rw [sectorFun, add_comm,
    ← sum_insert (f := fun a => octantWeight v a p) (fun hm => h (mem_sector.1 hm))]
  exact (sum_le_univ_sum_of_nonneg fun a => octantWeight_nonneg v a p).trans_eq
    (sum_octantWeight v p)

/-- Two sectors share one. -/
theorem sectorFun_add_sectorFun_le (h : ¬SameSector sheets v o o') :
    sectorFun sheets v o p + sectorFun sheets v o' p ≤ 1 := by
  rw [sectorFun, sectorFun, ← sum_union (disjoint_left.2 fun a ha ha' =>
    h ((mem_sector.1 ha).trans (mem_sector.1 ha').symm))]
  exact (sum_le_univ_sum_of_nonneg fun a => octantWeight_nonneg v a p).trans_eq
    (sum_octantWeight v p)

open Classical in
/-- **The rounding function near a vertex.** -/
theorem roundFun_eq_sum (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (hp : IsNear v p) :
    roundFun sheets R p = ∑ o ∈ univ.filter (fun o => octantCube v o ∈ R),
      octantWeight v o p * cutoff (sectorFun sheets v o p) := by
  obtain ⟨S, hS⟩ : ∃ S : Finset Vertex, ∀ c, c ∈ S ↔
      ((∃ o, c = octantCube v o) ∨ ∃ o, c = octantCube (nearestVertex p) o) ∧ c ∈ R :=
    ⟨((univ.image (octantCube v)) ∪ univ.image (octantCube (nearestVertex p))).filter (· ∈ R),
      fun c => by simp only [mem_filter, mem_union, mem_image, mem_univ, true_and, eq_comm]⟩
  suffices h : ∀ w, IsNear w p → (∀ o, octantCube w o ∈ R → octantCube w o ∈ S) →
      ∑ c ∈ S, cubeWeight c p * cutoff (∑ c' ∈ S.filter (InSector sheets c), cubeWeight c' p) =
        ∑ o ∈ univ.filter (fun o => octantCube w o ∈ R),
          octantWeight w o p * cutoff (sectorFun sheets w o p) by
    exact (h _ (isNear_nearestVertex p) fun o ho => (hS _).2 ⟨.inr ⟨o, rfl⟩, ho⟩).symm.trans
      (h v hp fun o ho => (hS _).2 ⟨.inl ⟨o, rfl⟩, ho⟩)
  intro w hw hSw
  have hSR : ∀ c, c ∈ S → c ∈ R := fun c hc => ((hS c).1 hc).2
  have key : ∀ (S' : Finset Vertex) (T : Finset Octant) (g : Vertex → ℝ),
      (∀ o, o ∈ T ↔ octantCube w o ∈ S') →
      ∑ c ∈ S', cubeWeight c p * g c = ∑ o ∈ T, octantWeight w o p * g (octantCube w o) := by
    intro S' T g hT
    have e : ∑ o ∈ T, octantWeight w o p * g (octantCube w o) =
        ∑ c ∈ T.image (octantCube w), cubeWeight c p * g c := by
      rw [sum_image fun a _ b _ h => octantCube_injective w h]
      exact sum_congr rfl fun o _ => by rw [cubeWeight_octantCube hw]
    rw [e]
    refine (sum_subset (fun c hc => ?_) fun c hcS hc => ?_).symm
    · obtain ⟨o, ho, rfl⟩ := mem_image.1 hc
      exact (hT o).1 ho
    · refine mul_eq_zero_of_left (by_contra fun h0 => hc ?_) _
      obtain ⟨o, rfl⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hw h0
      exact mem_image_of_mem _ ((hT o).2 hcS)
  rw [key S (univ.filter fun o => octantCube w o ∈ R) _ fun o => by
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hSw o, hSR _⟩]
  refine sum_congr rfl fun o ho => ?_
  congr 2
  have := key (S.filter (InSector sheets (octantCube w o))) (sector sheets w o) (fun _ => 1)
    fun o' => by
      rw [mem_sector, mem_filter, inSector_iff hac]
      exact ⟨fun h => ⟨hSw _ ((hR.mem_iff_of_sameSector h).1 (mem_filter.1 ho).2), h⟩, fun h => h.2⟩
  simpa [sectorFun] using this

/-- **The local form.** Where a sector of the region weighs more than `3/4`, the rounding function
is its cut-off weight. -/
theorem roundFun_eq_of_lt (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (hp : IsNear v p) (ho : octantCube v o ∈ R) (h : 3 / 4 < sectorFun sheets v o p) :
    roundFun sheets R p = sectorFun sheets v o p * cutoff (sectorFun sheets v o p) := by
  classical
  rw [roundFun_eq_sum hac hR hp]
  have hsub : sector sheets v o ⊆ univ.filter fun a => octantCube v a ∈ R := fun a ha =>
    mem_filter.2 ⟨mem_univ a, (hR.mem_iff_of_sameSector (mem_sector.1 ha)).1 ho⟩
  rw [← sum_subset hsub fun a _ ha => ?_]
  · rw [sectorFun, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    rw [sectorFun, sector_eq_of_sameSector (mem_sector.1 ha)]
  · rw [cutoff_of_le, mul_zero]
    linarith [sectorFun_add_sectorFun_le (p := p) (fun hs => ha (mem_sector.2 hs))]

/-- Where the rounding function is positive, a sector of the region weighs more than `3/4`. -/
theorem exists_sector_of_pos (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (hp : IsNear v p) (h : 0 < roundFun sheets R p) :
    ∃ o, octantCube v o ∈ R ∧ 3 / 4 < sectorFun sheets v o p := by
  classical
  rw [roundFun_eq_sum hac hR hp] at h
  obtain ⟨o, ho, hne⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  exact ⟨o, (mem_filter.1 ho).2, lt_of_not_ge fun hle =>
    hne (by rw [cutoff_of_le hle, mul_zero])⟩

/-- Above `7/8` the rounding function is the weight of the sector. -/
theorem roundFun_eq_sectorFun (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (hp : IsNear v p) (ho : octantCube v o ∈ R) (h : 7 / 8 ≤ sectorFun sheets v o p) :
    roundFun sheets R p = sectorFun sheets v o p := by
  rw [roundFun_eq_of_lt hac hR hp ho (by linarith), cutoff_of_ge h, mul_one]

/-- Where the rounding function exceeds `7/8`, so does a sector of the region. -/
theorem exists_sector_of_lt (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (hp : IsNear v p) (h : 7 / 8 < roundFun sheets R p) :
    ∃ o, octantCube v o ∈ R ∧ 7 / 8 < sectorFun sheets v o p ∧
      roundFun sheets R p = sectorFun sheets v o p := by
  obtain ⟨o, ho, hF⟩ := exists_sector_of_pos hac hR hp (by linarith)
  have e := roundFun_eq_of_lt hac hR hp ho hF
  have : 7 / 8 < sectorFun sheets v o p := by
    refine h.trans_le (e.le.trans ?_)
    exact mul_le_of_le_one_right (sectorFun_nonneg p) (Real.smoothTransition.le_one _)
  exact ⟨o, ho, this, roundFun_eq_sectorFun hac hR hp ho this.le⟩

/-- **Growth of a cut-off sector.** Where a sector weighs more than `3/4` and less than one,
its cut-off weight grows strictly along every vector against its direction. -/
theorem fderiv_cutoffSector_pos {d : Plane → ℤ} (hd : IsDirection sheets v o d)
    (hF : 3 / 4 < sectorFun sheets v o p) (hlt : sectorFun sheets v o p < 1)
    {e : ℝ × ℝ × ℝ} (hW : ∀ q, d q ≠ 0 → pointCoord q e * d q < 0) :
    0 < fderiv ℝ (fun p' => sectorFun sheets v o p' * cutoff (sectorFun sheets v o p')) p e := by
  set F := sectorFun sheets v o with hFdef
  have hc : HasDerivAt cutoff (deriv cutoff (F p)) (F p) :=
    (contDiff_cutoff.differentiable (by simp) _).hasDerivAt
  have hFp : HasFDerivAt F (fderiv ℝ F p) p :=
    (contDiff_sectorFun.differentiable (by simp) p).hasFDerivAt
  have hprod : HasFDerivAt (fun p' => F p' * cutoff (F p')) _ p :=
    hFp.mul (hc.comp_hasFDerivAt p hFp)
  rw [hprod.fderiv]
  have hpos := fderiv_sectorFun_pos hd (lt_trans (by norm_num) hF) hlt hW
  simp only [add_apply, smul_apply, smul_eq_mul]
  refine add_pos_of_nonneg_of_pos (mul_nonneg (sectorFun_nonneg p)
    (mul_nonneg monotone_cutoff.deriv_nonneg hpos.le)) (mul_pos ?_ hpos)
  exact Real.smoothTransition.pos_of_pos (by linarith)

/-- The closed square lies in the closed cubes on both sides of it. -/
theorem mem_closedCube_of_mem_carrier {s : Square} (h : p ∈ s.carrier) (up : Bool) :
    p ∈ closedCube (s.cubeOn up) := by
  obtain ⟨⟨x, y, z⟩, P⟩ := s
  cases P <;> cases up <;> intro q <;> cases q <;>
    simp [Square.carrier, Square.top, Square.cubeOn, Plane.normal, pointCoord, normalCoord,
      Prod.le_def] at h ⊢ <;>
    constructor <;> linarith

/-- A cube containing a point where the sector weighs more than `7/8` lies in the sector. -/
theorem exists_octant_of_mem_closedCube (hp : IsNear v p) (h : 7 / 8 < sectorFun sheets v o p)
    {c : Vertex} (hc : p ∈ closedCube c) :
    ∃ a, c = octantCube v a ∧ SameSector sheets v o a := by
  have h8 := eighth_le_cubeWeight hc
  obtain ⟨a, rfl⟩ := exists_eq_octantCube_of_cubeWeight_ne_zero hp (c := c) (by linarith)
  refine ⟨a, rfl, by_contra fun hs => ?_⟩
  rw [cubeWeight_octantCube hp] at h8
  linarith [sectorFun_add_octantWeight_le (p := p) hs]

/-- **Above `7/8` only cubes of the region.** -/
theorem mem_of_lt_roundFun (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R)
    (h : 7 / 8 < roundFun sheets R p) {c : Vertex} (hc : p ∈ closedCube c) : c ∈ R := by
  obtain ⟨o, ho, hF, -⟩ := exists_sector_of_lt hac hR (isNear_nearestVertex p) h
  obtain ⟨a, rfl, hs⟩ := exists_octant_of_mem_closedCube (isNear_nearestVertex p) hF hc
  exact (hR.mem_iff_of_sameSector hs).1 ho

/-- The centre of a cube of the region has the value one. -/
theorem roundFun_centre (hac : ∀ w, IsAcuteAt sheets w) (hR : IsRegion sheets R) {c : Vertex}
    (hc : c ∈ R) : roundFun sheets R (centre c) = 1 := by
  have e : ∀ q, pointCoord q (centre c) - normalCoord q c = (1 / 2 : ℝ) := fun q => by
    cases q <;> simp [pointCoord, normalCoord, centre]
  have hp : IsNear c (centre c) := fun q => by rw [e]; norm_num
  have ec : octantCube c (true, true, true) = c := by simp [octantCube]
  have hw : octantWeight c (true, true, true) (centre c) = 1 := prod_eq_one fun q _ => by
    rw [e, show Octant.side (true, true, true) q = true by cases q <;> rfl]
    exact step_of_ge (by norm_num)
  have hF : sectorFun sheets c (true, true, true) (centre c) = 1 :=
    le_antisymm (sectorFun_le_one _) (hw.symm.trans_le (single_le_sum
      (fun a _ => octantWeight_nonneg c a (centre c)) mem_sector_self))
  rw [roundFun_eq_sectorFun hac hR hp (ec.symm ▸ hc) (by rw [hF]; norm_num), hF]

end FloerLinks.Lattice

/-
Lemmas only: the smoothed indicator between the sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap

/-!
# The smoothed indicator between the sheets

Between the sheets the magnified smoothed indicator of the sector of a point does not depend on
the nearby vertex at which it is taken.  So it is one smooth function, at least an eighth, and the
field against the directions raises it strictly where it is less than one.

## Main results

* `FloerLinks.Lattice.cellValue_eq`: the value at any nearby vertex.
* `FloerLinks.Lattice.contDiffOn_cellValue`: it is smooth.
* `FloerLinks.Lattice.fderiv_cellValue_collarField_pos`: the field raises it.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ : ℝ} {v v' : Vertex} {o o' : Octant}
  {p : ℝ × ℝ × ℝ}

/-- The sides of a point at its nearest vertex. -/
def nearOctant (p : ℝ × ℝ × ℝ) : Octant :=
  let u := fun q => decide ((normalCoord q (nearestVertex p) : ℝ) ≤ pointCoord q p)
  (u .yz, u .xz, u .xy)

/-- The side of a point on an axis at its nearest vertex. -/
theorem side_nearOctant (p : ℝ × ℝ × ℝ) (q : Plane) :
    (nearOctant p).side q = decide ((normalCoord q (nearestVertex p) : ℝ) ≤ pointCoord q p) := by
  cases q <;> rfl

/-- The cube of a point at its nearest vertex is at the point. -/
theorem nearOctant_mem (p : ℝ × ℝ × ℝ) :
    octantCube (nearestVertex p) (nearOctant p) ∈ cubesAt p := fun q => by
  have h := abs_le.1 (abs_sub_nearestVertex p q)
  rw [normalCoord_octantCube, side_nearOctant]
  by_cases hle : (normalCoord q (nearestVertex p) : ℝ) ≤ pointCoord q p
  · simp only [decide_eq_true hle, if_true, sub_zero]
    exact ⟨hle, by linarith [h.2]⟩
  · simp only [decide_eq_false hle, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one]
    exact ⟨by linarith [h.1], by linarith [not_le.1 hle]⟩

/-- The magnified smoothed indicator of the sector of a point. -/
def cellValue (sheets : Set Square) (κ : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  sectorFun sheets (nearestVertex p) (nearOctant p) (magnify κ (nearestVertex p) p)

/-- Magnification about a vertex is that of the roundings. -/
theorem magnify_eq_magnifyAt (κ : ℝ) (v : Vertex) : magnify κ v = magnifyAt κ v := rfl

/-- Magnification about a vertex is smooth. -/
theorem contDiff_magnify (κ : ℝ) (v : Vertex) : ContDiff ℝ ∞ (magnify κ v) :=
  magnify_eq_magnifyAt κ v ▸ contDiff_magnifyAt κ v

/-- The magnification differs from a multiple of the identity by a constant. -/
theorem hasFDerivAt_magnify (κ : ℝ) (v : Vertex) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (magnify κ v) (κ⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := by
  have e : magnify κ v = fun p => κ⁻¹ • p +
      ((1 - κ⁻¹) * v.x, (1 - κ⁻¹) * v.y, (1 - κ⁻¹) * v.z) := funext fun p => by
    simp only [magnify, Prod.smul_def, smul_eq_mul, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring
  rw [e]
  exact ((hasFDerivAt_id p).const_smul κ⁻¹).add_const _

/-- A weight of an octant at one of two nearby vertices is its weight at the other. -/
theorem octantWeight_magnify_eq (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hv : IsNear v p) (hv' : IsNear v' p)
    {a : Octant} (ha : octantWeight v a (magnify κ v p) ≠ 0) :
    ∃ a', octantCube v a = octantCube v' a' ∧
      octantWeight v a (magnify κ v p) = octantWeight v' a' (magnify κ v' p) := by
  have far : ∀ (u : Vertex) (r : Plane), (normalCoord r u : ℝ) + 1 / 4 ≤ pointCoord r p →
      ∀ up, sideWeight up (pointCoord r (magnify κ u p) - normalCoord r u) =
        if up then 1 else 0 := fun u r h up => by
    have : 1 / 4 ≤ (pointCoord r p - normalCoord r u) / κ := by
      rw [le_div_iff₀ hκ]; linarith
    rw [pointCoord_magnify]
    cases up <;> simp [sideWeight, step_of_ge this]
  have far' : ∀ (u : Vertex) (r : Plane), pointCoord r p + 1 / 4 ≤ normalCoord r u →
      ∀ up, sideWeight up (pointCoord r (magnify κ u p) - normalCoord r u) =
        if up then 0 else 1 := fun u r h up => by
    have : (pointCoord r p - normalCoord r u) / κ ≤ -1 / 4 := by
      rw [div_le_iff₀ hκ]; linarith
    rw [pointCoord_magnify]
    cases up <;> simp [sideWeight, step_of_le this]
  have axis : ∀ r, ∃ s : Bool, (normalCoord r v - if a.side r then 0 else 1) =
      (normalCoord r v' - if s then 0 else 1) ∧
      sideWeight (a.side r) (pointCoord r (magnify κ v p) - normalCoord r v) =
        sideWeight s (pointCoord r (magnify κ v' p) - normalCoord r v') := fun r => by
    rcases eq_or_ne (normalCoord r v') (normalCoord r v) with e | e
    · exact ⟨a.side r, by rw [e], by rw [pointCoord_magnify, pointCoord_magnify, e]⟩
    have hne := prod_ne_zero_iff.1 ha r (mem_planes r)
    obtain ⟨h₁, h₂⟩ := abs_lt.1 (hv r)
    obtain ⟨h₃, h₄⟩ := abs_lt.1 (hv' r)
    rcases lt_or_gt_of_ne e with h | h
    · have hz : normalCoord r v' = normalCoord r v - 1 := by
        have : normalCoord r v < normalCoord r v' + 2 := by
          have : (normalCoord r v : ℝ) < (normalCoord r v' : ℝ) + 2 := by linarith
          exact_mod_cast this
        omega
      have hz' : (normalCoord r v' : ℝ) = normalCoord r v - 1 := by exact_mod_cast hz
      rw [far' v r (by linarith)] at hne ⊢
      cases hs : a.side r <;> simp [hs] at hne ⊢
      exact .inr ⟨by omega, by rw [far v' r (by linarith)]; simp⟩
    · have hz : normalCoord r v' = normalCoord r v + 1 := by
        have : normalCoord r v' < normalCoord r v + 2 := by
          have : (normalCoord r v' : ℝ) < (normalCoord r v : ℝ) + 2 := by linarith
          exact_mod_cast this
        omega
      have hz' : (normalCoord r v' : ℝ) = normalCoord r v + 1 := by exact_mod_cast hz
      rw [far v r (by linarith)] at hne ⊢
      cases hs : a.side r <;> simp [hs] at hne ⊢
      exact .inl ⟨by omega, by rw [far' v' r (by linarith)]; simp⟩
  choose s hs hw using axis
  refine ⟨(s .yz, s .xz, s .xy), ext_normalCoord fun r => ?_, prod_congr rfl fun r _ => ?_⟩
  · rw [normalCoord_octantCube, normalCoord_octantCube, hs r]
    cases r <;> rfl
  · rw [hw r]
    cases r <;> rfl

/-- The magnified smoothed indicator of a sector does not depend on the nearby vertex. -/
theorem sectorFun_magnify_congr (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hv : IsNear v p) (hv' : IsNear v' p) (e : octantCube v o = octantCube v' o') :
    sectorFun sheets v o (magnify κ v p) = sectorFun sheets v' o' (magnify κ v' p) := by
  refine sum_bij_ne_zero (fun a _ ha => (octantWeight_magnify_eq hκ hκ₁ hv hv' ha).choose)
    (fun a ha h => ?_) (fun a _ ha b _ hb hab => ?_) (fun b hb h => ?_)
    fun a _ ha => (octantWeight_magnify_eq hκ hκ₁ hv hv' ha).choose_spec.2
  · exact mem_sector.2 (sameSector_of_octantCube_eq (hac v) (mem_sector.1 ha) e
      (octantWeight_magnify_eq hκ hκ₁ hv hv' h).choose_spec.1)
  · exact octantCube_injective v ((octantWeight_magnify_eq hκ hκ₁ hv hv' ha).choose_spec.1.trans
      ((congrArg (octantCube v') hab).trans
        (octantWeight_magnify_eq hκ hκ₁ hv hv' hb).choose_spec.1.symm))
  · obtain ⟨a, hab, hw⟩ := octantWeight_magnify_eq hκ hκ₁ hv' hv h
    have ha : octantWeight v a (magnify κ v p) ≠ 0 := hw ▸ h
    refine ⟨a, mem_sector.2 (sameSector_of_octantCube_eq (hac v') (mem_sector.1 hb) e.symm hab),
      ha, octantCube_injective v' ?_⟩
    exact (octantWeight_magnify_eq hκ hκ₁ hv hv' ha).choose_spec.1.symm.trans hab.symm

/-- **The value at any nearby vertex.** -/
theorem cellValue_eq (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hp : p ∈ openCells sheets R) (hv : IsNear v p) (ho : octantCube v o ∈ cubesAt p) :
    cellValue sheets κ p = sectorFun sheets v o (magnify κ v p) := by
  obtain ⟨a, ha⟩ := exists_octant_of_isNear (isNear_nearestVertex p) ho
  rw [cellValue, sectorFun, ← sector_eq_of_sameSector
    (sameSector_of_pairwise hac hp.2 (nearOctant_mem p) (ha ▸ ho))]
  exact sectorFun_magnify_congr hac hκ hκ₁ (isNear_nearestVertex p) hv ha

/-- Near a point between the sheets the value is one magnified smoothed indicator. -/
theorem eventually_cellValue_eq (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hp : p ∈ openCells sheets R) (hv : IsNear v p) (ho : octantCube v o ∈ cubesAt p) :
    cellValue sheets κ =ᶠ[nhds p] fun p' => sectorFun sheets v o (magnify κ v p') := by
  filter_upwards [(isOpen_openCells sheets R).mem_nhds hp, eventually_isNear hv,
    eventually_cubesAt_subset p] with p' hp' hv' hsub
  obtain ⟨a, ha⟩ := exists_octantCube_mem hv'
  rw [cellValue_eq hac hκ hκ₁ hp' hv' ha, sectorFun, sectorFun,
    sector_eq_of_sameSector (sameSector_of_pairwise hac hp.2 ho (hsub ha))]

/-- **The value is smooth between the sheets.** -/
theorem contDiffOn_cellValue (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) :
    ContDiffOn ℝ ∞ (cellValue sheets κ) (openCells sheets R) := fun p hp =>
  ((contDiff_sectorFun.comp (contDiff_magnify κ _)).contDiffAt.congr_of_eventuallyEq
    (eventually_cellValue_eq hac hκ hκ₁ hp (isNear_nearestVertex p)
      (nearOctant_mem p))).contDiffWithinAt

/-- The value is at least an eighth. -/
theorem eighth_le_cellValue (hκ : 0 < κ) : 1 / 8 ≤ cellValue sheets κ p :=
  eighth_le_sectorFun_magnify hκ (nearOctant_mem p)

/-- **The field raises the value where it is less than one.** -/
theorem fderiv_cellValue_collarField_pos (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ)
    (hκ₁ : κ ≤ 1) (hp : p ∈ openCells sheets R) (h₁ : cellValue sheets κ p < 1) :
    0 < fderiv ℝ (cellValue sheets κ) p (collarField sheets p) := by
  have hv := isNear_nearestVertex p
  have ho := nearOctant_mem p
  have hd : HasFDerivAt (fun p' => sectorFun sheets (nearestVertex p) (nearOctant p)
      (magnify κ (nearestVertex p) p')) _ p :=
    (contDiff_sectorFun.differentiable (by simp) _).hasFDerivAt.comp p
      (hasFDerivAt_magnify κ (nearestVertex p) p)
  rw [(eventually_cellValue_eq hac hκ hκ₁ hp hv ho).fderiv_eq, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  refine mul_pos (inv_pos.2 hκ) (fderiv_sectorFun_mixedField_pos hac hp.2 hκ hκ₁ hv
    ho ho ?_ h₁)
  exact lt_of_lt_of_le (by norm_num) (eighth_le_sectorFun_magnify hκ ho)

end FloerLinks.Lattice

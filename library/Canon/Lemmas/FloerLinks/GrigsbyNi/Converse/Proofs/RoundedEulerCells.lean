/-
Lemmas only: the value of a two-sided set in the open box round a lattice cell.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideSlope
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.RoundedEulerSlabs

/-!
# The value of a side round a lattice cell

In the open box round a vertex, or round the middle of an edge, square or cube, the value of a
two-sided set does not decrease against the direction of its sector, and increases strictly where
it is between zero and one.  So the level one sixteenth meets the box in a contractible set if
cubes of both sides contain the cell, and not at all otherwise.

## Main definitions

* `FloerLinks.Lattice.cellBox`, `FloerLinks.Lattice.IsCutCell`

## Main results

* `FloerLinks.Lattice.IsTwoSided.hasEulerChar_cellBox`
-/

noncomputable section

open Set Topology Grid.Cubical
open FloerLinks.Detection (outerFaces)
open FloerLinks.GrigsbyNi (slab overlapSlab contractibleSpace_level)
open Canon (HasEulerChar)

namespace FloerLinks.Lattice

/-- The open box round the middle of the lattice cell at a vertex that runs along some axes. -/
def cellBox (N : ℕ) (a : Vertex) (D : Plane → Bool) : Set Space :=
  {y | ∀ q, pointCoord q (latticeCoords N y) ∈
    if D q then overlapSlab (normalCoord q a) else slab (normalCoord q a)}

/-- Cubes of the set and other cubes contain the cell. -/
def IsCutCell (P : Finset Vertex) (a : Vertex) (D : Plane → Bool) : Prop :=
  ∃ o o' : Octant, (∀ q, D q = true → o.side q = true) ∧ (∀ q, D q = true → o'.side q = true) ∧
    octantCube a o ∈ P ∧ octantCube a o' ∉ P

variable {N : ℕ} {κ : ℝ} {P : Finset Vertex} {a : Vertex} {D : Plane → Bool} {o : Octant}
  {y z : Space}

/-- Every point is the mesh coordinates of a point of space. -/
theorem exists_latticeCoords_eq_point (hN : 0 < N) (p : ℝ × ℝ × ℝ) :
    ∃ y : Space, latticeCoords N y = p := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  exact ⟨!₂[p.2.1 / N, p.1 / N, p.2.2 / N], by simp [latticeCoords, hN']⟩

/-- Mesh coordinates on a segment. -/
theorem pointCoord_latticeCoords_segment (q : Plane) (y z : Space) (t : ℝ) :
    pointCoord q (latticeCoords N (y + t • (z - y))) = pointCoord q (latticeCoords N y) +
      t * (pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)) := by
  simp [pointCoord_latticeCoords]
  ring

/-- Round a corner of the box of an octant the value says whether its cube is in the set. -/
theorem sideValue_eq_ite_of_saturated (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hy : IsNear a (latticeCoords N y))
    (hs : ∀ q, if o.side q then 1 / 4 ≤ pointCoord q (latticeCoords N y) - normalCoord q a
      else pointCoord q (latticeCoords N y) - normalCoord q a ≤ -1 / 4) :
    sideValue N κ P y = if octantCube a o ∈ P then 1 else 0 := by
  classical
  have hw : ∀ o', octantWeight a o' (magnified N κ a y) = if o' = o then 1 else 0 := by
    intro o'
    have key : ∀ q, sideWeight (o'.side q) (pointCoord q (magnified N κ a y) - normalCoord q a) =
        if o'.side q = o.side q then 1 else 0 := fun q => by
      rw [magnified_eq_magnifyAt, magnifyAt, pointCoord_ofCoord, add_sub_cancel_left]
      have h := hs q
      cases ho : o.side q <;> simp only [ho, if_true, Bool.false_eq_true, if_false] at h
      · rw [sideWeight, step_of_le]
        · cases o'.side q <;> simp
        · rw [div_le_iff₀ hκ]; nlinarith
      · rw [sideWeight, step_of_ge]
        · cases o'.side q <;> simp
        · rw [le_div_iff₀ hκ]; nlinarith
    rw [octantWeight, Finset.prod_congr rfl fun q _ => key q]
    split_ifs with h
    · subst h
      simp
    · obtain ⟨q, hq⟩ : ∃ q, o'.side q ≠ o.side q := by
        by_contra! hall
        exact h (Octant.ext_side hall)
      exact Finset.prod_eq_zero (mem_planes q) (if_neg hq)
  rw [sideValue_eq_sum hκ hκ₁ hy, Finset.sum_congr rfl fun o' _ => hw o', Finset.sum_ite_eq']
  simp

namespace IsTwoSided

variable (hP : IsTwoSided P)
include hP

/-- Against the direction of the sector of the set the value does not decrease. -/
theorem sideValue_le_sideValue (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (hy : IsNear a (latticeCoords N y))
    (hz : IsNear a (latticeCoords N z)) (ho : octantCube a o ∈ P) {d : Plane → ℤ}
    (hd : IsDirection (↑(outerFaces P) : Set Square) a o d)
    (hle : ∀ q, (pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)) * d q ≤ 0) :
    sideValue N κ P y ≤ sideValue N κ P z ∧
      (0 < sideValue N κ P y → sideValue N κ P y < 1 →
        (∀ q, d q ≠ 0 →
          (pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)) * d q < 0) →
        sideValue N κ P y < sideValue N κ P z) := by
  set m := magnified N κ a y with hm
  set e : ℝ × ℝ × ℝ := ofCoord fun q =>
    (pointCoord q (latticeCoords N z) - pointCoord q (latticeCoords N y)) / κ with he
  have hval : ∀ {x : Space}, IsNear a (latticeCoords N x) →
      sideValue N κ P x = sectorFun (↑(outerFaces P) : Set Square) a o (magnified N κ a x) :=
    fun hx => by
      have := hP.sectorValue_eq hκ hκ₁ hx o
      rw [if_pos ho] at this
      exact this.symm
  have hend : magnified N κ a z = m + (1 : ℝ) • e := ext_pointCoord fun q => by
    rw [hm, pointCoord_add_smul, he, magnified_eq_magnifyAt, magnified_eq_magnifyAt, magnifyAt,
      magnifyAt, pointCoord_ofCoord, pointCoord_ofCoord, pointCoord_ofCoord]
    ring
  have hed : ∀ q, pointCoord q e * d q ≤ 0 := fun q => by
    rw [he, pointCoord_ofCoord, div_mul_eq_mul_div]
    exact div_nonpos_of_nonpos_of_nonneg (hle q) hκ.le
  set g : ℝ → ℝ := fun t => sectorFun (↑(outerFaces P) : Set Square) a o (m + t • e) with hg
  have h₀ : sideValue N κ P y = g 0 := by rw [hval hy, hg]; simp [hm]
  have h₁ : sideValue N κ P z = g 1 := by rw [hval hz, hend]
  rw [h₀, h₁]
  refine ⟨sectorFun_le_sectorFun_add hd m hed zero_le_one, fun hpos hlt hstrict => ?_⟩
  refine lt_of_le_of_ne (sectorFun_le_sectorFun_add hd m hed zero_le_one) fun heq => ?_
  have hconst : ∀ t ∈ Icc (0 : ℝ) 1, g t = g 0 := fun t ht =>
    le_antisymm ((sectorFun_le_sectorFun_add hd m hed ht.2).trans_eq heq.symm)
      (sectorFun_le_sectorFun_add hd m hed ht.1)
  have hd' : HasFDerivAt (sectorFun (↑(outerFaces P) : Set Square) a o)
      (fderiv ℝ (sectorFun (↑(outerFaces P) : Set Square) a o) m)
      ((fun t : ℝ => m + t • e) 0) := by
    simpa using (contDiff_sectorFun.differentiable (by simp) m).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => m + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add m
  have hslope : HasDerivAt g _ 0 := hd'.comp_hasDerivAt (f := fun t : ℝ => m + t • e) (0 : ℝ) hl
  have hzero : HasDerivWithinAt g 0 (Icc 0 1) 0 :=
    (hasDerivWithinAt_const 0 (Icc (0 : ℝ) 1) (g 0)).congr hconst rfl
  refine (fderiv_sectorFun_pos hd (p := m) (e := e) (by simpa [g] using hpos)
    (by simpa [g] using hlt) fun q hq => ?_).ne' ((uniqueDiffOn_Icc zero_lt_one 0
      (left_mem_Icc.2 zero_le_one)).eq_deriv (Icc (0 : ℝ) 1) hslope.hasDerivWithinAt hzero)
  rw [he, pointCoord_ofCoord, div_mul_eq_mul_div]
  exact div_neg_of_neg_of_pos (hstrict q hq) hκ

open Classical in
/-- **The level in a box**: it is contractible if the cell is cut, and empty otherwise. -/
theorem hasEulerChar_cellBox (hN : 0 < N) (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (a : Vertex)
    (D : Plane → Bool) :
    HasEulerChar ↥({y | sideValue N κ P y = 1 / 16} ∩ cellBox N a D)
      (if IsCutCell P a D then 1 else 0) := by
  set B := cellBox N a D with hB
  let x : Plane → Space → ℝ := fun q y => pointCoord q (latticeCoords N y) - normalCoord q a
  have hx : ∀ q y z (t : ℝ), x q (y + t • (z - y)) = x q y + t * (x q z - x q y) :=
    fun q y z t => by
    simp only [x, pointCoord_latticeCoords_segment]
    ring
  let low : Plane → ℝ := fun q => if D q then 3 / 8 else -5 / 8
  have hmemB : ∀ {y}, y ∈ B ↔ ∀ q, low q < x q y ∧ x q y < 5 / 8 := fun {y} => by
    refine forall_congr' fun q => ?_
    cases hD : D q <;> simp only [low, hD, slab, overlapSlab, x, if_true, Bool.false_eq_true,
      if_false, Set.mem_Ioo] <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hnear : ∀ {y}, (∀ q, low q ≤ x q y ∧ x q y ≤ 5 / 8) → IsNear a (latticeCoords N y) :=
    fun {y} hy q => by
      obtain ⟨h₁, h₂⟩ := hy q
      have : -5 / 8 ≤ low q := by simp only [low]; split_ifs <;> norm_num
      exact abs_lt.2 ⟨by simp only [x] at h₁; linarith, by simp only [x] at h₂; linarith⟩
  have hnearB : ∀ {y}, y ∈ B → IsNear a (latticeCoords N y) := fun hy =>
    hnear fun q => ⟨(hmemB.1 hy q).1.le, (hmemB.1 hy q).2.le⟩
  have hempty : (∀ o, octantCube a o ∉ P) → ∀ y ∈ B, sideValue N κ P y = 0 := fun h y hy => by
    rw [sideValue_eq_sum hκ hκ₁ (hnearB hy), Finset.filter_false_of_mem fun o _ => h o,
      Finset.sum_empty]
  by_cases hsome : ∀ o, octantCube a o ∉ P
  · rw [if_neg fun ⟨o, _, _, _, ho, _⟩ => hsome o ho]
    have : IsEmpty ↥({y | sideValue N κ P y = 1 / 16} ∩ B) := ⟨fun y => by
      have := hempty hsome y y.2.2
      rw [show sideValue N κ P y = 1 / 16 from y.2.1] at this
      norm_num at this⟩
    exact Canon.hasEulerChar_of_isEmpty
  push Not at hsome
  obtain ⟨o₁, ho₁⟩ := hsome
  obtain ⟨d, hd⟩ := (hP.acute a).exists_direction o₁
  have hd1 : ∀ q, d q = 0 ∨ d q = 1 ∨ d q = -1 := fun q => by
    rcases eq_or_ne (d q) 0 with h0 | h0
    · exact .inl h0
    obtain ⟨o', hs, hx⟩ : ∃ o', SameSector (↑(outerFaces P) : Set Square) a o₁ o' ∧
        IsExposed (↑(outerFaces P) : Set Square) a o' q := by
      by_contra! hne
      exact h0 ((hd.1 q).2 hne)
    rw [hd.2 o' q hs hx]
    split_ifs <;> simp
  -- the corners to which the value rises and falls
  let top : Bool → Plane → ℝ := fun up q => if decide (d q = 1) = up then low q else 5 / 8
  have hcor : ∀ up, ∃ y, (∀ q, x q y = top up q) ∧ IsNear a (latticeCoords N y) := fun up => by
    obtain ⟨y, hy⟩ := exists_latticeCoords_eq_point hN
      (ofCoord fun q => normalCoord q a + top up q)
    have e : ∀ q, x q y = top up q := fun q => by simp [x, hy]
    exact ⟨y, e, hnear fun q => by
      rw [e]; simp only [top, low]; split_ifs <;> norm_num⟩
  choose cor hcor hcorN using hcor
  let oct : Bool → Octant := fun up =>
    let side : Plane → Bool := fun q => D q || (decide (d q = 1) != up)
    (side .yz, side .xz, side .xy)
  have hoct : ∀ up q, (oct up).side q = (D q || (decide (d q = 1) != up)) := fun up q => by
    cases q <;> rfl
  have hval : ∀ up, sideValue N κ P (cor up) = if octantCube a (oct up) ∈ P then 1 else 0 :=
    fun up => sideValue_eq_ite_of_saturated hκ hκ₁ (hcorN up) fun q => by
      have e : pointCoord q (latticeCoords N (cor up)) - normalCoord q a = top up q := hcor up q
      rw [e, hoct]
      simp only [top, low]
      generalize decide (d q = 1) = b
      cases D q <;> cases b <;> cases up <;> norm_num
  have hbound : ∀ q v, low q ≤ v → v ≤ 5 / 8 →
      (top true q - v) * (d q : ℝ) ≤ 0 ∧ (v - top false q) * (d q : ℝ) ≤ 0 ∧
        (low q < v → v < 5 / 8 → d q ≠ 0 →
          (top true q - v) * (d q : ℝ) < 0 ∧ (v - top false q) * (d q : ℝ) < 0) := by
    intro q v h₁ h₂
    rcases hd1 q with h | h | h <;> simp [top, h] <;>
      refine ⟨by linarith, by linarith, fun _ _ => ⟨by linarith, by linarith⟩⟩
  have hmono : ∀ {y}, (∀ q, low q ≤ x q y ∧ x q y ≤ 5 / 8) →
      sideValue N κ P (cor false) ≤ sideValue N κ P y ∧
        sideValue N κ P y ≤ sideValue N κ P (cor true) := fun {y} hy => by
    refine ⟨(hP.sideValue_le_sideValue hκ hκ₁ (hcorN false) (hnear hy) ho₁ hd fun q => ?_).1,
      (hP.sideValue_le_sideValue hκ hκ₁ (hnear hy) (hcorN true) ho₁ hd fun q => ?_).1⟩
    · have e := hcor false q
      have := (hbound q _ (hy q).1 (hy q).2).2.1
      simp only [x] at e this ⊢
      rw [← e] at this
      linarith
    · have e := hcor true q
      have := (hbound q _ (hy q).1 (hy q).2).1
      simp only [x] at e this ⊢
      rw [← e] at this
      linarith
  by_cases hcut : IsCutCell P a D
  swap
  · rw [if_neg hcut]
    have : IsEmpty ↥({y | sideValue N κ P y = 1 / 16} ∩ B) := ⟨fun y => hcut ⟨oct true, oct false,
      fun q hq => by rw [hoct, hq, Bool.true_or], fun q hq => by rw [hoct, hq, Bool.true_or], ?_⟩⟩
    · exact Canon.hasEulerChar_of_isEmpty
    · have e : sideValue N κ P y = 1 / 16 := y.2.1
      obtain ⟨h₁, h₂⟩ := hmono fun q => ⟨(hmemB.1 y.2.2 q).1.le, (hmemB.1 y.2.2 q).2.le⟩
      rw [e, hval] at h₁ h₂
      refine ⟨by_contra fun h => ?_, fun h => ?_⟩
      · rw [if_neg h] at h₂; norm_num at h₂
      · rw [if_pos h] at h₁; norm_num at h₁
  rw [if_pos hcut]
  obtain ⟨o, o', hoD, hoD', ho, ho'⟩ := hcut
  have hcorner : ∀ o : Octant, (∀ q, D q = true → o.side q = true) →
      sideValue N κ P (cor false) ≤ (if octantCube a o ∈ P then 1 else 0) ∧
        (if octantCube a o ∈ P then 1 else 0) ≤ sideValue N κ P (cor true) := fun o ho => by
    obtain ⟨y, hy⟩ := exists_latticeCoords_eq_point hN
      (ofCoord fun q => normalCoord q a + if o.side q then 5 / 8 else -5 / 8)
    have hxy : ∀ q, low q ≤ x q y ∧ x q y ≤ 5 / 8 := fun q => by
      simp only [x, hy, pointCoord_ofCoord, add_sub_cancel_left, low]
      cases hD : D q
      · cases o.side q <;> norm_num
      · rw [ho q hD]; norm_num
    have e : sideValue N κ P y = if octantCube a o ∈ P then 1 else 0 :=
      sideValue_eq_ite_of_saturated hκ hκ₁ (hnear hxy) fun q => by
        simp only [hy, pointCoord_ofCoord, add_sub_cancel_left]
        cases o.side q <;> norm_num
    exact e ▸ hmono hxy
  have htop : sideValue N κ P (cor true) = 1 :=
    le_antisymm (sideValue_mem_Icc hκ hκ₁ _).2 (by simpa [ho] using (hcorner o hoD).2)
  have hbot : sideValue N κ P (cor false) = 0 :=
    le_antisymm (by simpa [ho'] using (hcorner o' hoD').1) (sideValue_mem_Icc hκ hκ₁ _).1
  have hlow : ∀ q, low q < 5 / 8 := fun q => by simp only [low]; split_ifs <;> norm_num
  have hne : B.Nonempty := by
    obtain ⟨y, hy⟩ := exists_latticeCoords_eq_point hN
      (ofCoord fun q => normalCoord q a + (low q + 5 / 8) / 2)
    exact ⟨y, hmemB.2 fun q => by
      simp only [x, hy, pointCoord_ofCoord, add_sub_cancel_left]
      constructor <;> linarith [hlow q]⟩
  have hconv : Convex ℝ B := fun y hy z hz s t hs ht hst => hmemB.2 fun q => by
    obtain rfl : s = 1 - t := by linarith
    rw [show (1 - t) • y + t • z = y + t • (z - y) by module, hx]
    obtain ⟨a₁, a₂⟩ := hmemB.1 hy q
    obtain ⟨b₁, b₂⟩ := hmemB.1 hz q
    rcases ht.eq_or_lt with rfl | ht'
    · simpa using hmemB.1 hy q
    · constructor <;> nlinarith [mul_pos ht' (sub_pos.2 b₁), mul_pos ht' (sub_pos.2 b₂),
        mul_nonneg hs (sub_pos.2 a₁).le, mul_nonneg hs (sub_pos.2 a₂).le]
  have hseg : ∀ up, ∀ p ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, ∀ q,
      low q ≤ x q (p + t • (cor up - p)) ∧ x q (p + t • (cor up - p)) ≤ 5 / 8 ∧
        (t < 1 → low q < x q (p + t • (cor up - p)) ∧ x q (p + t • (cor up - p)) < 5 / 8) := by
    intro up p hp t ht q
    rw [hx, hcor]
    obtain ⟨a₁, a₂⟩ := hmemB.1 hp q
    have := hlow q
    simp only [top]
    split_ifs <;> refine ⟨?_, ?_, fun ht1 => ⟨?_, ?_⟩⟩ <;> nlinarith [ht.1, ht.2]
  have hB' : ∀ up, ∀ p ∈ B, ∀ t ∈ Ico (0 : ℝ) 1, p + t • (cor up - p) ∈ B :=
    fun up p hp t ht => hmemB.2 fun q => (hseg up p hp t ⟨ht.1, ht.2.le⟩ q).2.2 ht.2
  have hc := contractibleSpace_level hconv hne (contDiff_sideValue hκ hκ₁).continuous
    (f := sideValue N κ P) (c := 1 / 16) (h := cor true) (l := cor false)
    (by rw [htop]; norm_num) (by rw [hbot]; norm_num) (hB' true) (hB' false)
    (fun p hp e t ht => ?_) (fun p hp e t ht => ?_)
  · have : ContractibleSpace ↥({y | sideValue N κ P y = 1 / 16} ∩ B) := by
      rw [inter_comm]; exact hc
    exact Canon.hasEulerChar_of_contractible
  all_goals
    have hpN := hnearB hp
    have hlt : ∀ q, d q ≠ 0 → (top true q - x q p) * d q < 0 ∧ (x q p - top false q) * d q < 0 :=
      (fun q hq => (hbound q _ (hmemB.1 hp q).1.le (hmemB.1 hp q).2.le).2.2
        (hmemB.1 hp q).1 (hmemB.1 hp q).2 hq)
    have hle : ∀ q, (top true q - x q p) * d q ≤ 0 ∧ (x q p - top false q) * d q ≤ 0 :=
      (fun q => ⟨(hbound q _ (hmemB.1 hp q).1.le (hmemB.1 hp q).2.le).1,
        (hbound q _ (hmemB.1 hp q).1.le (hmemB.1 hp q).2.le).2.1⟩)
  · have hzN := hnear fun q => ⟨(hseg true p hp t ⟨ht.1.le, ht.2⟩ q).1,
      (hseg true p hp t ⟨ht.1.le, ht.2⟩ q).2.1⟩
    have hdiff : ∀ q, pointCoord q (latticeCoords N (p + t • (cor true - p))) -
        pointCoord q (latticeCoords N p) = t * (top true q - x q p) := fun q => by
      rw [pointCoord_latticeCoords_segment, ← hcor true q]
      simp only [x]
      ring
    exact e ▸ (hP.sideValue_le_sideValue hκ hκ₁ hpN hzN ho₁ hd fun q => by
      rw [hdiff]; nlinarith [(hle q).1, ht.1]).2 (by rw [e]; norm_num) (by rw [e]; norm_num)
      fun q hq => by rw [hdiff]; nlinarith [(hlt q hq).1, ht.1]
  · have hzN := hnear fun q => ⟨(hseg false p hp t ⟨ht.1.le, ht.2⟩ q).1,
      (hseg false p hp t ⟨ht.1.le, ht.2⟩ q).2.1⟩
    have hdiff : ∀ q, pointCoord q (latticeCoords N p) -
        pointCoord q (latticeCoords N (p + t • (cor false - p))) = t * (x q p - top false q) :=
      fun q => by
        rw [pointCoord_latticeCoords_segment, ← hcor false q]
        simp only [x]
        ring
    have h2 := hP.sideValue_le_sideValue hκ hκ₁ hzN hpN ho₁ hd fun q => by
      rw [hdiff]; nlinarith [(hle q).2, ht.1]
    refine e ▸ lt_of_le_of_ne h2.1 fun heq => ?_
    exact lt_irrefl _ (heq ▸ h2.2 (by rw [heq, e]; norm_num) (by rw [heq, e]; norm_num)
      fun q hq => by rw [hdiff]; nlinarith [(hlt q hq).2, ht.1])

end IsTwoSided

end FloerLinks.Lattice

end

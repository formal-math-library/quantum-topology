/-
Lemmas only: the faces next to a point of a rounding.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.FacesAtPoint
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedTopology
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.RoundedSide
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.CubeExtensions

/-!
# The faces next to a point of a rounding

The faces of the sector of a point of a rounding that come near it are pairwise in one sector, and
nearby points of the rounding have no others.  A point of the edge that is not pure has a face of
the other sign as near as the overlap, and next to each inner point of a face there is, at a small
overlap, a point of the edge that sees this face alone.

## Main definitions

* `FloerLinks.Lattice.IsNearFace`

## Main results

* `FloerLinks.Lattice.eventually_isNearFace`
* `FloerLinks.Lattice.exists_isNearFace_of_not_isPureAt`
* `FloerLinks.Lattice.exists_frontier_near`
-/

noncomputable section

open Set Filter Topology Grid.Cubical

namespace FloerLinks.Lattice

/-- A face of the region in the sector of a point, within a distance of it. -/
def IsNearFace (N : ℕ) (L : Layout) (c₀ : Vertex) (r : ℝ) (y : Space) (s : L.squares)
    (up : Bool) : Prop :=
  L.IsFaceOf c₀ s up ∧ InSector L.sheets (cubeOf N y) ((s : Square).cubeOn up) ∧
    ∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ r

variable {N : ℕ} {κ r : ℝ} {L : Layout} {c₀ : Vertex} {y : Space} {s t : L.squares}
  {us ut : Bool}

/-- A near face is one at a larger distance. -/
theorem IsNearFace.mono {r' : ℝ} (h : IsNearFace N L c₀ r y s us) (hr : r ≤ r') :
    IsNearFace N L c₀ r' y s us :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ hz => ⟨hz.1, hz.2.trans hr⟩⟩

/-- A near face has the nearest vertex as a corner, with its cube in the sector of the point. -/
theorem IsNearFace.exists_octant (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsNearFace N L c₀ r y s us) (hr : r < 1 / 4) :
    ∃ o, (s : Square).cubeOn us = octantCube (vertexNear N y) o ∧
      SameSector L.sheets (vertexNear N y) (octantOf N y) o := by
  obtain ⟨z, hz, hd⟩ := h.2.2
  obtain ⟨o, ho, hou⟩ := exists_octantFace_of_close (v := vertexNear N y) hz (fun q => by
    have h₁ : |pointCoord q z - pointCoord q (latticeCoords N y)| ≤ r := by
      rw [show pointCoord q z - pointCoord q (latticeCoords N y) =
        pointCoord q (z - latticeCoords N y) by cases q <;> rfl]
      exact (abs_pointCoord_le q _).trans hd
    calc |pointCoord q z - normalCoord q (vertexNear N y)|
        ≤ |pointCoord q z - pointCoord q (latticeCoords N y)| +
          |pointCoord q (latticeCoords N y) - normalCoord q (vertexNear N y)| := abs_sub_le _ _ _
      _ < 1 := by
        have := abs_sub_nearestVertex (latticeCoords N y) q
        unfold vertexNear
        linarith) us
  have e := cubeOn_eq_octantCube ho hou
  refine ⟨o, e, ?_⟩
  have hsec := h.2.1
  rw [e, cubeOf, inSector_iff hac] at hsec
  exact hsec

/-- Two near faces are in one sector. -/
theorem IsNearFace.inSector (hac : ∀ u, IsAcuteAt L.sheets u) (hs : IsNearFace N L c₀ r y s us)
    (ht : IsNearFace N L c₀ r y t ut) (hr : r < 1 / 4) :
    InSector L.sheets ((s : Square).cubeOn us) ((t : Square).cubeOn ut) := by
  obtain ⟨o, eo, ho⟩ := hs.exists_octant hac hr
  obtain ⟨o', eo', ho'⟩ := ht.exists_octant hac hr
  rw [eo, eo', inSector_iff hac]
  exact ho.symm.trans ho'

/-- **Nearby points of the rounding have no other near faces.** -/
theorem eventually_isNearFace (hac : ∀ u, IsAcuteAt L.sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1)
    (hy : y ∈ roundedPart N κ L.sheets c₀) (hr : r < 1 / 4) :
    ∀ᶠ y' in 𝓝 y, y' ∈ roundedPart N κ L.sheets c₀ → ∀ (s : L.squares) us,
      IsNearFace N L c₀ r y' s us → IsNearFace N L c₀ r y s us := by
  obtain ⟨T, hT⟩ := exists_latticeCoords_eq N
  have hcont : Continuous (latticeCoords N) := hT ▸ T.continuous
  have hv : IsNear (vertexNear N y) (latticeCoords N y) := isNear_nearestVertex _
  have hfar : ∀ᶠ y' in 𝓝 y, ∀ s : L.squares,
      (∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y'‖ ≤ r) →
        ∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ r := by
    refine eventually_all.2 fun s => ?_
    by_cases hs : ∃ z ∈ (s : Square).carrier, ‖z - latticeCoords N y‖ ≤ r
    · exact Eventually.of_forall fun _ _ => hs
    have hcl : IsClosed {p : ℝ × ℝ × ℝ | ∃ z ∈ (s : Square).carrier, ‖z - p‖ ≤ r} := by
      rcases lt_or_ge r 0 with hr0 | hr0
      · have : {p : ℝ × ℝ × ℝ | ∃ z ∈ (s : Square).carrier, ‖z - p‖ ≤ r} = ∅ :=
          eq_empty_of_forall_notMem fun p ⟨z, _, hz⟩ => by linarith [norm_nonneg (z - p)]
        rw [this]
        exact isClosed_empty
      have hK : IsCompact (s : Square).carrier :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have e : {p : ℝ × ℝ × ℝ | ∃ z ∈ (s : Square).carrier, ‖z - p‖ ≤ r} =
          Metric.cthickening r (s : Square).carrier := by
        ext p
        rw [hK.cthickening_eq_biUnion_closedBall hr0]
        simp only [mem_iUnion, mem_ofPred_eq, exists_prop, Metric.mem_closedBall, dist_eq_norm']
      rw [e]
      exact Metric.isClosed_cthickening
    exact ((hcont.tendsto y).eventually (hcl.isOpen_compl.mem_nhds hs)).mono
      fun y' hy' h' => absurd h' hy'
  filter_upwards [eventually_isNear_latticeCoords hv, hfar,
    (contDiff_sectorValue.continuous.tendsto y).eventually
      (lt_mem_nhds (show (7 / 8 : ℝ) < sectorValue N κ L.sheets (vertexNear N y) (octantOf N y) y by
        linarith [hy.2]))] with y' hv' hfar' hval _ s us hs
  refine ⟨hs.1, ?_, hfar' s hs.2.2⟩
  obtain ⟨a, ea, ha⟩ := exists_sameSector_of_mem_closedCube hκ hκ₁ hv' hval
    (mem_closedCube_cubeOf N y')
  obtain ⟨z, hz, hd⟩ := hfar' s hs.2.2
  obtain ⟨b, hb, hbu⟩ := exists_octantFace_of_close (v := vertexNear N y) hz (fun q => by
    have h₁ : |pointCoord q z - pointCoord q (latticeCoords N y)| ≤ r := by
      rw [show pointCoord q z - pointCoord q (latticeCoords N y) =
        pointCoord q (z - latticeCoords N y) by cases q <;> rfl]
      exact (abs_pointCoord_le q _).trans hd
    calc |pointCoord q z - normalCoord q (vertexNear N y)|
        ≤ |pointCoord q z - pointCoord q (latticeCoords N y)| +
          |pointCoord q (latticeCoords N y) - normalCoord q (vertexNear N y)| := abs_sub_le _ _ _
      _ < 1 := by
        have := abs_sub_nearestVertex (latticeCoords N y) q
        unfold vertexNear
        linarith) us
  have e := cubeOn_eq_octantCube hb hbu
  have hsec := hs.2.1
  rw [e, ← ea, inSector_iff hac] at hsec
  rw [e, cubeOf, inSector_iff hac]
  exact ha.trans hsec

/-- The distance to a square from the coordinates. -/
theorem exists_mem_carrier_near {p : ℝ × ℝ × ℝ} {v : Vertex} {o : Octant} {q₀ : Plane} {d : ℝ}
    (hd : 0 ≤ d) (hplane : |pointCoord q₀ p - normalCoord q₀ v| ≤ d)
    (hside : ∀ q, q ≠ q₀ → if o.side q then -d ≤ pointCoord q p - normalCoord q v ∧
      pointCoord q p - normalCoord q v ≤ 1 else -1 ≤ pointCoord q p - normalCoord q v ∧
      pointCoord q p - normalCoord q v ≤ d) :
    ∃ z ∈ (octantFace v o q₀).carrier, ‖z - p‖ ≤ d := by
  refine ⟨ofCoord fun q => if q = q₀ then (normalCoord q v : ℝ) else if o.side q then
    max (pointCoord q p) (normalCoord q v) else min (pointCoord q p) (normalCoord q v),
    mem_carrier_iff.2 ?_, ?_⟩
  · have key : ∀ o' : Octant, (∀ q, q ≠ q₀ → o'.side q = o.side q) →
        ofCoord (fun q => if q = q₀ then (normalCoord q v : ℝ) else if o.side q then
          max (pointCoord q p) (normalCoord q v) else min (pointCoord q p) (normalCoord q v)) ∈
          closedCube (octantCube v o') := fun o' ho' q => by
      rw [normalCoord_octantCube, pointCoord_ofCoord]
      by_cases hq : q = q₀
      · subst hq
        simp only [if_pos]
        cases o'.side q <;> simp
      · rw [if_neg hq, ho' q hq]
        have := hside q hq
        cases hs : o.side q <;> simp [hs] at this ⊢ <;>
          linarith [this.1, this.2]
    have e₁ := cubeOn_octantFace v o q₀
    have e₂ := cubeOn_octantFace v (o.flip q₀) q₀
    rw [octantFace_flip, Octant.side_flip_self] at e₂
    have k₁ := key o fun _ _ => rfl
    have k₂ := key (o.flip q₀) fun q hq => o.side_flip_of_ne hq
    cases hs : o.side q₀ <;> rw [hs] at e₁ e₂
    · exact ⟨e₂.symm ▸ k₂, e₁.symm ▸ k₁⟩
    · exact ⟨e₁.symm ▸ k₁, e₂.symm ▸ k₂⟩
  · have key : ∀ q, |pointCoord q (ofCoord (fun q => if q = q₀ then (normalCoord q v : ℝ)
        else if o.side q then max (pointCoord q p) (normalCoord q v)
        else min (pointCoord q p) (normalCoord q v)) - p)| ≤ d := fun q => by
      rw [show ∀ a : ℝ × ℝ × ℝ, pointCoord q (a - p) = pointCoord q a - pointCoord q p from
        fun a => by cases q <;> rfl, pointCoord_ofCoord]
      by_cases hq : q = q₀
      · subst hq
        rw [if_pos rfl, abs_sub_comm]
        exact hplane
      · rw [if_neg hq]
        have := hside q hq
        cases hs : o.side q <;> simp [hs] at this ⊢
        · rcases min_cases (pointCoord q p) (normalCoord q v : ℝ) with ⟨e, -⟩ | ⟨e, h'⟩ <;>
            rw [e] <;> simp [abs_le] <;> and_intros <;> linarith [this.2]
        · rcases max_cases (pointCoord q p) (normalCoord q v : ℝ) with ⟨e, -⟩ | ⟨e, h'⟩ <;>
            rw [e] <;> simp [abs_le] <;> and_intros <;> linarith [this.1]
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨key .yz, key .xz, key .xy⟩

/-- **Where the edge is not pure there is a face of the other sign**, as near as the overlap. -/
theorem exists_isNearFace_of_not_isPureAt (hκ : 0 < κ)
    (hy : y ∈ roundedPart N κ L.sheets c₀) {b : Bool} (hb : ¬IsPureAt N κ L y b) :
    ∃ (s : L.squares) (up : Bool), IsNearFace N L c₀ κ y s up ∧
      L.sideFactor s up = if b then 1 else -1 := by
  set v := vertexNear N y
  set p := latticeCoords N y
  simp only [IsPureAt] at hb
  push Not at hb
  obtain ⟨o, q₀, hsec, hexp, hw, hw', hsign⟩ := hb
  have hmag : ∀ q, pointCoord q (magnified N κ v y) - normalCoord q v =
      (pointCoord q p - normalCoord q v) / κ := fun q => by
    cases q <;> simp [magnified, pointCoord, normalCoord, latticeCoords, p]
  have hplane : |pointCoord q₀ p - normalCoord q₀ v| ≤ κ := by
    have := abs_sub_lt_of_octantWeight_pos hw hw'
    rw [hmag, abs_div, abs_of_pos hκ, div_lt_iff₀ hκ] at this
    nlinarith
  refine ⟨⟨octantFace v o q₀, hexp⟩, o.side q₀, ⟨⟨hexp, ?_⟩, ?_, ?_⟩, ?_⟩
  · rw [cubeOn_octantFace]
    exact hy.1.trans hsec.sameRegion
  · rw [cubeOn_octantFace]
    exact ⟨v, _, o, rfl, rfl, hsec⟩
  · refine exists_mem_carrier_near hκ.le hplane fun q _ => ?_
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_nearestVertex p q)
    have hpos := (octantWeight_pos_iff.1 hw) q
    rw [hmag] at hpos
    set t := pointCoord q p - (normalCoord q v : ℝ) with ht
    have h₁' : -(1 / 2) ≤ t := h₁
    have h₂' : t ≤ 1 / 2 := h₂
    cases hs : o.side q <;> simp [sideWeight, hs] at hpos ⊢
    · refine ⟨by linarith, le_of_not_gt fun hgt => ?_⟩
      rw [step_of_ge (by rw [le_div_iff₀ hκ]; linarith)] at hpos
      exact lt_irrefl _ hpos
    · refine ⟨le_of_not_gt fun hlt => ?_, by linarith⟩
      rw [step_of_le (by rw [div_le_iff₀ hκ]; linarith)] at hpos
      exact lt_irrefl _ hpos
  · have hiff : IsNegFace L.sheets L.neg v o q₀ ↔ L.neg (octantFace v o q₀) = o.side q₀ :=
      and_iff_right hexp
    unfold Layout.sideFactor
    have key : (L.neg (octantFace v o q₀) = o.side q₀) ↔ b = false := by
      rw [← hiff]; cases b <;> simp at hsign ⊢ <;> exact hsign
    cases b <;> simp [key]

/-- **Next to an inner point of a face** the edge of the rounding has, at every small overlap, a
point that sees this face only. -/
theorem exists_frontier_near (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u) {s : Square}
    {up : Bool} (hs : L.IsFaceOf c₀ s up) {z : ℝ × ℝ × ℝ} (hz : z ∈ s.carrier)
    (hin : ∀ q, q ≠ s.plane → (normalCoord q s.base : ℝ) < pointCoord q z ∧
      pointCoord q z < normalCoord q s.base + 1) :
    ∃ ν > 0, ∀ κ ∈ Ioc 0 ν, ∃ y ∈ frontier (roundedPart N κ L.sheets c₀),
      ‖latticeCoords N y - z‖ ≤ κ ∧ InSector L.sheets (cubeOf N y) (s.cubeOn up) ∧
      IsPureAt N κ L y (decide (L.neg s = up)) := by
  obtain ⟨τ, ⟨hτ₀, hτ₁⟩, hτ⟩ : ∃ τ ∈ Set.Ioo (0 : ℝ) (1 / 4), step τ = 15 / 16 := by
    refine intermediate_value_Ioo (by norm_num) contDiff_step.continuous.continuousOn ⟨?_, ?_⟩
    · have h := step_neg 0
      rw [neg_zero] at h
      linarith
    · rw [step_of_ge (le_refl _)]
      norm_num
  obtain ⟨d, hd, hd1, hdin⟩ : ∃ d > 0, d ≤ 1 ∧ ∀ q, q ≠ s.plane →
      (normalCoord q s.base : ℝ) + d ≤ pointCoord q z ∧
        pointCoord q z ≤ normalCoord q s.base + 1 - d := by
    have hq : ∀ q, ∃ d : ℝ, 0 < d ∧ (q ≠ s.plane → (normalCoord q s.base : ℝ) + d ≤ pointCoord q z ∧
        pointCoord q z ≤ normalCoord q s.base + 1 - d) := fun q => by
      by_cases hq : q = s.plane
      · exact ⟨1, one_pos, fun h' => absurd hq h'⟩
      · obtain ⟨h₁, h₂⟩ := hin q hq
        refine ⟨min (pointCoord q z - normalCoord q s.base)
          (normalCoord q s.base + 1 - pointCoord q z), lt_min (by linarith) (by linarith),
          fun _ => ⟨?_, ?_⟩⟩
        · linarith [min_le_left (pointCoord q z - normalCoord q s.base)
            ((normalCoord q s.base : ℝ) + 1 - pointCoord q z)]
        · linarith [min_le_right (pointCoord q z - normalCoord q s.base)
            ((normalCoord q s.base : ℝ) + 1 - pointCoord q z)]
    choose d hd hd' using hq
    refine ⟨min 1 (min (d .xy) (min (d .xz) (d .yz))),
      lt_min one_pos (lt_min (hd _) (lt_min (hd _) (hd _))), min_le_left _ _, fun q hq => ?_⟩
    obtain ⟨h₁, h₂⟩ := hd' q hq
    have : min 1 (min (d .xy) (min (d .xz) (d .yz))) ≤ d q := by cases q <;> simp
    constructor <;> linarith
  refine ⟨d, hd, fun κ hκ => ?_⟩
  obtain ⟨hκ₀, hκd⟩ := hκ
  have hκ₁ : κ ≤ 1 := hκd.trans hd1
  set p : ℝ × ℝ × ℝ := ofCoord fun q => if q = s.plane then
    (normalCoord q s.base : ℝ) + (if up then κ * τ else -(κ * τ)) else pointCoord q z
  set y := latticeSpace N p
  have hp : latticeCoords N y = p := latticeCoords_latticeSpace hN p
  have hκτ : κ * τ < 1 / 4 := by nlinarith
  have hκτ₀ : 0 < κ * τ := mul_pos hκ₀ hτ₀
  set v := vertexNear N y
  have hvp : ∀ q, |pointCoord q p - normalCoord q v| ≤ 1 / 2 := fun q => by
    have := abs_sub_nearestVertex (latticeCoords N y) q
    rw [hp] at this; simpa only [v, vertexNear, hp] using this
  -- the face at the nearest vertex
  have hclose : ∀ q, |pointCoord q z - normalCoord q v| < 1 := fun q => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hvp q)
    rw [pointCoord_ofCoord] at h₁ h₂
    by_cases hq : q = s.plane
    · subst hq
      rw [pointCoord_eq_of_mem_carrier hz, abs_lt]
      simp only [if_pos] at h₁ h₂
      cases up <;> simp at h₁ h₂ <;> constructor <;> linarith
    · rw [if_neg hq] at h₁ h₂
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨a, ha, hau⟩ := exists_octantFace_of_close hz hclose up
  have hcube := cubeOn_eq_octantCube ha hau
  have hexp : IsExposed L.sheets v a s.plane := show octantFace v a _ ∈ L.sheets from ha.symm ▸ hs.1
  have hvs : normalCoord s.plane v = normalCoord s.plane s.base := by
    have := congrArg (fun x : Square => normalCoord s.plane x.base) ha
    simp only [normalCoord_base_octantFace, ↓reduceIte] at this
    exact this
  have hpin : p ∈ openCube (s.cubeOn up) := fun q => by
    rw [pointCoord_ofCoord]
    by_cases hq : q = s.plane
    · subst hq
      obtain ⟨b, P⟩ := s
      cases P <;> cases up <;> simp [Square.cubeOn, normalCoord, Plane.normal] <;>
        constructor <;> linarith
    · obtain ⟨b, P⟩ := s
      obtain ⟨h₁, h₂⟩ := hin q hq
      rw [if_neg hq]
      cases P <;> cases q <;> cases up <;>
        first
          | exact absurd rfl hq
          | (simp [Square.cubeOn, normalCoord, Plane.normal] at h₁ h₂ ⊢
             constructor <;> linarith)
  have hcubeOf : cubeOf N y = s.cubeOn up := by
    rw [cubeOf_eq_cubeAt, hp]
    refine ext_normalCoord fun q => ?_
    have e : normalCoord q (cubeAt p) = ⌊pointCoord q p⌋ := by cases q <;> rfl
    rw [e, Int.floor_eq_iff]
    exact ⟨(hpin q).1.le, (hpin q).2⟩
  have hoct : octantOf N y = a := by
    refine octantCube_injective v (?_ : octantCube v _ = octantCube v a)
    rw [← hcube, ← hcubeOf]
    rfl
  -- the weights
  have hside : ∀ q, q ≠ s.plane →
      sideWeight (a.side q) ((pointCoord q p - normalCoord q v) / κ) = 1 := fun q hq => by
    obtain ⟨h₁, h₂⟩ := hdin q hq
    obtain ⟨k₁, k₂⟩ := hpin q
    rw [hcube, normalCoord_octantCube] at k₁ k₂
    have hpz : pointCoord q p = pointCoord q z := by rw [pointCoord_ofCoord, if_neg hq]
    have hb : normalCoord q s.base = normalCoord q v - if a.side q then 0 else 1 := by
      have := congrArg (fun x : Square => normalCoord q x.base) ha
      simp only [normalCoord_base_octantFace, if_neg hq, normalCoord_octantCube] at this
      exact this.symm
    rw [hb] at h₁ h₂
    cases hs' : a.side q <;> simp [hs'] at h₁ h₂ ⊢ <;> simp only [sideWeight] <;>
      simp only [Bool.false_eq_true, if_false, if_true]
    · rw [step_of_le (by rw [div_le_iff₀ hκ₀, hpz]; linarith)]
      ring
    · exact step_of_ge (by rw [le_div_iff₀ hκ₀, hpz]; linarith)
  have hpl : sideWeight up ((pointCoord s.plane p - normalCoord s.plane v) / κ) = 15 / 16 := by
    have e : (pointCoord s.plane p - normalCoord s.plane v) / κ = if up then τ else -τ := by
      rw [pointCoord_ofCoord, if_pos rfl, hvs]
      cases up <;> simp <;> field_simp
    rw [e]
    cases up <;> simp [sideWeight, step_neg, hτ]
  have hmag : ∀ q, pointCoord q (magnified N κ v y) - normalCoord q v =
      (pointCoord q p - normalCoord q v) / κ := fun q => by
    rw [← hp]
    cases q <;> simp [magnified, pointCoord, normalCoord, latticeCoords]
  have hweight : ∀ b : Octant, octantWeight v b (magnified N κ v y) ≠ 0 →
      b = a ∨ b = a.flip s.plane := fun b hb => by
    have hq : ∀ q, q ≠ s.plane → b.side q = a.side q := fun q hq => by
      have h1 := hside q hq
      have := (Finset.prod_ne_zero_iff.1 hb) q (mem_planes q)
      rw [hmag] at this
      by_contra hne
      rw [Bool.eq_not.2 hne] at this
      revert this h1
      cases a.side q <;> simp [sideWeight] <;> intros <;> linarith
    by_cases he : b.side s.plane = a.side s.plane
    · exact .inl (Octant.ext_side fun q => (eq_or_ne q s.plane).elim (fun e => e ▸ he) (hq q))
    · refine .inr (Octant.ext_side fun q => ?_)
      rcases eq_or_ne q s.plane with rfl | hne
      · rw [Octant.side_flip_self]
        exact Bool.eq_not.2 he
      · rw [Octant.side_flip_of_ne _ hne, hq q hne]
  have hnot : ¬SameSector L.sheets v a (a.flip s.plane) := fun h' =>
    ((hac v).sameSector_flip_iff.1 h') hexp
  have hvalue : sectorValue N κ L.sheets v a y = 15 / 16 := by
    rw [sectorValue, sectorFun]
    rw [Finset.sum_eq_single_of_mem a mem_sector_self fun b hb hba => ?_]
    · have hq : ∀ q, sideWeight (a.side q) (pointCoord q (magnified N κ v y) - normalCoord q v) =
          if q = s.plane then 15 / 16 else 1 := fun q => by
        rw [hmag]
        split_ifs with hq
        · subst hq
          rw [hau, hpl]
        · exact hside q hq
      simp only [octantWeight, hq]
      obtain ⟨bb, P⟩ := s
      cases P <;> simp [planes]
    · by_contra hne
      rcases hweight b hne with e | e
      · exact hba e
      · exact hnot (e ▸ mem_sector.1 hb)
  have hmem : y ∈ roundedPart N κ L.sheets c₀ :=
    ⟨hcubeOf.symm ▸ hs.2, by rw [hoct, hvalue]⟩
  refine ⟨y, (mem_frontier_roundedPart_iff hN hac hκ₀ hκ₁).2 ⟨hmem, by rw [hoct, hvalue]⟩, ?_, ?_,
    fun o q ho he hw hw' => ?_⟩
  · rw [hp]
    have key : ∀ q, |pointCoord q (p - z)| ≤ κ := fun q => by
      rw [show pointCoord q (p - z) = pointCoord q p - pointCoord q z by cases q <;> rfl,
        pointCoord_ofCoord]
      by_cases hq : q = s.plane
      · subst hq
        rw [if_pos rfl, pointCoord_eq_of_mem_carrier hz, add_sub_cancel_left]
        cases up <;> simp [abs_of_pos hκ₀, abs_of_pos hτ₀] <;> nlinarith
      · rw [if_neg hq, sub_self, abs_zero]
        exact hκ₀.le
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨key .yz, key .xz, key .xy⟩
  · exact ⟨v, a, a, hcubeOf.symm ▸ hcube.symm, hcube.symm, .refl⟩
  · change SameSector L.sheets v (octantOf N y) o at ho
    rw [hoct] at ho
    change 0 < octantWeight v o (magnified N κ v y) at hw
    obtain rfl : o = a := (hweight o hw.ne').resolve_right fun e => hnot (e ▸ ho)
    obtain rfl : q = s.plane := by
      change 0 < octantWeight v (o.flip q) (magnified N κ v y) at hw'
      rcases hweight _ hw'.ne' with e | e
      · have := congrArg (fun x : Octant => x.side q) e
        simp at this
      · by_contra hne
        have := congrArg (fun x : Octant => x.side q) e
        simp [Octant.side_flip_of_ne _ hne] at this
    rw [show IsNegFace L.sheets L.neg (vertexNear N y) o s.plane ↔
      L.neg s = up from (and_iff_right hexp).trans (by rw [ha, hau])]
    simp

end FloerLinks.Lattice

end

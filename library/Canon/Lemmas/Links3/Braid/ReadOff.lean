/-
The crossings of the picture of a closed braid, in polar coordinates.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Tail
import Canon.Lemmas.Diagram.ClosedBraid.Angle
import Canon.Lemmas.Diagram.ClosedBraid.Picture
import Canon.Lemmas.Diagram.Presents

/-!
# The crossings of a closed braid around its axis

Seen from above, the closed braid of a word on `n` strands has one crossing for each letter.  The
crossing of the letter `j` lies at the angle `Braid.ClosedBraid.letterAngle w j`.  The strands that
the letter does not exchange pass there at whole distances from the axis: as many as there are
slots to the left of the letter pass farther out than the crossing, the others nearer to the axis.

## Main results

* `Braid.IsClosedBraidFrom.crossings_eq_range`: the crossings in polar coordinates.
* `Braid.IsClosedBraidFrom.exists_of_mem_crossings`: the polar coordinates of a crossing.
* `Braid.IsClosedBraidFrom.encard_outside`: the number of points farther out than a crossing.
* `Braid.IsClosedBraidFrom.encard_inside`: the number of points between a crossing and the axis.
* `Braid.IsClosedBraidFrom.localWrithe_crossing`: the sign of a crossing.
-/

open scoped Manifold

open Diagram

namespace Braid

open ClosedBraid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- The distance from the axis of the crossing of the letter `j`. -/
noncomputable def crossingRadius (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) : ℝ :=
  n - ((w.get j).1.val + 1 / 2)

/-- A crossing does not lie on the axis. -/
theorem crossingRadius_pos (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) :
    0 < crossingRadius w j := by
  have h : (w.get j).1.val + 1 < n := Nat.add_lt_of_lt_sub (w.get j).1.isLt
  have h' : ((w.get j).1.val : ℝ) + 1 < n := by exact_mod_cast h
  rw [crossingRadius]
  linarith

/-- The distance from the axis, at the angle of a letter, of a strand that the letter does not
exchange. -/
theorem strandPos_letterAngle_fst (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n)
    (h : (posAt w j.val k).val ≠ (w.get j).1.val)
    (h' : (posAt w j.val k).val ≠ (w.get j).1.val + 1) :
    (strandPos w k (letterAngle w j)).1 = n - (posAt w j.val k).val := by
  rw [strandPos_eq_pagePos, lapDepth_letterAngle, lapStrand_letterAngle]
  simp only [pagePos]
  rw [strand_eq_halfTurn w k j (by linarith) (by linarith)]
  exact congrArg (fun x : ℂ => (n : ℝ) - x.re) (halfTurn_other _ h h' _)

/-- The distance from the axis, at the angle of a letter, of a strand that the letter exchanges. -/
theorem strandPos_letterAngle_fst_of_mem (w : List (Fin (n - 1) × Bool)) (j : Fin w.length)
    (k : Fin n) (h : (posAt w j.val k).val = (w.get j).1.val ∨
      (posAt w j.val k).val = (w.get j).1.val + 1) :
    (strandPos w k (letterAngle w j)).1 = crossingRadius w j := by
  rw [strandPos_eq_pagePos, lapDepth_letterAngle, lapStrand_letterAngle]
  simp only [pagePos]
  rw [strand_mid_re w k j h, crossingRadius]

/-- At the angle of a letter, a strand passes farther out than the crossing exactly when it is in
a slot to the left of the letter. -/
theorem crossingRadius_lt_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n) :
    crossingRadius w j < (strandPos w k (letterAngle w j)).1 ↔
      (posAt w j.val k).val < (w.get j).1.val := by
  by_cases h : (posAt w j.val k).val = (w.get j).1.val ∨
      (posAt w j.val k).val = (w.get j).1.val + 1
  · rw [strandPos_letterAngle_fst_of_mem w j k h]
    simp only [lt_self_iff_false, false_iff]
    omega
  · rw [not_or] at h
    rw [strandPos_letterAngle_fst w j k h.1 h.2, crossingRadius]
    constructor
    · intro h'
      have h2 : ((posAt w j.val k).val : ℝ) < (w.get j).1.val + 1 := by linarith
      have h3 : (posAt w j.val k).val < (w.get j).1.val + 1 := by exact_mod_cast h2
      omega
    · intro h'
      have h2 : ((posAt w j.val k).val : ℝ) < (w.get j).1.val := by exact_mod_cast h'
      linarith

/-- At the angle of a letter, a strand passes nearer to the axis than the crossing exactly when it
is in a slot to the right of the letter. -/
theorem lt_crossingRadius_iff (w : List (Fin (n - 1) × Bool)) (j : Fin w.length) (k : Fin n) :
    (strandPos w k (letterAngle w j)).1 < crossingRadius w j ↔
      (w.get j).1.val + 1 < (posAt w j.val k).val := by
  by_cases h : (posAt w j.val k).val = (w.get j).1.val ∨
      (posAt w j.val k).val = (w.get j).1.val + 1
  · rw [strandPos_letterAngle_fst_of_mem w j k h]
    simp only [lt_self_iff_false, false_iff]
    omega
  · rw [not_or] at h
    rw [strandPos_letterAngle_fst w j k h.1 h.2, crossingRadius]
    constructor
    · intro h'
      have h2 : ((w.get j).1.val : ℝ) < (posAt w j.val k).val := by linarith
      have h3 : (w.get j).1.val < (posAt w j.val k).val := by exact_mod_cast h2
      omega
    · intro h'
      have h2 : ((w.get j).1.val : ℝ) + 1 < (posAt w j.val k).val := by exact_mod_cast h'
      linarith

namespace IsClosedBraidFrom

/-- A ray from the axis meets the picture of a closed braid in the points of its strands. -/
theorem exists_apply_eq_polarPoint_iff (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) {s : ℝ} (hs : 0 < s) (φ : ℝ) :
    (∃ i t, D i t = polarPoint 0 s φ) ↔ ∃ k, (strandPos w k φ).1 = s := by
  have hpolar : ∀ (p : ℝ × ℝ) θ, vertProj (cyl p θ) = polarPoint 0 p.1 θ := fun p θ => by
    rw [vertProj_cyl]
    ext l
    fin_cases l <;> simp [polarPoint]
  constructor
  · rintro ⟨i, t, hit⟩
    rw [hD.1, show polarPoint 0 s φ = vertProj (cyl (s, 0) φ) from (hpolar (s, 0) φ).symm,
      h.2 i t] at hit
    obtain ⟨hr, z, hz⟩ := (vertProj_cyl_eq_iff (strandPos_fst_pos w _ _) hs).1 hit
    refine ⟨(strandPerm w ^ z) (f i), ?_⟩
    rw [← strandPos_add_int, show φ + z * (2 * Real.pi) =
      Function.minimalPeriod (strandPerm w) (f i) * t by linarith]
    exact hr
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, (h.diagram_paramOf hD k φ).trans (hpolar _ _)⟩

/-- The crossing of a letter, in polar coordinates. -/
theorem apply_dart (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m} (hD : D.IsProjectionOf L)
    (j : Fin w.length) : D (h.dartComp (j, 0)) (h.dartParam (j, 0)) =
      polarPoint 0 (crossingRadius w j) (letterAngle w j) := by
  have hl := left_dartSlot w j zmod4_zero_not_odd
  rw [lapStrand_letterAngle] at hl
  refine (h.diagram_paramOf hD _ _).trans ?_
  rw [vertProj_cyl, strandPos_letterAngle_fst_of_mem w j _ (Or.inl hl)]
  ext l
  fin_cases l <;> simp [polarPoint]

/-- **The crossings of the picture of a closed braid**, one for each letter. -/
theorem crossings_eq_range (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) :
    D.crossings = Set.range fun j => polarPoint 0 (crossingRadius w j) (letterAngle w j) := by
  rw [← (h.bijOn_dart hD).image_eq, Set.image_univ]
  congr 1
  ext1 j
  exact h.apply_dart hD j

/-- A crossing of the picture of a closed braid whose angle is taken in the first turn has the polar
coordinates of the crossing of a letter. -/
theorem exists_of_mem_crossings (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioo 0 (0 + 2 * Real.pi))
    (hp : polarPoint 0 r θ ∈ D.crossings) :
    ∃ j, r = crossingRadius w j ∧ θ = letterAngle w j := by
  rw [h.crossings_eq_range hD] at hp
  obtain ⟨j, hj⟩ := hp
  obtain ⟨h1, m, hm⟩ := (polarPoint_eq_iff hr (crossingRadius_pos w j)).1 hj.symm
  have h2 := letterAngle_pos w j
  have h3 := letterAngle_lt w j
  have hm1 : (m : ℝ) < 1 := by
    by_contra hc
    nlinarith [hθ.2, Real.pi_pos, not_lt.1 hc]
  have hm2 : (-1 : ℝ) < m := by
    by_contra hc
    nlinarith [hθ.1, Real.pi_pos, not_lt.1 hc]
  obtain rfl : m = 0 := by
    have h4 : m < 1 := by exact_mod_cast hm1
    have h5 : -1 < m := by exact_mod_cast hm2
    omega
  exact ⟨j, h1, by simpa using hm⟩

/-- **The points farther out than a crossing** on its ray are as many as the slots to the left of
the letter. -/
theorem encard_outside (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    {s | crossingRadius w j < s ∧ ∃ i t, D i t = polarPoint 0 s (letterAngle w j)}.encard =
      (w.get j).1.val := by
  have hn : (w.get j).1.val + 1 < n := Nat.add_lt_of_lt_sub (w.get j).1.isLt
  have hset : {s | crossingRadius w j < s ∧ ∃ i t, D i t = polarPoint 0 s (letterAngle w j)} =
      (fun q : ℕ => (n : ℝ) - q) '' (Finset.range (w.get j).1.val : Set ℕ) := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨hs, hk⟩
      obtain ⟨k, rfl⟩ := (h.exists_apply_eq_polarPoint_iff hD
        ((crossingRadius_pos w j).trans hs) _).1 hk
      have hk' := (crossingRadius_lt_iff w j k).1 hs
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_range.2 hk'),
        (strandPos_letterAngle_fst w j k (by omega) (by omega)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' := Finset.mem_range.1 (Finset.mem_coe.1 hq)
      set k : Fin n := (posAt w j.val).symm ⟨q, by omega⟩ with hk
      have hpos : (posAt w j.val k).val = q := by rw [hk, Equiv.apply_symm_apply]
      have e := strandPos_letterAngle_fst w j k (by omega) (by omega)
      rw [hpos] at e
      have hlt := (crossingRadius_lt_iff w j k).2 (by omega)
      rw [e] at hlt
      exact ⟨hlt, (h.exists_apply_eq_polarPoint_iff hD ((crossingRadius_pos w j).trans hlt) _).2
        ⟨k, e⟩⟩
  rw [hset, Function.Injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]
  intro a b hab
  have : (a : ℝ) = b := by simpa using hab
  exact_mod_cast this

/-- **The points between a crossing and the axis** on its ray are as many as the slots to the right
of the letter. -/
theorem encard_inside (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    {s | (0 < s ∧ s < crossingRadius w j) ∧
      ∃ i t, D i t = polarPoint 0 s (letterAngle w j)}.encard =
        (n - ((w.get j).1.val + 2) : ℕ) := by
  have hn : (w.get j).1.val + 1 < n := Nat.add_lt_of_lt_sub (w.get j).1.isLt
  have hset : {s | (0 < s ∧ s < crossingRadius w j) ∧
      ∃ i t, D i t = polarPoint 0 s (letterAngle w j)} =
      (fun q : ℕ => (n : ℝ) - q) '' (Finset.Ico ((w.get j).1.val + 2) n : Set ℕ) := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨⟨h0, hs⟩, hk⟩
      obtain ⟨k, rfl⟩ := (h.exists_apply_eq_polarPoint_iff hD h0 _).1 hk
      have hk' := (lt_crossingRadius_iff w j k).1 hs
      exact ⟨_, Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hk', (posAt w j.val k).isLt⟩),
        (strandPos_letterAngle_fst w j k (by omega) (by omega)).symm⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' := Finset.mem_Ico.1 (Finset.mem_coe.1 hq)
      set k : Fin n := (posAt w j.val).symm ⟨q, hq'.2⟩ with hk
      have hpos : (posAt w j.val k).val = q := by rw [hk, Equiv.apply_symm_apply]
      have e := strandPos_letterAngle_fst w j k (by omega) (by omega)
      rw [hpos] at e
      have hlt := (lt_crossingRadius_iff w j k).2 (by omega)
      have h0 := strandPos_fst_pos w k (letterAngle w j)
      rw [e] at hlt h0
      exact ⟨⟨h0, hlt⟩, (h.exists_apply_eq_polarPoint_iff hD h0 _).2 ⟨k, e⟩⟩
  rw [hset, Function.Injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Nat.card_Ico]
  intro a b hab
  have : (a : ℝ) = b := by simpa using hab
  exact_mod_cast this

/-- **The sign of a crossing** of the picture of a closed braid: it is positive when the letter is
a generator, and negative when the letter is the inverse of a generator. -/
theorem localWrithe_crossing (h : IsClosedBraidFrom w f L) {D : PlaneDiagram m}
    (hD : D.IsProjectionOf L) (j : Fin w.length) :
    D.localWrithe (polarPoint 0 (crossingRadius w j) (letterAngle w j)) =
      if (w.get j).2 then 1 else -1 := by
  have h1 := (congrArg D.localWrithe (h.apply_dart hD j)).symm.trans
    ((h.isMarking hD).localWrithe_eq j)
  have h2 := sign_closureOrientation_eq_one_iff w j
  have h3 : (closureDiagram w).sign (closureOrientation w) j = 1 ∨
      (closureDiagram w).sign (closureOrientation w) j = -1 := ite_eq_or_eq _ _ _
  rw [h1]
  split_ifs with hb
  · exact h2.2 hb
  · exact h3.resolve_left fun he => hb (h2.1 he)

end IsClosedBraidFrom

end Braid

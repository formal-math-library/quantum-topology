/-
Births and deaths of a diamond in any diagram.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Enlarge
import Canon.Lemmas.FloerLinks.FlatMap.Transfer
import Canon.Lemmas.FloerLinks.MorseFlat.AddDiamond
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSides

/-!
# Births and deaths with diamonds as levels

A diamond added in a disc that a diagram misses, and one taken away there, are flat steps round
the diamond.  So they have flat maps, whose levels are scaled diamonds: a cone over the apex at
height `5 / 8` and a cylinder.

* `FloerLinks.MorseFlat.exists_isFlatMap_birth`: the birth.
* `FloerLinks.MorseFlat.exists_isFlatMap_death`: the death.
-/

open GlFoam FoamCat FoamCat.DrawnCurves FoamCat.RoundCircle
open Set

noncomputable section

namespace FloerLinks.MorseFlat

variable {c : ℝ × ℝ} {l R : ℝ} {D : DrawnDiagram} {ccw : Bool} {N : ℕ}

/-- The corners of a placed diamond in either cyclic order. -/
def diamondPolygon (c : ℝ × ℝ) (l : ℝ) (b : Bool) (j : Fin 4) : ℝ × ℝ :=
  place c l (corner (if b then j else -j))

theorem polygonTurns_diamondPolygon_not (b : Bool) (p q : ℝ × ℝ) :
    polygonTurns (diamondPolygon c l (!b)) p q = -polygonTurns (diamondPolygon c l b) p q := by
  cases b <;>
    simp only [polygonTurns, diamondPolygon, Fin.sum_univ_four, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false] <;>
    simp [show (-1 : Fin 4) = 3 from rfl, show (-2 : Fin 4) = 2 from rfl,
      show (-3 : Fin 4) = 1 from rfl, and_comm] <;> ring

/-- The start of a side of the placed diamond. -/
def newTailPoint (c : ℝ × ℝ) (l : ℝ) (ccw : Bool) (j : Fin 4) : ℝ × ℝ :=
  place c l ((diamond ccw 1 one_pos).tail j)

/-- The end of a side of the placed diamond. -/
def newHeadPoint (c : ℝ × ℝ) (l : ℝ) (ccw : Bool) (j : Fin 4) : ℝ × ℝ :=
  place c l ((diamond ccw 1 one_pos).head j)

/-- The sides of the placed diamond. -/
theorem side_cases (b : Bool) (j : Fin 4) :
    ∃ i, ({newTailPoint c l ccw j, newHeadPoint c l ccw j} : Set (ℝ × ℝ)) =
      {diamondPolygon c l b i, diamondPolygon c l b (i + 1)} := by
  cases ccw <;> cases b <;> fin_cases j <;>
    simp [newTailPoint, newHeadPoint, diamondPolygon, Fin.exists_fin_succ, pair_comm,
      show (-1 : Fin 4) = 3 from rfl, show (-2 : Fin 4) = 2 from rfl,
      show (-3 : Fin 4) = 1 from rfl]

variable (hl : 0 < l) (hlR : l < R) (hD : MissesDisc D (roundDisc c l))
  (hDR : MissesDisc D (roundDisc c R))

include hl hlR in
theorem diamondPolygon_mem_interior (b : Bool) (j : Fin 4) :
    diamondPolygon c l b j ∈ interior (roundDisc c R) := by
  refine lt_mem_interior ?_
  have hlt : l ^ 2 < R ^ 2 := pow_lt_pow_left₀ hlR hl.le two_ne_zero
  cases b <;> fin_cases j <;> simp [diamondPolygon, place, corner] <;> nlinarith

include hl in
theorem diamondPolygon_injective (b : Bool) : Function.Injective (diamondPolygon c l b) := by
  intro i j h
  have h' := place_injective hl.ne' h
  cases b <;> fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | simp [corner, show (-1 : Fin 4) = 3 from rfl, show (-2 : Fin 4) = 2 from rfl,
        show (-3 : Fin 4) = 1 from rfl] at h' <;> norm_num at h'

include hl in
theorem isConvexFan_diamondPolygon (b : Bool) :
    ∃ σ, IsConvexFan (diamondPolygon c l b) c σ ∧
      ∀ j, 0 < σ * det2 (diamondPolygon c l b (j + 1) - diamondPolygon c l b j)
        (diamondPolygon c l b (j - 1) - diamondPolygon c l b j) := by
  have hl2 : 0 < l * l := mul_pos hl hl
  refine ⟨if b then 1 else -1, ⟨fun j => ?_, fun j k => ?_, diamondPolygon_injective hl b⟩,
    fun j => ?_⟩
  · cases b <;> fin_cases j <;>
      simp [diamondPolygon, place, corner, det2, show (-1 : Fin 4) = 3 from rfl,
        show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl] <;> nlinarith
  · cases b <;> fin_cases j <;> fin_cases k <;>
      simp [diamondPolygon, place, corner, det2, show (-1 : Fin 4) = 3 from rfl,
        show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl] <;> nlinarith
  · cases b <;> fin_cases j <;>
      simp [diamondPolygon, place, corner, det2, show (-1 : Fin 4) = 3 from rfl,
        show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl] <;> nlinarith

include hDR in
theorem discSegments_eq_empty : discSegments D (roundDisc c R) = ∅ :=
  eq_empty_iff_forall_notMem.2 fun _ ⟨e, he, _⟩ =>
    disjoint_left.1 (hDR.1 e) (left_mem_segment ℝ _ _) he.1

include hlR hDR in
theorem discSegments_addDiamond :
    discSegments (addDiamond c l D ccw hl hD) (roundDisc c R) =
      range fun j => (newTailPoint c l ccw j, newHeadPoint c l ccw j) := by
  have key : ∀ j, newTail c l D ccw (Fin.natAdd D.numEdges j) = newTailPoint c l ccw j ∧
      newHead c l D ccw (Fin.natAdd D.numEdges j) = newHeadPoint c l ccw j := fun j =>
    ⟨newTail_right j, newHead_right j⟩
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    change Fin (D.numEdges + 4) at e
    induction e using Fin.addCases with
    | left e =>
      refine absurd ?_ (disjoint_left.1 (hDR.1 e) (left_mem_segment ℝ _ _))
      simpa [InDisc, addDiamond, newTail, newHead] using he.1
    | right j => exact ⟨j, Prod.ext (key j).1.symm (key j).2.symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.natAdd _ j, ⟨segment_new_subset hl hlR.le j (left_mem_segment ℝ _ _),
      segment_new_subset hl hlR.le j (right_mem_segment ℝ _ _)⟩,
      Prod.ext (key j).1.symm (key j).2.symm⟩

theorem edgeFlow_addDiamond (p q : ℝ × ℝ) :
    edgeFlow (addDiamond c l D ccw hl hD) p q =
      edgeFlow D p q + polygonTurns (diamondPolygon c l ccw) p q := by
  show ∑ e : Fin (D.numEdges + 4), _ = _
  rw [Fin.sum_univ_add, edgeFlow]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun e _ => ?_) ?_
  · simp [addDiamond, newTail, newHead]
  · simp only [polygonTurns, Fin.sum_univ_four]
    cases ccw <;>
      simp [addDiamond, newTail, newHead, diamondPolygon, and_comm,
        show (-1 : Fin 4) = 3 from rfl, show (-2 : Fin 4) = 2 from rfl,
        show (-3 : Fin 4) = 1 from rfl] <;> ring

include hl hlR hDR in
theorem edgeFlow_diamond_eq_zero (b : Bool) (j : Fin 4) :
    edgeFlow D (diamondPolygon c l b j) (diamondPolygon c l b (j + 1)) = 0 := by
  refine Finset.sum_eq_zero fun e _ => ?_
  have hno : ∀ i, D.tail e ≠ diamondPolygon c l b i := fun i h =>
    disjoint_left.1 (hDR.1 e) (left_mem_segment ℝ _ _)
      (h ▸ interior_subset (diamondPolygon_mem_interior hl hlR b i))
  simp [hno]

include hl in
theorem polygonTurns_side (b : Bool) (j : Fin 4) :
    polygonTurns (diamondPolygon c l b) (diamondPolygon c l b j) (diamondPolygon c l b (j + 1)) =
      1 := by
  simp only [polygonTurns, (diamondPolygon_injective (c := c) hl b).eq_iff]
  simp only [Fin.sum_univ_four]
  fin_cases j <;> simp

include hlR hDR in
/-- The diamond's neighbours of a point are at most three. -/
theorem ncard_neighbours_le (p : ℝ × ℝ) :
    Set.ncard {q | (p, q) ∈ discSegments (addDiamond c l D ccw hl hD) (roundDisc c R) ∨
      (q, p) ∈ discSegments (addDiamond c l D ccw hl hD) (roundDisc c R)} ≤ 3 := by
  classical
  rw [discSegments_addDiamond hl hlR hD hDR]
  by_cases hp : ∃ i, diamondPolygon c l true i = p
  · obtain ⟨i, rfl⟩ := hp
    refine le_trans (ncard_le_ncard (t := ↑((Finset.univ.erase i).image (diamondPolygon c l true)))
      ?_ (Finset.finite_toSet _)) ?_
    · intro q hq
      have hne : ∀ j, newTailPoint c l ccw j ≠ newHeadPoint c l ccw j := fun j =>
        (place_injective hl.ne').ne ((diamond ccw 1 one_pos).tail_ne_head j)
      obtain ⟨⟨j, hj⟩⟩ | ⟨⟨j, hj⟩⟩ := hq.imp Nonempty.intro Nonempty.intro <;>
        simp only [Prod.mk.injEq] at hj <;>
        obtain ⟨m, hm⟩ := side_cases (c := c) (l := l) (ccw := ccw) true j <;>
        rw [hj.1, hj.2] at hm <;>
        have hq' : q ∈ ({diamondPolygon c l true m, diamondPolygon c l true (m + 1)} :
          Set (ℝ × ℝ)) := hm ▸ by simp
      all_goals
        have hqi : q ≠ diamondPolygon c l true i := fun e => hne j (by rw [hj.1, hj.2, e])
        simp only [Finset.coe_image, mem_image, Finset.coe_erase, mem_sdiff, Finset.coe_univ,
          mem_univ, true_and, mem_singleton_iff]
        rcases hq' with rfl | rfl
        exacts [⟨m, fun e => hqi (e ▸ rfl), rfl⟩, ⟨m + 1, fun e => hqi (e ▸ rfl), rfl⟩]
    · rw [ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
  · refine le_of_eq_of_le (b := 0) ?_ (by norm_num)
    rw [ncard_eq_zero ((finite_range fun j => newTailPoint c l ccw j).union
      (finite_range fun j => newHeadPoint c l ccw j) |>.subset ?_)]
    · refine eq_empty_iff_forall_notMem.2 fun q hq => hp ?_
      rcases hq with ⟨j, hj⟩ | ⟨j, hj⟩ <;> simp only [Prod.mk.injEq] at hj <;>
        obtain ⟨m, hm⟩ := side_cases (c := c) (l := l) (ccw := ccw) true j <;>
        rw [hj.1, hj.2] at hm <;>
        have hp' : p ∈ ({diamondPolygon c l true m, diamondPolygon c l true (m + 1)} :
          Set (ℝ × ℝ)) := hm ▸ by simp
      all_goals exact hp'.elim (fun e => ⟨m, e.symm⟩) fun e => ⟨m + 1, e.symm⟩
    · rintro q (⟨j, hj⟩ | ⟨j, hj⟩)
      exacts [Or.inr ⟨j, congrArg Prod.snd hj⟩, Or.inl ⟨j, congrArg Prod.fst hj⟩]

include hlR hDR in
theorem ends_mem_interior {s : (ℝ × ℝ) × (ℝ × ℝ)}
    (hs : s ∈ discSegments (addDiamond c l D ccw hl hD) (roundDisc c R)) :
    s.1 ∈ interior (roundDisc c R) ∧ s.2 ∈ interior (roundDisc c R) := by
  rw [discSegments_addDiamond hl hlR hD hDR] at hs
  obtain ⟨j, rfl⟩ := hs
  cases ccw
  · exact ⟨diamondPolygon_mem_interior hl hlR true (j + 1),
      diamondPolygon_mem_interior hl hlR true j⟩
  · exact ⟨diamondPolygon_mem_interior hl hlR true j,
      diamondPolygon_mem_interior hl hlR true (j + 1)⟩

include hlR hDR in
/-- **A birth is a flat step round the diamond.** -/
theorem isFlatStep_addDiamond (hu : D.IsUncoloured) :
    IsFlatStep D (addDiamond c l D ccw hl hD) (roundDisc c R) (diamondPolygon c l ccw) c := by
  have h0 := discSegments_eq_empty hDR
  refine ⟨agreeOutside_addDiamond hl hlR.le hD hDR hu, rfl,
    diamondPolygon_mem_interior hl hlR ccw, by simp [roundDisc, sq_nonneg],
    isConvexFan_diamondPolygon hl ccw, edgeFlow_addDiamond hl hD, by simp [h0], fun s hs => ?_,
    fun p _ => ?_, fun s hs hout => ?_,
    ⟨0, (edgeFlow_diamond_eq_zero hl hlR hDR ccw 0).le⟩, ⟨0, ?_⟩,
    ⟨0, Or.inl (edgeFlow_diamond_eq_zero hl hlR hDR ccw 0).ge⟩⟩
  · rw [h0, empty_union, discSegments_addDiamond hl hlR hD hDR] at hs
    obtain ⟨j, rfl⟩ := hs
    exact Or.inl (side_cases ccw j)
  · simpa [h0] using ncard_neighbours_le hl hlR hD hDR p
  · rw [h0, empty_union] at hs
    obtain ⟨h₁, h₂⟩ := ends_mem_interior hl hlR hD hDR hs
    exact absurd hout (by simp [h₁, h₂])
  · rw [edgeFlow_addDiamond, edgeFlow_diamond_eq_zero hl hlR hDR ccw 0,
      polygonTurns_side hl ccw 0]
    norm_num

include hlR hDR in
/-- **A death is a flat step round the diamond.** -/
theorem isFlatStep_removeDiamond (hu : D.IsUncoloured) :
    IsFlatStep (addDiamond c l D ccw hl hD) D (roundDisc c R) (diamondPolygon c l (!ccw)) c := by
  have h0 := discSegments_eq_empty hDR
  have hflow : ∀ j, edgeFlow (addDiamond c l D ccw hl hD) (diamondPolygon c l (!ccw) j)
      (diamondPolygon c l (!ccw) (j + 1)) = -1 := fun j => by
    have h := polygonTurns_diamondPolygon_not (c := c) (l := l) ccw (diamondPolygon c l (!ccw) j)
      (diamondPolygon c l (!ccw) (j + 1))
    rw [polygonTurns_side hl] at h
    rw [edgeFlow_addDiamond, edgeFlow_diamond_eq_zero hl hlR hDR]
    linarith
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := agreeOutside_addDiamond (ccw := ccw) hl hlR.le hD hDR hu
  refine ⟨⟨h₁, h₂, h₃, h₅, h₄, h₇, h₆, h₈.symm, fun x x' e hx => ?_⟩, rfl,
    diamondPolygon_mem_interior hl hlR _, by simp [roundDisc, sq_nonneg],
    isConvexFan_diamondPolygon hl _, fun p q => ?_, by simp [h0], fun s hs => ?_,
    fun p _ => ?_, fun s hs hout => ?_,
    ⟨0, by rw [hflow]; norm_num⟩, ⟨0, (edgeFlow_diamond_eq_zero hl hlR hDR _ 0).ge⟩,
    ⟨0, Or.inr (edgeFlow_diamond_eq_zero hl hlR hDR _ 0).le⟩⟩
  · obtain rfl : x = x' := Fin.ext e
    exact ⟨(h₉ x x rfl hx).1.symm, (h₉ x x rfl hx).2.1.symm, (h₉ x x rfl hx).2.2.1.symm,
      (h₉ x x rfl hx).2.2.2.symm⟩
  · rw [edgeFlow_addDiamond, polygonTurns_diamondPolygon_not]
    ring
  · rw [h0, union_empty, discSegments_addDiamond hl hlR hD hDR] at hs
    obtain ⟨j, rfl⟩ := hs
    exact Or.inl (side_cases _ j)
  · simpa [h0] using ncard_neighbours_le hl hlR hD hDR p
  · rw [h0, union_empty] at hs
    obtain ⟨h₁, h₂⟩ := ends_mem_interior hl hlR hD hDR hs
    exact absurd hout (by simp [h₁, h₂])

/-- The cone over the apex at height `5 / 8` and the cylinder above it. -/
def birthPiece (c : ℝ × ℝ) (l s : ℝ) : Set Space :=
  {x | 5 / 8 ≤ x.2 ∧ x.2 ≤ 1 ∧ taxi (x.1 - c) = l * min 1 ((x.2 - 5 / 8) / s)}

/-- The cylinder and the cone under the apex at height `5 / 8`. -/
def deathPiece (c : ℝ × ℝ) (l s : ℝ) : Set Space :=
  {x | 0 ≤ x.2 ∧ x.2 ≤ 5 / 8 ∧ taxi (x.1 - c) = l * min 1 ((5 / 8 - x.2) / s)}

include hl in
/-- The distance of a point of the fan from the centre. -/
theorem taxi_fan (b : Bool) (i : Fin 4) {w : Fin 3 → ℝ} (h₀ : ∀ k, 0 ≤ w k)
    (h₁ : ∑ k, w k = 1) :
    taxi (w 0 • diamondPolygon c l b i + w 1 • diamondPolygon c l b (i + 1) + w 2 • c - c) =
      l * (w 0 + w 1) := by
  have e : w 0 • diamondPolygon c l b i + w 1 • diamondPolygon c l b (i + 1) + w 2 • c - c =
      l • (w 0 • corner (if b then i else -i) + w 1 • corner (if b then i + 1 else -(i + 1))) := by
    rw [Fin.sum_univ_three] at h₁
    simp only [diamondPolygon, place, smul_add, smul_comm l]
    linear_combination (norm := module) h₁ • c
  rw [e, taxi_smul hl.le]
  congr 1
  cases b <;> fin_cases i <;>
    simp [taxi, corner, abs_of_nonneg, h₀ 0, h₀ 1, show (-1 : Fin 4) = 3 from rfl,
      show (-2 : Fin 4) = 2 from rfl, show (-3 : Fin 4) = 1 from rfl, add_comm]

include hl in
/-- The points within the diamond are those of the fan. -/
theorem exists_fan_of_taxi_le (b : Bool) {q : ℝ × ℝ} (hq : taxi (q - c) ≤ l) :
    ∃ (i : Fin 4) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) ∧ ∑ k, w k = 1 ∧
      q = w 0 • diamondPolygon c l b i + w 1 • diamondPolygon c l b (i + 1) + w 2 • c := by
  obtain ⟨j, a, a', ha, ha', hsum, he⟩ := exists_side ((1 / l) • (q - c))
  rw [taxi_smul (by positivity)] at hsum
  have hle : a + a' ≤ 1 := by
    rw [hsum, one_div_mul_eq_div]
    exact (div_le_one hl).2 hq
  have hq' : q = c + l • (a • diamondCorner j + a' • diamondCorner (j + 1)) := by
    rw [← he, smul_smul, mul_one_div_cancel hl.ne', one_smul, add_sub_cancel]
  have hc : ∀ j, diamondCorner j = corner j := fun j => by
    fin_cases j <;> simp [diamondCorner, corner]
  cases b
  · refine ⟨-j - 1, ![a', a, 1 - a - a'], fun k => by fin_cases k <;> simp [*] <;> linarith,
      by simp [Fin.sum_univ_three]; ring, ?_⟩
    rw [hq']
    simp only [diamondPolygon, place, hc, Bool.false_eq_true, if_false, sub_add_cancel, neg_neg,
      show -(-j - 1) = j + 1 by abel, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    module
  · refine ⟨j, ![a, a', 1 - a - a'], fun k => by fin_cases k <;> simp [*] <;> linarith,
      by simp [Fin.sum_univ_three], ?_⟩
    rw [hq']
    simp only [diamondPolygon, place, hc, if_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module

include hlR hDR in
theorem mem_discSupport_addDiamond (q : ℝ × ℝ) :
    q ∈ discSupport (addDiamond c l D ccw hl hD) (roundDisc c R) ↔ taxi (q - c) = l := by
  simp only [discSupport, discSegments_addDiamond hl hlR hD hDR, mem_iUnion, exists_range_iff,
    exists_prop]
  constructor
  · rintro ⟨j, hq⟩
    obtain ⟨i, hi⟩ := side_cases (c := c) (l := l) (ccw := ccw) true j
    rw [← convexHull_pair, hi, convexHull_pair, segment_eq_image] at hq
    obtain ⟨u, hu, rfl⟩ := hq
    have h := taxi_fan (c := c) hl true i (w := ![1 - u, u, 0])
      (fun k => by fin_cases k <;> simp [hu.1, hu.2]) (by simp [Fin.sum_univ_three])
    simpa using h
  · intro hq
    obtain ⟨i, w, h₀, h₁, rfl⟩ := exists_fan_of_taxi_le (c := c) hl true hq.le
    rw [taxi_fan hl true i h₀ h₁, mul_eq_left₀ hl.ne'] at hq
    rw [Fin.sum_univ_three] at h₁
    have h2 : w 2 = 0 := by linarith
    obtain ⟨j, hj⟩ : ∃ j, ({newTailPoint c l ccw j, newHeadPoint c l ccw j} : Set (ℝ × ℝ)) =
        {diamondPolygon c l true i, diamondPolygon c l true (i + 1)} := by
      refine ⟨i, ?_⟩
      cases ccw <;> simp [newTailPoint, newHeadPoint, diamondPolygon, pair_comm]
    refine ⟨j, ?_⟩
    rw [← convexHull_pair, hj, convexHull_pair, segment_eq_image]
    refine ⟨w 1, ⟨h₀ 1, by linarith [h₀ 0]⟩, ?_⟩
    simp [h2, show w 0 = 1 - w 1 by linarith]

include hlR hDR in
/-- **The flat map of a birth.**  Its levels are scaled diamonds. -/
theorem exists_isFlatMap_birth (hu : D.IsUncoloured) :
    ∃ (s : ℝ) (T : LocalTerm N)
      (F : GradedChainMap N D (addDiamond c l D ccw hl hD) (1 - (N : ℤ))), 0 < s ∧ s < 1 / 8 ∧
      IsFlatMap (roundDisc c R) T F ∧
      (∀ r, F.component r ((isFlatStep_addDiamond hl hlR hD hDR hu).state r) =
        StateSpace.foamMap N ℤ ((isFlatStep_addDiamond hl hlR hD hDR hu).stepBetween r)) ∧
      T.support = birthPiece c l s ∧
      (isFlatStep_addDiamond hl hlR hD hDR hu).IsLevelMap T F := by
  set h := isFlatStep_addDiamond (ccw := ccw) hl hlR hD hDR hu
  obtain ⟨s, T, F, f, hs, hF, hcomp, hrange, hfseg, hffan, hsupp⟩ := h.exists_isFlatMap_levels
    (N := N) (degree_birth fun j => edgeFlow_diamond_eq_zero hl hlR hDR ccw j) fun _ => (1 : ℝ)
  have hval : ∀ (i : Fin 4) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      f (w 0 • diamondPolygon c l ccw i + w 1 • diamondPolygon c l ccw (i + 1) + w 2 • c) =
        5 / 8 + s * (w 0 + w 1) := fun i w h₀ h₁ => by simpa using hffan i w h₀ h₁
  have hf : ∀ q, taxi (q - c) ≤ l → f q = 5 / 8 + s * (taxi (q - c) / l) := fun q hq => by
    obtain ⟨i, w, h₀, h₁, rfl⟩ := exists_fan_of_taxi_le (c := c) hl ccw hq
    rw [hval i w h₀ h₁, taxi_fan hl ccw i h₀ h₁, mul_div_cancel_left₀ _ hl.ne']
  have hs8 : s < 1 / 8 := by
    have := (hrange (diamondPolygon c l ccw 0)).2
    rw [show diamondPolygon c l ccw 0 = (1 : ℝ) • diamondPolygon c l ccw 0 +
      (0 : ℝ) • diamondPolygon c l ccw (0 + 1) + (0 : ℝ) • c by simp] at this
    have h := hval 0 ![1, 0, 0] (fun k => by fin_cases k <;> simp) (by simp [Fin.sum_univ_three])
    simp at h this
    linarith
  refine ⟨s, T, F, hs, hs8, hF, hcomp, hsupp.trans (Set.ext fun ⟨q, t⟩ => ?_),
    h.isLevelMap_of_levels hF hcomp hrange hfseg hffan hsupp⟩
  have hfan : q ∈ fanRegion (diamondPolygon c l ccw) c ↔ taxi (q - c) ≤ l := by
    constructor
    · intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hi
      have h₂ := taxi_fan (c := c) hl ccw i h₀ h₁
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h₁ ⊢
      rw [h₂]
      nlinarith [h₀ 2]
    · intro hq
      obtain ⟨i, w, h₀, h₁, rfl⟩ := exists_fan_of_taxi_le (c := c) hl ccw hq
      exact mem_iUnion.2 ⟨i, mem_convexHull_range_iff.2
        ⟨w, h₀, h₁, by simp [Fin.sum_univ_three]⟩⟩
  simp only [levelSupport, birthPiece, discSupport, discSegments_eq_empty hDR, mem_union,
    mem_ofPred_eq, mem_empty_iff_false, iUnion_false, iUnion_empty, false_and, false_or]
  rw [show q ∈ ⋃ x ∈ discSegments (addDiamond c l D ccw hl hD) (roundDisc c R),
    segment ℝ x.1 x.2 ↔ taxi (q - c) = l from mem_discSupport_addDiamond hl hlR hD hDR q, hfan]
  constructor
  · rintro (⟨hq, h₀, h₁⟩ | ⟨hq, rfl⟩)
    · rw [hf q hq.le, hq, div_self hl.ne', mul_one] at h₀
      rw [hq, min_eq_left ((one_le_div hs).2 (by linarith)), mul_one]
      exact ⟨by linarith, h₁, rfl⟩
    · rw [hf q hq]
      have hn : 0 ≤ taxi (q - c) / l := div_nonneg (taxi_nonneg _) hl.le
      have hle : taxi (q - c) / l ≤ 1 := (div_le_one hl).2 hq
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne', min_eq_right hle,
        mul_div_cancel₀ _ hl.ne']
  · rintro ⟨h₀, h₁, hq⟩
    rcases le_total 1 ((t - 5 / 8) / s) with ht | ht
    · rw [min_eq_left ht, mul_one] at hq
      rw [one_le_div hs] at ht
      exact Or.inl ⟨hq, by rw [hf q hq.le, hq, div_self hl.ne']; linarith, h₁⟩
    · rw [min_eq_right ht] at hq
      have hle : taxi (q - c) ≤ l := by rw [hq]; exact mul_le_of_le_one_right hl.le ht
      refine Or.inr ⟨hle, ?_⟩
      rw [hf q hle, hq, mul_div_cancel_left₀ _ hl.ne', mul_div_cancel₀ _ hs.ne']
      ring

include hlR hDR in
/-- **The flat map of a death.**  Its levels are scaled diamonds. -/
theorem exists_isFlatMap_death (hu : D.IsUncoloured) :
    ∃ (s : ℝ) (T : LocalTerm N)
      (F : GradedChainMap N (addDiamond c l D ccw hl hD) D (1 - (N : ℤ))), 0 < s ∧ s < 1 / 8 ∧
      IsFlatMap (roundDisc c R) T F ∧
      (∀ r, F.component r ((isFlatStep_removeDiamond hl hlR hD hDR hu).state r) =
        StateSpace.foamMap N ℤ ((isFlatStep_removeDiamond hl hlR hD hDR hu).stepBetween r)) ∧
      T.support = deathPiece c l s ∧
      (isFlatStep_removeDiamond hl hlR hD hDR hu).IsLevelMap T F := by
  set h := isFlatStep_removeDiamond (ccw := ccw) hl hlR hD hDR hu
  have hflow : ∀ j, edgeFlow (addDiamond c l D ccw hl hD) (diamondPolygon c l (!ccw) j)
      (diamondPolygon c l (!ccw) (j + 1)) = -1 := fun j => by
    have e := h.step (diamondPolygon c l (!ccw) j) (diamondPolygon c l (!ccw) (j + 1))
    rw [polygonTurns_side hl, edgeFlow_diamond_eq_zero hl hlR hDR] at e
    linarith
  obtain ⟨s, T, F, f, hs, hF, hcomp, hrange, hfseg, hffan, hsupp⟩ := h.exists_isFlatMap_levels
    (N := N) (degree_death hflow) fun _ => (-1 : ℝ)
  have hval : ∀ (i : Fin 4) (w : Fin 3 → ℝ), (∀ k, 0 ≤ w k) → ∑ k, w k = 1 →
      f (w 0 • diamondPolygon c l (!ccw) i + w 1 • diamondPolygon c l (!ccw) (i + 1) + w 2 • c) =
        5 / 8 - s * (w 0 + w 1) := fun i w h₀ h₁ => by
    rw [hffan i w h₀ h₁]
    ring
  have hf : ∀ q, taxi (q - c) ≤ l → f q = 5 / 8 - s * (taxi (q - c) / l) := fun q hq => by
    obtain ⟨i, w, h₀, h₁, rfl⟩ := exists_fan_of_taxi_le (c := c) hl (!ccw) hq
    rw [hval i w h₀ h₁, taxi_fan hl (!ccw) i h₀ h₁, mul_div_cancel_left₀ _ hl.ne']
  have hs8 : s < 1 / 8 := by
    have := (hrange (diamondPolygon c l (!ccw) 0)).1
    rw [show diamondPolygon c l (!ccw) 0 = (1 : ℝ) • diamondPolygon c l (!ccw) 0 +
      (0 : ℝ) • diamondPolygon c l (!ccw) (0 + 1) + (0 : ℝ) • c by simp] at this
    have h := hval 0 ![1, 0, 0] (fun k => by fin_cases k <;> simp) (by simp [Fin.sum_univ_three])
    simp at h this
    linarith
  refine ⟨s, T, F, hs, hs8, hF, hcomp, hsupp.trans (Set.ext fun ⟨q, t⟩ => ?_),
    h.isLevelMap_of_levels hF hcomp hrange hfseg hffan hsupp⟩
  have hfan : q ∈ fanRegion (diamondPolygon c l (!ccw)) c ↔ taxi (q - c) ≤ l := by
    constructor
    · intro hq
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      obtain ⟨w, h₀, h₁, rfl⟩ := mem_convexHull_range_iff.1 hi
      have h₂ := taxi_fan (c := c) hl (!ccw) i h₀ h₁
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h₁ ⊢
      rw [h₂]
      nlinarith [h₀ 2]
    · intro hq
      obtain ⟨i, w, h₀, h₁, rfl⟩ := exists_fan_of_taxi_le (c := c) hl (!ccw) hq
      exact mem_iUnion.2 ⟨i, mem_convexHull_range_iff.2
        ⟨w, h₀, h₁, by simp [Fin.sum_univ_three]⟩⟩
  simp only [levelSupport, deathPiece, discSupport, discSegments_eq_empty hDR, mem_union,
    mem_ofPred_eq, mem_empty_iff_false, iUnion_false, iUnion_empty, false_and, or_false]
  rw [show q ∈ ⋃ x ∈ discSegments (addDiamond c l D ccw hl hD) (roundDisc c R),
    segment ℝ x.1 x.2 ↔ taxi (q - c) = l from mem_discSupport_addDiamond hl hlR hD hDR q, hfan]
  constructor
  · rintro (⟨hq, h₀, h₁⟩ | ⟨hq, rfl⟩)
    · rw [hf q hq.le, hq, div_self hl.ne', mul_one] at h₁
      rw [hq, min_eq_left ((one_le_div hs).2 (by linarith)), mul_one]
      exact ⟨h₀, by linarith, rfl⟩
    · rw [hf q hq]
      have hn : 0 ≤ taxi (q - c) / l := div_nonneg (taxi_nonneg _) hl.le
      have hle : taxi (q - c) / l ≤ 1 := (div_le_one hl).2 hq
      refine ⟨by nlinarith, by nlinarith, ?_⟩
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hs.ne', min_eq_right hle,
        mul_div_cancel₀ _ hl.ne']
  · rintro ⟨h₀, h₁, hq⟩
    rcases le_total 1 ((5 / 8 - t) / s) with ht | ht
    · rw [min_eq_left ht, mul_one] at hq
      rw [one_le_div hs] at ht
      exact Or.inl ⟨hq, h₀, by rw [hf q hq.le, hq, div_self hl.ne']; linarith⟩
    · rw [min_eq_right ht] at hq
      have hle : taxi (q - c) ≤ l := by rw [hq]; exact mul_le_of_le_one_right hl.le ht
      refine Or.inr ⟨hle, ?_⟩
      rw [hf q hle, hq, mul_div_cancel_left₀ _ hl.ne', mul_div_cancel₀ _ hs.ne']
      ring

end FloerLinks.MorseFlat

end

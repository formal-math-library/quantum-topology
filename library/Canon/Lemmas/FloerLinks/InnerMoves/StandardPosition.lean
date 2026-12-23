/-
Positions in which a tangle is shrunk.
-/
import Canon.Lemmas.FloerLinks.InnerMoves.StubCuts
import Canon.Lemmas.FloerLinks.SameLink.Reposition

/-!
# Positions of shrunk tangles

The cuts next to the rim move along their segments towards the rim while everything in the
interior is shrunk towards a point.  The stubs next to the rim keep the diagram in position as long
as they miss the shrunk tangle and each other.

## Main definitions

* `FloerLinks.InnerMoves.standardPosition`: the moved corners.
* `FloerLinks.InnerMoves.IsClear`: the stubs miss the shrunk tangle and each other.

## Main results

* `FloerLinks.InnerMoves.IsInner.moved_cases`: the moved segments.
* `FloerLinks.InnerMoves.IsInner.isPosition_standard`: the position.
-/

open Set AffineMap GlFoam FoamCat

noncomputable section

namespace FloerLinks.InnerMoves

open SameLink

/-- Where the cut at `x` is after the cuts have moved by the factor `w` towards the ends. -/
def shift (τ w x : ℝ) : ℝ :=
  if x = τ then w * τ else if x = 1 - τ then 1 - w * τ else x

/-- Where the stub at the end `z` of a segment stops on it. -/
def stubParam (τ w z : ℝ) : ℝ :=
  z + w * τ * (1 - 2 * z)

/-- The place of the point at `x` of the segment `e`: fixed on the rim and outside, moved and
shrunk by `ν` about `o` in the interior. -/
def standardPoint (U : Set (ℝ × ℝ)) (o : ℝ × ℝ) (τ ν w : ℝ) (D : DrawnDiagram)
    (e : Fin D.numEdges) (x : ℝ) : ℝ × ℝ :=
  open Classical in
  if point D e x ∈ interior U then homothety o ν (point D e (shift τ w x)) else point D e x

/-- The corners of the cut diagram moved to their places. -/
def standardPosition (U : Set (ℝ × ℝ)) (o : ℝ × ℝ) (τ ν w : ℝ) (D : DrawnDiagram)
    (q : Fin (cutPieces D (stubCuts D U τ)).card) : ℝ × ℝ :=
  standardPoint U o τ ν w D (parent q) (start q)

/-- The segment `e` reaches the rim at its end `z`. -/
def IsStubEnd (D : DrawnDiagram) (U : Set (ℝ × ℝ)) (e : Fin D.numEdges) (z : ℝ) : Prop :=
  InDisc D U e ∧ (z = 0 ∨ z = 1) ∧ point D e z ∉ interior U

/-- The stub at the end `z` of the segment `e`. -/
def stub (o : ℝ × ℝ) (τ ν w : ℝ) (D : DrawnDiagram) (e : Fin D.numEdges) (z : ℝ) : Set (ℝ × ℝ) :=
  segment ℝ (point D e z) (homothety o ν (point D e (stubParam τ w z)))

/-- The stubs miss the shrunk copies of the other segments in the disc and of the quadrilaterals
of the crossings there, and each other. -/
structure IsClear (U : Set (ℝ × ℝ)) (m : ℕ) (o : ℝ × ℝ) (τ ν w : ℝ) (D : DrawnDiagram) :
    Prop where
  /-- No stub meets the copy of another segment. -/
  segment_notMem : ∀ e z, IsStubEnd D U e z → ∀ f, InDisc D U f → f ≠ e →
    ∀ x ∈ segment ℝ (D.tail f) (D.head f), homothety o ν x ∉ stub o τ ν w D e z
  /-- No stub meets the copy of a quadrilateral. -/
  hull_notMem : ∀ e z, IsStubEnd D U e z → ∀ c : Fin D.numCrossings, m ≤ (c : ℕ) →
    ∀ x ∈ convexHull ℝ (corners D c), homothety o ν x ∉ stub o τ ν w D e z
  /-- No two stubs meet. -/
  eq_of_mem : ∀ e z f z', IsStubEnd D U e z → IsStubEnd D U f z' →
    ∀ y ∈ stub o τ ν w D e z, y ∈ stub o τ ν w D f z' → e = f ∧ z = z'

variable {U : Set (ℝ × ℝ)} {m : ℕ} {o : ℝ × ℝ} {D : DrawnDiagram} {τ ν w : ℝ}

/-- The ends stay. -/
theorem shift_zero (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) : shift τ w 0 = 0 := by
  rw [shift, if_neg hτ.1.ne, if_neg (by linarith [hτ.2])]

/-- The ends stay. -/
theorem shift_one (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) : shift τ w 1 = 1 := by
  rw [shift, if_neg (by linarith [hτ.2]), if_neg (by linarith [hτ.1])]

/-- The cut near the start. -/
theorem shift_left : shift τ w τ = w * τ := by
  rw [shift, if_pos rfl]

/-- The cut near the end. -/
theorem shift_right (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) : shift τ w (1 - τ) = 1 - w * τ := by
  rw [shift, if_neg (by linarith [hτ.2]), if_pos rfl]

namespace IsInner

variable (h : IsInner D U m)
include h

/-- The copy of the disc lies in its interior. -/
theorem homothety_mem_interior (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) {x : ℝ × ℝ} (hx : x ∈ U) :
    homothety o ν x ∈ interior U := by
  rw [homothety_eq_lineMap]
  exact h.strictConvex.convex.openSegment_interior_self_subset_interior ho hx
    (lineMap_mem_openSegment ℝ _ _ hν)

/-- A stub meets the copy of its own segment only where it stops. -/
theorem eq_stubParam (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : 0 ≤ w * τ) {e : Fin D.numEdges} {z b : ℝ}
    (he : IsStubEnd D U e z) (hb : 0 ≤ (b - stubParam τ w z) * (1 - 2 * z))
    (hmem : homothety o ν (point D e b) ∈ stub o τ ν w D e z) : b = stubParam τ w z := by
  obtain ⟨hin, hz, hp⟩ := he
  have hd : (1 - 2 * z) * (1 - 2 * z) = 1 := by rcases hz with rfl | rfl <;> norm_num
  set d := 1 - 2 * z
  set a := w * τ
  set v := d • (D.head e - D.tail e) with hv
  set p := point D e z
  have hpt : ∀ x, point D e x = p + ((x - z) * d) • v := fun x => by
    rw [point_eq, hv, smul_smul, mul_assoc, hd, mul_one, show p = point D e z from rfl, point_eq,
      add_assoc, ← add_smul, add_sub_cancel]
  have ha : (stubParam τ w z - z) * d = a := by
    rw [stubParam, add_sub_cancel_left, mul_assoc, hd, mul_one]
  have hfar : p + v ∈ U := by
    have h' := h.point_mem hin (y := 1 - z) (by rcases hz with rfl | rfl <;> simp)
    rwa [hpt, show (1 - z - z) = d by ring, hd, one_smul] at h'
  unfold stub at hmem
  rw [hpt b, hpt (stubParam τ w z), ha, segment_eq_image_lineMap] at hmem
  obtain ⟨t, ht, e'⟩ := hmem
  set β := (b - z) * d
  have hβ : a ≤ β := by
    have : β - a = (b - stubParam τ w z) * d := by rw [← ha]; simp only [β]; ring
    linarith
  simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, lineMap_apply_module] at e'
  have key : ((1 - t) * (1 - ν)) • (p - o) = (ν * (β - t * a)) • v := by
    linear_combination (norm := module) e'
  rcases hβ.eq_or_lt with hab | hab
  · have : (b - stubParam τ w z) * d = 0 := by
      rw [show (b - stubParam τ w z) * d = β - a by rw [← ha]; simp only [β]; ring, hab, sub_self]
    rcases mul_eq_zero.1 this with h' | h'
    · exact sub_eq_zero.1 h'
    · rw [h', mul_zero] at hd
      norm_num at hd
  exfalso
  have hcoef : 0 < ν * (β - t * a) := mul_pos hν.1 (by nlinarith [ht.2])
  have hv0 : v ≠ 0 := smul_ne_zero (fun h' => by rw [h', mul_zero] at hd; norm_num at hd)
    (sub_ne_zero.2 (D.tail_ne_head e).symm)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h' => by
    rw [h', sub_self, zero_mul, zero_smul] at key
    rcases smul_eq_zero.1 key.symm with h'' | h''
    · rw [← h'] at h''
      linarith
    · exact hv0 h''
  set k := ((1 - t) * (1 - ν))⁻¹ * (ν * (β - t * a)) with hk
  have hcne : (1 - t) * (1 - ν) ≠ 0 := (mul_pos (by linarith) (by linarith [hν.2])).ne'
  have hk0 : 0 < k := mul_pos (inv_pos.2 (mul_pos (by linarith) (by linarith [hν.2]))) hcoef
  have hpo : p = o + k • v := by
    rw [hk, ← smul_smul, ← key, smul_smul, inv_mul_cancel₀ hcne, one_smul, add_sub_cancel]
  refine hp (h.strictConvex.convex.openSegment_interior_self_subset_interior ho hfar ?_)
  rw [openSegment_eq_image_lineMap]
  refine ⟨k / (1 + k), ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
  rw [lineMap_apply_module', hpo]
  have : (k / (1 + k)) * (1 + k) = k := div_mul_cancel₀ _ (by positivity)
  linear_combination (norm := module) this • v

/-- A stub reaches the rim where it starts alone. -/
theorem eq_of_mem_stub (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) {e : Fin D.numEdges} {z : ℝ}
    (he : IsStubEnd D U e z) (hy₁ : stubParam τ w z ∈ Icc (0 : ℝ) 1) {y : ℝ × ℝ}
    (hy : y ∈ stub o τ ν w D e z) (hy' : y ∉ interior U) : y = point D e z := by
  have hU := h.homothety_mem_interior ho hν (h.point_mem he.1 hy₁)
  rw [stub, ← convexHull_pair] at hy
  rcases mem_of_mem_convexHull_of_notMem_interior h.strictConvex (Set.insert_subset
    (h.point_mem he.1 (by rcases he.2.1 with e | e <;> simp [e]))
    (Set.singleton_subset_iff.2 (interior_subset hU))) hy hy' with hyz | hyz
  · exact hyz
  · exact absurd (mem_singleton_iff.1 hyz ▸ hU) hy'

omit h in
/-- The end of a stub on its segment. -/
theorem stubParam_mem (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) (hw : w ∈ Icc (0 : ℝ) 1) {z : ℝ}
    (hz : z = 0 ∨ z = 1) : stubParam τ w z ∈ Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ w * τ := mul_nonneg hw.1 hτ.1.le
  have h1 : w * τ ≤ 1 := (mul_le_of_le_one_left hτ.1.le hw.2).trans (by linarith [hτ.2])
  rcases hz with rfl | rfl <;> constructor <;> simp only [stubParam] <;> linarith

variable (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2))
include hτ

/-- The end of a moved piece. -/
theorem standardPosition_succEdge (q : Fin (cutPieces D (stubCuts D U τ)).card) :
    standardPosition U o τ ν w D ((cutDiagram D _ (h.isCuts hτ)).succEdge q) =
      standardPoint U o τ ν w D (parent q) (stop q) := by
  have hS := h.isCuts hτ
  have hn : (cutDiagram D _ hS).succEdge q = hS.nextPiece q :=
    (cutDiagram D _ hS).follows_iff.1 (hS.point_start_nextPiece q)
  rw [hn, standardPosition]
  unfold IsCuts.nextPiece
  split_ifs with h1
  · rw [parent_pieceFrom, start_pieceFrom, h1]
    have e0 : point D (D.succEdge (parent q)) 0 = point D (parent q) 1 := by
      rw [point_zero, point_one, D.tail_succEdge]
    simp only [standardPoint, shift_zero hτ, shift_one hτ]
    rw [e0]
  · rw [parent_pieceFrom, start_pieceFrom]

/-- **Moved segments.**  A segment outside stands still, the middle of one inside goes onto the
copy of a part of it, and a piece next to the rim onto a stub. -/
theorem moved_cases (hw : w ∈ Icc (0 : ℝ) 1) (q : Fin (cutPieces D (stubCuts D U τ)).card) :
    (¬InDisc D U (parent q) ∧ start q = 0 ∧ stop q = 1 ∧
      standardPosition U o τ ν w D q = D.tail (parent q) ∧
      standardPoint U o τ ν w D (parent q) (stop q) = D.head (parent q)) ∨
    (∃ a b : ℝ, InDisc D U (parent q) ∧ 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      (start q = 0 ∧ a = 0 ∧ D.tail (parent q) ∈ interior U ∨
        start q = τ ∧ a = w * τ ∧ D.tail (parent q) ∉ interior U) ∧
      (stop q = 1 ∧ b = 1 ∧ D.head (parent q) ∈ interior U ∨
        stop q = 1 - τ ∧ b = 1 - w * τ ∧ D.head (parent q) ∉ interior U) ∧
      standardPosition U o τ ν w D q = homothety o ν (point D (parent q) a) ∧
      standardPoint U o τ ν w D (parent q) (stop q) = homothety o ν (point D (parent q) b)) ∨
    (∃ z, IsStubEnd D U (parent q) z ∧ start q = z * (1 - τ) ∧
      ({standardPosition U o τ ν w D q, standardPoint U o τ ν w D (parent q) (stop q)} :
        Set (ℝ × ℝ)) =
          {point D (parent q) z, homothety o ν (point D (parent q) (stubParam τ w z))} ∧
      segment ℝ (standardPosition U o τ ν w D q)
        (standardPoint U o τ ν w D (parent q) (stop q)) = stub o τ ν w D (parent q) z) := by
  have h01 : (0 : ℝ) < τ ∧ τ < 1 ∧ 0 < 1 - τ ∧ 1 - τ < 1 := by
    refine ⟨hτ.1, ?_, ?_, ?_⟩ <;> linarith [hτ.1, hτ.2]
  have hw₀ : 0 ≤ w * τ := mul_nonneg hw.1 hτ.1.le
  have hw₁ : w * τ < 1 / 2 := lt_of_le_of_lt (mul_le_of_le_one_left hτ.1.le hw.2) hτ.2
  simp only [standardPosition, standardPoint]
  rcases h.piece_cases hτ q with ⟨he, hs, hl⟩ | ⟨he, hs, hl⟩ | ⟨he, hr, hs, hl⟩ |
    ⟨he, hr, hs, hl⟩
  · refine .inl ⟨he, hs, hl, ?_, ?_⟩
    · rw [hs, if_neg (h.point_notMem_interior he (left_mem_Icc.2 zero_le_one)), point_zero]
    · rw [hl, if_neg (h.point_notMem_interior he (right_mem_Icc.2 zero_le_one)), point_one]
  · have hτ' : point D (parent q) τ ∈ interior U := h.point_mem_interior he ⟨h01.1, h01.2.1⟩
    have hτ'' : point D (parent q) (1 - τ) ∈ interior U :=
      h.point_mem_interior he ⟨h01.2.2.1, h01.2.2.2⟩
    rcases hs with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> rcases hl with ⟨hl, hh⟩ | ⟨hl, hh⟩
    · exact .inr (.inl ⟨0, 1, he, le_rfl, one_pos, le_rfl, .inl ⟨hs, rfl, ht⟩,
        .inl ⟨hl, rfl, hh⟩, by simp [hs, ht, shift_zero hτ], by simp [hl, hh, shift_one hτ]⟩)
    · exact .inr (.inl ⟨0, 1 - w * τ, he, le_rfl, by linarith, by linarith, .inl ⟨hs, rfl, ht⟩,
        .inr ⟨hl, rfl, hh⟩, by simp [hs, ht, shift_zero hτ],
        by simp [hl, hτ'', shift_right hτ]⟩)
    · exact .inr (.inl ⟨w * τ, 1, he, hw₀, by linarith, le_rfl, .inr ⟨hs, rfl, ht⟩,
        .inl ⟨hl, rfl, hh⟩, by simp [hs, hτ', shift_left], by simp [hl, hh, shift_one hτ]⟩)
    · exact .inr (.inl ⟨w * τ, 1 - w * τ, he, hw₀, by linarith, by linarith,
        .inr ⟨hs, rfl, ht⟩, .inr ⟨hl, rfl, hh⟩, by simp [hs, hτ', shift_left],
        by simp [hl, hτ'', shift_right hτ]⟩)
  · have hr' : point D (parent q) 0 ∉ interior U := by rwa [point_zero]
    refine .inr (.inr ⟨0, ⟨he, .inl rfl, hr'⟩, by rw [hs, zero_mul], ?_, ?_⟩) <;>
      rw [hs, hl, if_neg hr', if_pos (h.point_mem_interior he ⟨h01.1, h01.2.1⟩), shift_left] <;>
      simp only [stub, stubParam, zero_add, mul_zero, sub_zero, mul_one]
  · have hr' : point D (parent q) 1 ∉ interior U := by rwa [point_one]
    have e1 : 1 + w * τ * (1 - 2 * 1) = 1 - w * τ := by ring
    refine .inr (.inr ⟨1, ⟨he, .inr rfl, hr'⟩, by rw [hs, one_mul], ?_, ?_⟩) <;>
      rw [hs, hl, if_neg hr', if_pos (h.point_mem_interior he ⟨h01.2.2.1, h01.2.2.2⟩),
        shift_right hτ] <;>
      simp only [stub, stubParam, e1]
    · exact Set.pair_comm _ _
    · exact segment_symm ℝ _ _

/-- The moved pieces of a crossing. -/
theorem crossing_moved (hw : w ∈ Icc (0 : ℝ) 1) {c : Fin D.numCrossings}
    {q : Fin (cutPieces D (stubCuts D U τ)).card}
    (hq : (h.isCuts hτ).overPiece c = q ∨ (h.isCuts hτ).underPiece c = q) :
    (m ≤ (c : ℕ) ∧ InDisc D U (parent q) ∧
      standardPosition U o τ ν w D q = homothety o ν (D.tail (parent q)) ∧
      standardPoint U o τ ν w D (parent q) (stop q) = homothety o ν (D.head (parent q))) ∨
    ((c : ℕ) < m ∧ ¬InDisc D U (parent q) ∧
      standardPosition U o τ ν w D q = D.tail (parent q) ∧
      standardPoint U o τ ν w D (parent q) (stop q) = D.head (parent q)) := by
  have hp : D.overEdge c = parent q ∨ D.underEdge c = parent q := hq.imp
    (fun e => by rw [← e, IsCuts.parent_overPiece])
    (fun e => by rw [← e, IsCuts.parent_underPiece])
  rcases h.moved_cases hτ (ν := ν) hw q with ⟨he, -, -, e₁, e₂⟩ |
    ⟨a, b, he, -, -, -, ha, hb, e₁, e₂⟩ | ⟨z, ⟨he, hz, hr⟩, -⟩ <;>
    rcases h.crossing_cases hp with ⟨hm, hin, ht, hh⟩ | ⟨hm, hout⟩
  · exact absurd hin he
  · exact .inr ⟨hm, he, e₁, e₂⟩
  · obtain ⟨-, rfl, -⟩ := ha.resolve_right (fun h' => h'.2.2 ht)
    obtain ⟨-, rfl, -⟩ := hb.resolve_right (fun h' => h'.2.2 hh)
    rw [point_zero] at e₁
    rw [point_one] at e₂
    exact .inl ⟨hm, he, e₁, e₂⟩
  · exact absurd he hout
  · rcases hz with rfl | rfl
    exacts [absurd (by rwa [point_zero]) hr, absurd (by rwa [point_one]) hr]
  · exact absurd he hout

/-- The moved corners of a crossing: those of the copy inside and the old ones outside. -/
theorem movedCorners_standard (hw : w ∈ Icc (0 : ℝ) 1) (c : Fin D.numCrossings) :
    (m ≤ (c : ℕ) ∧
      movedCorners (cutDiagram D _ (h.isCuts hτ)) (standardPosition U o τ ν w D) c =
        homothety o ν '' corners D c) ∨
    ((c : ℕ) < m ∧
      movedCorners (cutDiagram D _ (h.isCuts hτ)) (standardPosition U o τ ν w D) c =
        corners D c) := by
  have hov := h.crossing_moved hτ (o := o) (ν := ν) hw (c := c) (.inl rfl)
  have hu := h.crossing_moved hτ (o := o) (ν := ν) hw (c := c) (.inr rfl)
  simp only [IsCuts.parent_overPiece, IsCuts.parent_underPiece] at hov hu
  have key : ∀ q, standardPosition U o τ ν w D ((cutDiagram D _ (h.isCuts hτ)).succEdge q) =
      standardPoint U o τ ν w D (parent q) (stop q) := h.standardPosition_succEdge hτ
  unfold movedCorners
  rw [key, key]
  rcases hov with ⟨hm, -, o₁, o₂⟩ | ⟨hm, -, o₁, o₂⟩ <;>
    rcases hu with ⟨hm', -, u₁, u₂⟩ | ⟨hm', -, u₁, u₂⟩ <;> try omega
  · refine .inl ⟨hm, ?_⟩
    simp only [cutDiagram, IsCuts.parent_overPiece, IsCuts.parent_underPiece, o₁, o₂, u₁, u₂,
      corners, image_insert_eq, image_singleton]
  · refine .inr ⟨hm, ?_⟩
    simp only [cutDiagram, IsCuts.parent_overPiece, IsCuts.parent_underPiece, o₁, o₂, u₁, u₂,
      corners]

/-- The two moved segments of a crossing cross. -/
theorem crosses_standard (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (c : Fin D.numCrossings) :
    let S := standardPosition U o τ ν w D
    let E := cutDiagram D _ (h.isCuts hτ)
    det2 (S (E.succEdge (E.overEdge c)) - S (E.overEdge c))
        (S (E.succEdge (E.underEdge c)) - S (E.underEdge c)) ≠ 0 ∧
      (openSegment ℝ (S (E.overEdge c)) (S (E.succEdge (E.overEdge c))) ∩
        openSegment ℝ (S (E.underEdge c)) (S (E.succEdge (E.underEdge c)))).Nonempty := by
  intro S E
  have key : ∀ q, S (E.succEdge q) = standardPoint U o τ ν w D (parent q) (stop q) :=
    h.standardPosition_succEdge hτ
  have hov := h.crossing_moved hτ (o := o) (ν := ν) hw (c := c) (.inl rfl)
  have hu := h.crossing_moved hτ (o := o) (ν := ν) hw (c := c) (.inr rfl)
  simp only [IsCuts.parent_overPiece, IsCuts.parent_underPiece] at hov hu
  obtain ⟨hd, y, hy, hy'⟩ := D.crosses c
  rw [key, key]
  change det2 (_ - S ((h.isCuts hτ).overPiece c)) (_ - S ((h.isCuts hτ).underPiece c)) ≠ 0 ∧ _
  simp only [E, S, cutDiagram, IsCuts.parent_overPiece, IsCuts.parent_underPiece]
  rcases hov with ⟨hm, -, o₁, o₂⟩ | ⟨hm, -, o₁, o₂⟩ <;>
    rcases hu with ⟨hm', -, u₁, u₂⟩ | ⟨hm', -, u₁, u₂⟩ <;> try omega
  all_goals rw [o₁, o₂, u₁, u₂]
  · refine ⟨?_, homothety o ν y, ?_, ?_⟩
    · have e : ∀ x x', homothety o ν x - homothety o ν x' = ν • (x - x') := fun x x' => by
        simp only [homothety_apply, vsub_eq_sub, vadd_eq_add, add_sub_add_right_eq_sub,
          ← smul_sub, sub_sub_sub_cancel_right]
      rw [e, e, det2_smul_smul]
      exact mul_ne_zero (mul_ne_zero hν.1.ne' hν.1.ne') hd
    · rw [← image_openSegment]
      exact mem_image_of_mem _ hy
    · rw [← image_openSegment]
      exact mem_image_of_mem _ hy'
  · exact ⟨hd, y, hy, hy'⟩

/-- The piece of a moved segment of a crossing is the only piece of its segment. -/
theorem eq_crossingPiece (hw : w ∈ Icc (0 : ℝ) 1) {c : Fin D.numCrossings}
    {q q' : Fin (cutPieces D (stubCuts D U τ)).card}
    (hq : (h.isCuts hτ).overPiece c = q ∨ (h.isCuts hτ).underPiece c = q)
    (hp : parent q' = parent q) : q' = q := by
  have key : ∀ r, parent r = parent q → start r = 0 := fun r hr => by
    have hp' : D.overEdge c = parent r ∨ D.underEdge c = parent r := hq.imp
      (fun e => by rw [hr, ← e, IsCuts.parent_overPiece])
      (fun e => by rw [hr, ← e, IsCuts.parent_underPiece])
    rcases h.moved_cases hτ (o := 0) (ν := 0) hw r with ⟨-, hs, -⟩ | ⟨a, b, he, -, -, -, ha, -⟩ |
      ⟨z, ⟨he, hz, hr'⟩, hs, -⟩
    · exact hs
    · rcases ha with ⟨hs, -⟩ | ⟨-, -, hr'⟩
      · exact hs
      · exact (hp'.elim (h.isPlain he (.inl hr') c).1 (h.isPlain he (.inl hr') c).2).elim
    · rcases hz with rfl | rfl
      · rw [hs, zero_mul]
      · rw [point_one] at hr'
        exact (hp'.elim (h.isPlain he (.inr hr') c).1 (h.isPlain he (.inr hr') c).2).elim
  exact piece_ext hp ((key q' hp).trans (key q rfl).symm)

/-- Moved segments that form no crossing meet at most in common ends. -/
theorem meet_standard (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hc : IsClear U m o τ ν w D) {q q' : Fin (cutPieces D (stubCuts D U τ)).card} (hne : q ≠ q')
    (hcr : ∀ c, ¬((h.isCuts hτ).overPiece c = q ∧ (h.isCuts hτ).underPiece c = q') ∧
      ¬((h.isCuts hτ).overPiece c = q' ∧ (h.isCuts hτ).underPiece c = q)) {y : ℝ × ℝ}
    (hy : y ∈ segment ℝ (standardPosition U o τ ν w D q)
      (standardPoint U o τ ν w D (parent q) (stop q)))
    (hy' : y ∈ segment ℝ (standardPosition U o τ ν w D q')
      (standardPoint U o τ ν w D (parent q') (stop q'))) :
    y ∈ ({standardPosition U o τ ν w D q,
      standardPoint U o τ ν w D (parent q) (stop q)} : Set (ℝ × ℝ)) := by
  have hw₀ : 0 ≤ w * τ := mul_nonneg hw.1 hτ.1.le
  have hparent : parent q = parent q' → start q ≠ start q' := fun hp hs => hne (piece_ext hp hs)
  -- parents that form a crossing give pieces that do
  have hcr' : ∀ c, ¬(D.overEdge c = parent q ∧ D.underEdge c = parent q') ∧
      ¬(D.overEdge c = parent q' ∧ D.underEdge c = parent q) := fun c => by
    constructor <;> rintro ⟨e₁, e₂⟩
    · exact (hcr c).1 ⟨(h.eq_crossingPiece hτ hw (.inl rfl)
        (by rw [IsCuts.parent_overPiece, e₁])).symm, (h.eq_crossingPiece hτ hw (.inr rfl)
        (by rw [IsCuts.parent_underPiece, e₂])).symm⟩
    · exact (hcr c).2 ⟨(h.eq_crossingPiece hτ hw (.inl rfl)
        (by rw [IsCuts.parent_overPiece, e₁])).symm, (h.eq_crossingPiece hτ hw (.inr rfl)
        (by rw [IsCuts.parent_underPiece, e₂])).symm⟩
  rcases h.moved_cases hτ (ν := ν) hw q with ⟨he, hs, -, e₁, e₂⟩ |
    ⟨a, b, he, ha₀, hab, hb₁, ha, hb, e₁, e₂⟩ | ⟨z, he, hs, hpair, hseg⟩ <;>
  rcases h.moved_cases hτ (ν := ν) hw q' with ⟨he', hs', -, e₁', e₂'⟩ |
    ⟨a', b', he', ha₀', hab', hb₁', ha', hb', e₁', e₂'⟩ | ⟨z', he', hs', hpair', hseg'⟩
  · rw [e₁, e₂] at hy ⊢
    rw [e₁', e₂'] at hy'
    exact (D.meet _ _ (fun hp => hparent hp (hs.trans hs'.symm)) hcr' ⟨hy, hy'⟩).1
  · -- outside and copy
    rw [e₁, e₂] at hy
    rw [e₁', e₂', ← image_segment] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    exact absurd (h.homothety_mem_interior ho hν (h.strictConvex.convex.segment_subset
      (h.point_mem he' ⟨ha₀', hab'.le.trans hb₁'⟩)
      (h.point_mem he' ⟨ha₀'.trans hab'.le, hb₁'⟩) hx))
      (h.notMem_interior he hy)
  · -- outside and stub
    rw [e₁, e₂] at hy ⊢
    rw [hseg'] at hy'
    obtain rfl := h.eq_of_mem_stub ho hν he' (stubParam_mem hτ hw he'.2.1) hy'
      (h.notMem_interior he hy)
    exact (D.meet _ _ (fun hp => he (by rw [hp]; exact he'.1)) hcr'
      ⟨hy, lineMap_mem_segment ℝ _ _ (by rcases he'.2.1 with e | e <;> simp [e])⟩).1
  · -- copy and outside
    rw [e₁', e₂'] at hy'
    rw [e₁, e₂, ← image_segment] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact absurd (h.homothety_mem_interior ho hν (h.strictConvex.convex.segment_subset
      (h.point_mem he ⟨ha₀, hab.le.trans hb₁⟩)
      (h.point_mem he ⟨ha₀.trans hab.le, hb₁⟩) hx))
      (h.notMem_interior he' hy')
  · -- two copies
    rw [e₁, e₂, ← image_segment, segment_point hab.le] at hy
    rw [e₁', e₂', ← image_segment, segment_point hab'.le] at hy'
    obtain ⟨-, ⟨s, hsI, rfl⟩, rfl⟩ := hy
    obtain ⟨-, ⟨s', hs'I, rfl⟩, hxx⟩ := hy'
    have hxx := homothety_injective o hν.1.ne' hxx
    have hp : parent q ≠ parent q' := fun hp => hparent hp (by
      rcases ha with ⟨k, -, k'⟩ | ⟨k, -, k'⟩ <;> rcases ha' with ⟨l, -, l'⟩ | ⟨l, -, l'⟩ <;>
        rw [k, l] <;> first | rfl | exact absurd (hp ▸ l') k' | exact absurd (hp.symm ▸ k') l')
    rcases point_eq_cases hp ⟨ha₀.trans hsI.1, hsI.2.trans hb₁⟩
        ⟨ha₀'.trans hs'I.1, hs'I.2.trans hb₁'⟩ hxx.symm with ⟨hs₀ | hs₀, -⟩ | ⟨c, hc'⟩
    · subst hs₀
      exact .inl (by rw [e₁, le_antisymm hsI.1 ha₀])
    · subst hs₀
      exact .inr (by rw [e₂, le_antisymm hb₁ hsI.2]; rfl)
    · rcases hc' with ⟨k, k', -⟩ | ⟨k, k', -⟩
      · exact absurd ⟨k.symm, k'.symm⟩ (hcr' c).1
      · exact absurd ⟨k'.symm, k.symm⟩ (hcr' c).2
  · -- copy and stub
    rw [hseg'] at hy'
    rw [e₁, e₂, ← image_segment, segment_point hab.le] at hy
    obtain ⟨-, ⟨s, hsI, rfl⟩, rfl⟩ := hy
    rcases eq_or_ne (parent q) (parent q') with hp | hp
    · rw [← hp] at hy' he'
      rcases he'.2.1 with rfl | rfl
      · obtain ⟨-, rfl, -⟩ := ha.resolve_left (fun k => he'.2.2 (by rw [point_zero]; exact k.2.2))
        have := h.eq_stubParam ho hν hw₀ he' (b := s) (by simp [stubParam, hsI.1]) hy'
        exact .inl (by rw [e₁, this]; simp [stubParam])
      · obtain ⟨-, rfl, -⟩ := hb.resolve_left (fun k => he'.2.2 (by rw [point_one]; exact k.2.2))
        have := h.eq_stubParam ho hν hw₀ he' (b := s)
          (by simp only [stubParam]; linarith [hsI.2]) hy'
        refine .inr (mem_singleton_iff.2 ?_)
        rw [e₂, this, stubParam]
        norm_num [sub_eq_add_neg]
    · exact absurd hy' (hc.segment_notMem _ _ he' _ he hp _
        (lineMap_mem_segment ℝ _ _ ⟨ha₀.trans hsI.1, hsI.2.trans hb₁⟩))
  · -- stub and outside
    rw [e₁', e₂'] at hy'
    rw [hseg] at hy
    rw [hpair]
    exact .inl (h.eq_of_mem_stub ho hν he (stubParam_mem hτ hw he.2.1) hy
      (h.notMem_interior he' hy'))
  · -- stub and copy
    rw [hseg] at hy
    rw [hpair]
    rw [e₁', e₂', ← image_segment, segment_point hab'.le] at hy'
    obtain ⟨-, ⟨s, hsI, rfl⟩, rfl⟩ := hy'
    rcases eq_or_ne (parent q') (parent q) with hp | hp
    · rw [← hp] at hy he ⊢
      refine .inr (mem_singleton_iff.2 ?_)
      rw [h.eq_stubParam ho hν hw₀ he (b := s) ?_ hy]
      rcases he.2.1 with rfl | rfl
      · obtain ⟨-, rfl, -⟩ := ha'.resolve_left (fun k => he.2.2 (by rw [point_zero]; exact k.2.2))
        simp [stubParam, hsI.1]
      · obtain ⟨-, rfl, -⟩ := hb'.resolve_left (fun k => he.2.2 (by rw [point_one]; exact k.2.2))
        simp only [stubParam]
        linarith [hsI.2]
    · exact absurd hy (hc.segment_notMem _ _ he _ he' hp _
        (lineMap_mem_segment ℝ _ _ ⟨ha₀'.trans hsI.1, hsI.2.trans hb₁'⟩))
  · rw [hseg] at hy
    rw [hseg'] at hy'
    obtain ⟨hp, rfl⟩ := hc.eq_of_mem _ _ _ _ he he' y hy hy'
    exact absurd (hs.trans hs'.symm) (hparent hp)

/-- Only inner pieces start in the interior, and their starts stay apart. -/
theorem injective_standard (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    Function.Injective (standardPosition U o τ ν w D) := by
  intro q q' heq
  have hS := h.isCuts hτ
  have hwτ : w * τ ∈ Ico (0 : ℝ) (1 / 2) :=
    ⟨mul_nonneg hw.1 hτ.1.le, (mul_le_of_le_one_left hτ.1.le hw.2).trans_lt hτ.2⟩
  -- starts in the interior
  have hin : ∀ r : Fin (cutPieces D (stubCuts D U τ)).card,
      point D (parent r) (start r) ∈ interior U → InDisc D U (parent r) ∧
      ((start r = 0 ∧ shift τ w (start r) = 0 ∧ D.tail (parent r) ∈ interior U) ∨
        (start r = τ ∧ shift τ w (start r) = w * τ ∧ D.tail (parent r) ∉ interior U) ∨
        (start r = 1 - τ ∧ shift τ w (start r) = 1 - w * τ ∧
          D.head (parent r) ∉ interior U)) := fun r hr => by
    rcases h.start_cases hτ r with e | ⟨e, he, ht⟩ | ⟨e, he, ht⟩
    · refine ⟨?_, .inl ⟨e, by rw [e, shift_zero hτ], by rwa [e, point_zero] at hr⟩⟩
      by_contra he
      exact h.point_notMem_interior he (x := start r)
        (by rw [e]; exact left_mem_Icc.2 zero_le_one) hr
    · exact ⟨he, .inr (.inl ⟨e, by rw [e, shift_left], ht⟩)⟩
    · exact ⟨he, .inr (.inr ⟨e, by rw [e, shift_right hτ], ht⟩)⟩
  have hU : ∀ r, point D (parent r) (start r) ∈ interior U →
      point D (parent r) (shift τ w (start r)) ∈ U := fun r hr => by
    obtain ⟨he, hc⟩ := hin r hr
    refine h.point_mem he ?_
    rcases hc with ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> constructor <;>
      linarith [hwτ.1, hwτ.2]
  simp only [standardPosition, standardPoint] at heq
  split_ifs at heq with h₁ h₂ h₂
  · obtain ⟨he, hc⟩ := hin q h₁
    obtain ⟨he', hc'⟩ := hin q' h₂
    have hpt := homothety_injective o hν.1.ne' heq
    rcases eq_or_ne (parent q) (parent q') with hp | hp
    · refine piece_ext hp ?_
      have hsh := point_injective _ (hp ▸ hpt)
      rw [← hp] at hc'
      rcases hc with ⟨k, k', k''⟩ | ⟨k, k', k''⟩ | ⟨k, k', k''⟩ <;>
        rcases hc' with ⟨l, l', l''⟩ | ⟨l, l', l''⟩ | ⟨l, l', l''⟩ <;>
        rw [k', l'] at hsh <;>
        first | exact k.trans l.symm | exact absurd k'' l'' | exact absurd l'' k'' |
          (exfalso; linarith [hwτ.1, hwτ.2])
    have hmem : ∀ r, point D (parent r) (start r) ∈ interior U →
        shift τ w (start r) ∈ Icc (0 : ℝ) 1 := fun r hr => by
      rcases (hin r hr).2 with ⟨-, e, -⟩ | ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e] <;> constructor <;>
        linarith [hwτ.1, hwτ.2]
    rcases point_eq_cases hp (hmem q h₁) (hmem q' h₂) hpt with ⟨hx, hy⟩ | ⟨c, hc₀⟩
    · by_cases hr : point D (parent q) (shift τ w (start q)) ∈ interior U
      · have key : ∀ r, point D (parent r) (start r) ∈ interior U →
            (shift τ w (start r) = 0 ∨ shift τ w (start r) = 1) →
            point D (parent r) (shift τ w (start r)) ∈ interior U →
            start r = 0 ∧ shift τ w (start r) = 0 := fun r hr hx hi => by
          rcases (hin r hr).2 with ⟨k, k', -⟩ | ⟨-, k', k''⟩ | ⟨-, k', k''⟩
          · exact ⟨k, k'⟩
          · rcases hx with hx | hx
            · rw [hx, point_zero] at hi
              exact absurd hi k''
            · exfalso; linarith [hwτ.1, hwτ.2]
          · rcases hx with hx | hx
            · exfalso; linarith [hwτ.1, hwτ.2]
            · rw [hx, point_one] at hi
              exact absurd hi k''
        obtain ⟨k, k'⟩ := key q h₁ hx hr
        obtain ⟨l, l'⟩ := key q' h₂ hy (hpt ▸ hr)
        rw [k', l', point_zero, point_zero] at hpt
        exact absurd (D.tail_injective hpt) hp
      · exact absurd (h.eq_of_rim he he' hx hy hr hpt).1 hp
    · exfalso
      have hx : shift τ w (start q) ∈ Ioo (0 : ℝ) 1 := by
        rcases hc₀ with ⟨-, -, e, -⟩ | ⟨-, -, e, -⟩ <;> rw [e]
        exacts [overParam_mem c, underParam_mem c]
      have hcr : D.overEdge c = parent q ∨ D.underEdge c = parent q :=
        hc₀.imp (fun k => k.1.symm) (fun k => k.1.symm)
      rcases hc with ⟨-, e, -⟩ | ⟨-, -, k⟩ | ⟨-, -, k⟩
      · rw [e] at hx
        exact hx.1.false
      · exact (hcr.elim (h.isPlain he (.inl k) c).1 (h.isPlain he (.inl k) c).2).elim
      · exact (hcr.elim (h.isPlain he (.inr k) c).1 (h.isPlain he (.inr k) c).2).elim
  · exact absurd (h.homothety_mem_interior ho hν (hU q h₁)) (heq ▸ h₂)
  · exact absurd (h.homothety_mem_interior ho hν (hU q' h₂)) (heq ▸ h₁)
  · exact hS.start_injective heq

/-- A crossing's quadrilateral meets the other moved segments at most in common ends. -/
theorem quad_edge_standard (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hc : IsClear U m o τ ν w D) {c : Fin D.numCrossings}
    {q : Fin (cutPieces D (stubCuts D U τ)).card} (hqo : q ≠ (h.isCuts hτ).overPiece c)
    (hqu : q ≠ (h.isCuts hτ).underPiece c) {y : ℝ × ℝ}
    (hy : y ∈ convexHull ℝ
      (movedCorners (cutDiagram D _ (h.isCuts hτ)) (standardPosition U o τ ν w D) c))
    (hy' : y ∈ segment ℝ (standardPosition U o τ ν w D q)
      (standardPoint U o τ ν w D (parent q) (stop q))) :
    y ∈ movedCorners (cutDiagram D _ (h.isCuts hτ)) (standardPosition U o τ ν w D) c ∩
      {standardPosition U o τ ν w D q, standardPoint U o τ ν w D (parent q) (stop q)} := by
  have hpo : parent q ≠ D.overEdge c := fun e => hqo
    (h.eq_crossingPiece hτ hw (.inl rfl) (by rw [IsCuts.parent_overPiece, e]))
  have hpu : parent q ≠ D.underEdge c := fun e => hqu
    (h.eq_crossingPiece hτ hw (.inr rfl) (by rw [IsCuts.parent_underPiece, e]))
  rcases h.movedCorners_standard hτ (ν := ν) hw c with ⟨hm, hcs⟩ | ⟨hm, hcs⟩ <;>
    rw [hcs] at hy ⊢
  · rw [← (homothety o ν).image_convexHull] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxU : x ∈ U := convexHull_min ((h.corners_mem c hm).trans interior_subset)
      h.strictConvex.convex hx
    rcases h.moved_cases hτ (ν := ν) hw q with ⟨he, -, -, e₁, e₂⟩ |
      ⟨a, b, he, ha₀, hab, hb₁, ha, hb, e₁, e₂⟩ | ⟨z, he, -, hpair, hseg⟩
    · rw [e₁, e₂] at hy'
      exact absurd (h.homothety_mem_interior ho hν hxU)
        (h.notMem_interior he hy')
    · rw [e₁, e₂, ← image_segment, segment_point hab.le] at hy'
      obtain ⟨-, ⟨s, hsI, rfl⟩, hxs⟩ := hy'
      obtain rfl := homothety_injective o hν.1.ne' hxs
      obtain ⟨hxc, hxe⟩ := D.quad_edge c _ hpo hpu ⟨hx,
        lineMap_mem_segment ℝ _ _ ⟨ha₀.trans hsI.1, hsI.2.trans hb₁⟩⟩
      refine ⟨mem_image_of_mem _ hxc, ?_⟩
      rw [e₁, e₂]
      rcases hxe with k | k
      · have : s = 0 := point_injective _ (k.trans (point_zero _).symm)
        subst this
        exact .inl (by rw [le_antisymm hsI.1 ha₀])
      · have : s = 1 := point_injective _ ((mem_singleton_iff.1 k).trans (point_one _).symm)
        subst this
        exact .inr (by rw [le_antisymm hb₁ hsI.2]; rfl)
    · rw [hseg] at hy'
      exact absurd hy' (hc.hull_notMem _ _ he c hm x hx)
  · have hout : y ∉ interior U := fun k =>
      Set.eq_empty_iff_forall_notMem.1 (h.fits.2.2.1 c hm) y ⟨hy, k⟩
    rcases h.moved_cases hτ (ν := ν) hw q with ⟨he, -, -, e₁, e₂⟩ |
      ⟨a, b, he, ha₀, hab, hb₁, ha, hb, e₁, e₂⟩ | ⟨z, he, -, hpair, hseg⟩
    · rw [e₁, e₂] at hy' ⊢
      exact D.quad_edge c _ hpo hpu ⟨hy, hy'⟩
    · rw [e₁, e₂, ← image_segment] at hy'
      obtain ⟨x, hx, rfl⟩ := hy'
      exact absurd (h.homothety_mem_interior ho hν (h.strictConvex.convex.segment_subset
        (h.point_mem he ⟨ha₀, hab.le.trans hb₁⟩)
        (h.point_mem he ⟨ha₀.trans hab.le, hb₁⟩) hx)) hout
    · rw [hseg] at hy'
      rw [hpair]
      obtain rfl := h.eq_of_mem_stub ho hν he (stubParam_mem hτ hw he.2.1) hy' hout
      exact ⟨(D.quad_edge c _ hpo hpu ⟨hy, lineMap_mem_segment ℝ _ _
        (by rcases he.2.1 with e | e <;> simp [e])⟩).1, .inl rfl⟩

/-- **Position.**  While the stubs are clear the moved corners are in position. -/
theorem isPosition_standard (ho : o ∈ interior U) (hν : ν ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1)
    (hc : IsClear U m o τ ν w D) :
    IsPosition (cutDiagram D _ (h.isCuts hτ)) (standardPosition U o τ ν w D) where
  injective := h.injective_standard hτ ho hν hw
  crosses := h.crosses_standard hτ hν hw
  meet q q' hne hcr := by
    rintro y ⟨hy, hy'⟩
    have key : ∀ r, standardPosition U o τ ν w D
        ((cutDiagram D _ (h.isCuts hτ)).succEdge r) =
        standardPoint U o τ ν w D (parent r) (stop r) := h.standardPosition_succEdge hτ
    simp only [movedSegment, key] at hy hy' ⊢
    exact ⟨h.meet_standard hτ ho hν hw hc hne hcr hy hy',
      h.meet_standard hτ ho hν hw hc hne.symm (fun c => (hcr c).symm) hy' hy⟩
  quad_edge c q hqo hqu := by
    rintro y ⟨hy, hy'⟩
    have key : standardPosition U o τ ν w D ((cutDiagram D _ (h.isCuts hτ)).succEdge q) =
        standardPoint U o τ ν w D (parent q) (stop q) := h.standardPosition_succEdge hτ q
    simp only [movedSegment, key] at hy' ⊢
    exact h.quad_edge_standard hτ ho hν hw hc hqo hqu hy hy'
  quad_quad c c' hne := by
    rintro y ⟨hy, hy'⟩
    have hin : ∀ x : Fin D.numCrossings, m ≤ (x : ℕ) → ∀ y ∈ convexHull ℝ (homothety o ν '' corners D x),
        y ∈ interior U := fun x hx y hy => by
      rw [← (homothety o ν).image_convexHull] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact h.homothety_mem_interior ho hν
        (convexHull_min ((h.corners_mem x hx).trans interior_subset) h.strictConvex.convex hz)
    have hout : ∀ x : Fin D.numCrossings, (x : ℕ) < m →
        ∀ y ∈ convexHull ℝ (corners D x), y ∉ interior U :=
      fun x hx y hy k => Set.eq_empty_iff_forall_notMem.1 (h.fits.2.2.1 x hx) y ⟨hy, k⟩
    rcases h.movedCorners_standard hτ (ν := ν) hw c with ⟨hm, hcs⟩ | ⟨hm, hcs⟩ <;>
      rcases h.movedCorners_standard hτ (ν := ν) hw c' with ⟨hm', hcs'⟩ | ⟨hm', hcs'⟩ <;>
      rw [hcs] at hy ⊢ <;> rw [hcs'] at hy' ⊢
    · rw [← (homothety o ν).image_convexHull] at hy hy'
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨x', hx', e⟩ := hy'
      obtain rfl := homothety_injective o hν.1.ne' e
      exact ⟨mem_image_of_mem _ (D.quad_quad c c' hne ⟨hx, hx'⟩).1,
        mem_image_of_mem _ (D.quad_quad c c' hne ⟨hx, hx'⟩).2⟩
    · exact absurd (hin c hm y hy) (hout c' hm' y hy')
    · exact absurd (hin c' hm' y hy') (hout c hm y hy)
    · exact D.quad_quad c c' hne ⟨hy, hy'⟩

end IsInner

end FloerLinks.InnerMoves

end

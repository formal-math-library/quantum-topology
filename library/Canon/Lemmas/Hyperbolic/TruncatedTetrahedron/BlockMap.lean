/-
A truncated tetrahedron without its ideal points is a block without the corresponding edges.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.BlowUp

/-!
# The block of a truncated tetrahedron

In barycentric coordinates a block is the part `bᵢ ≤ 2/3` of the simplex.  A stretch of one
coordinate carries the blown-up tetrahedron to it, keeping the ratios of the other three.  So the
truncated tetrahedron without its ideal points is homeomorphic to the block without the edges of
angle zero, faces going to faces and truncations to triangles, and on a truncation the map depends
only on the coordinates dual to the other three faces.

## Main result

* `UpperHalfSpace.TruncatedTetrahedron.exists_homeomorph_blockSet`.
-/

noncomputable section

open Finset Matrix Set Topology

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The sum of the coordinates other than `i`. -/
def restSum (q : Fin 4 → ℝ) (i : Fin 4) : ℝ := (∑ j, q j) - q i

/-- The coordinate that the truncation `i` gives to the face opposite to it. -/
def cutValue (V : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  ((V *ᵥ q) i - V i i * q i) / -V i i

/-- The factor that carries the truncation of the blown-up tetrahedron to that of the block. -/
def stretchFactor (V : Matrix (Fin 4) (Fin 4) ℝ) (q : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  2 * restSum q i / (3 * cutValue V q i - restSum q i)

/-- Stretch the excess of each coordinate over the sum of the others. -/
def stretch (k : (Fin 4 → ℝ) → Fin 4 → ℝ) (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => q i + max 0 (q i - restSum q i) * (k q i - 1)

/-- The block in barycentric coordinates. -/
def blockSet : Set (Fin 4 → ℝ) := {b | (∀ i, 0 ≤ b i ∧ b i ≤ 2 / 3) ∧ ∑ i, b i = 1}

/-- The edges of the block whose angle is zero. -/
def cuspEdges (V : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {b | ∃ i j, i ≠ j ∧ V i i * V j j = V i j ^ 2 ∧ ∀ k, k ≠ i → k ≠ j → b k = 0}

/-- The truncated tetrahedron without its ideal points, in coordinates dual to the faces. -/
def openPolytope (V : Matrix (Fin 4) (Fin 4) ℝ) : Set (Fin 4 → ℝ) :=
  {p | p ∈ dualPolytope V ∧ 0 < p ⬝ᵥ (V *ᵥ p)}

/-- The point of the block of a point of the graph. -/
def blockMap (V : Matrix (Fin 4) (Fin 4) ℝ) (z : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  (∑ j, stretch (stretchFactor V) (blowUp z) j)⁻¹ • stretch (stretchFactor V) (blowUp z)

variable {V : Matrix (Fin 4) (Fin 4) ℝ} {q : Fin 4 → ℝ}

/-- At most one coordinate exceeds the sum of the others. -/
theorem le_restSum_of_restSum_lt (hq : ∀ i, 0 ≤ q i) {i j : Fin 4} (hij : j ≠ i)
    (hi : restSum q i < q i) : q j ≤ restSum q j := by
  simp only [restSum] at *
  have : q i ≤ ∑ k ∈ Finset.univ.erase j, q k :=
    single_le_sum (f := q) (fun k _ => hq k) (mem_erase.2 ⟨hij.symm, Finset.mem_univ i⟩)
  rw [← add_sum_erase _ _ (Finset.mem_univ j)] at hi ⊢
  linarith [hq j]

/-- A coordinate below the sum of the others is not stretched. -/
theorem stretch_of_le (k : (Fin 4 → ℝ) → Fin 4 → ℝ) {i : Fin 4} (hi : q i ≤ restSum q i) :
    stretch k q i = q i := by
  simp [stretch, max_eq_left (sub_nonpos.2 hi)]

/-- A coordinate above the sum of the others. -/
theorem stretch_of_lt (k : (Fin 4 → ℝ) → Fin 4 → ℝ) {i : Fin 4} (hi : restSum q i < q i) :
    stretch k q i = restSum q i + (q i - restSum q i) * k q i := by
  rw [stretch, max_eq_right (sub_nonneg.2 hi.le)]
  ring

/-- The stretch keeps everything but the large coordinate, and so the sum of the others. -/
theorem restSum_stretch (hq : ∀ i, 0 ≤ q i) (k : (Fin 4 → ℝ) → Fin 4 → ℝ) {i : Fin 4}
    (hi : restSum q i < q i) :
    (∀ j, j ≠ i → stretch k q j = q j) ∧ restSum (stretch k q) i = restSum q i ∧
      cutValue V (stretch k q) i = cutValue V q i := by
  have hj : ∀ j, j ≠ i → stretch k q j = q j := fun j hji =>
    stretch_of_le k (le_restSum_of_restSum_lt hq hji hi)
  refine ⟨hj, ?_, ?_⟩
  · simp only [restSum]
    rw [← add_sum_erase _ _ (Finset.mem_univ i), ← add_sum_erase _ q (Finset.mem_univ i),
      sum_congr rfl fun j hm => hj j (ne_of_mem_erase hm)]
    ring
  · simp only [cutValue, mulVec, dotProduct]
    rw [← add_sum_erase _ _ (Finset.mem_univ i),
      ← add_sum_erase _ (fun x => V i x * q x) (Finset.mem_univ i),
      sum_congr rfl fun j hm => by rw [hj j (ne_of_mem_erase hm)]]
    ring

/-- A stretch is undone by the stretch with inverse factor. -/
theorem stretch_stretch (hq : ∀ i, 0 ≤ q i) {k k' : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (h : ∀ i, restSum q i < q i → 0 < k q i ∧ k q i * k' (stretch k q) i = 1) :
    stretch k' (stretch k q) = q := by
  by_cases hex : ∃ i, restSum q i < q i
  · obtain ⟨i, hi⟩ := hex
    obtain ⟨hj, hR, -⟩ := restSum_stretch (V := 0) hq k hi
    obtain ⟨hk, hkk⟩ := h i hi
    have hyi : restSum (stretch k q) i < stretch k q i := by
      rw [hR, stretch_of_lt k hi]
      exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 hi) hk)
    have hy : ∀ j, 0 ≤ stretch k q j := fun j => by
      rcases eq_or_ne j i with rfl | hji
      · refine le_trans ?_ hyi.le
        rw [hR, restSum, ← add_sum_erase _ _ (Finset.mem_univ j), add_sub_cancel_left]
        exact sum_nonneg fun l _ => hq l
      · rw [hj j hji]; exact hq j
    funext j
    rcases eq_or_ne j i with rfl | hji
    · rw [stretch_of_lt k' hyi, hR, stretch_of_lt k hi, add_sub_cancel_left, mul_assoc, hkk]
      ring
    · rw [stretch_of_le k' (le_restSum_of_restSum_lt hy hji hyi), hj j hji]
  · simp only [not_exists, not_lt] at hex
    have : stretch k q = q := funext fun j => stretch_of_le k (hex j)
    rw [this]
    exact funext fun j => stretch_of_le k' (hex j)

/-- The bounds of a coordinate after a stretch. -/
theorem stretch_le (hq : ∀ i, 0 ≤ q i) {k : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hk : ∀ i, restSum q i < q i → 0 < k q i) (B : (Fin 4 → ℝ) → Fin 4 → ℝ)
    (hB : ∀ y i, (∀ j, 0 ≤ y j) → y i ≤ restSum y i → y i ≤ B y i)
    (hbound : ∀ i, restSum q i < q i →
      restSum q i + (q i - restSum q i) * k q i ≤ B (stretch k q) i) :
    (∀ i, 0 ≤ stretch k q i) ∧ (∀ i, stretch k q i ≤ B (stretch k q) i) ∧
      (∀ i, q i ≤ stretch k q i ∨ restSum q i ≤ stretch k q i) := by
  have hnn : ∀ i, 0 ≤ stretch k q i ∧ (q i ≤ stretch k q i ∨ restSum q i ≤ stretch k q i) := by
    intro i
    rcases le_or_gt (q i) (restSum q i) with hi | hi
    · rw [stretch_of_le k hi]; exact ⟨hq i, Or.inl le_rfl⟩
    · rw [stretch_of_lt k hi]
      have hpos := mul_pos (sub_pos.2 hi) (hk i hi)
      have : 0 ≤ restSum q i := by
        rw [restSum, ← add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
        exact sum_nonneg fun l _ => hq l
      exact ⟨by linarith, Or.inr (by linarith)⟩
  refine ⟨fun i => (hnn i).1, fun i => ?_, fun i => (hnn i).2⟩
  rcases le_or_gt (q i) (restSum q i) with hi | hi
  · refine hB _ _ (fun j => (hnn j).1) ?_
    rw [stretch_of_le k hi]
    by_cases hex : ∃ l, restSum q l < q l
    · obtain ⟨l, hl⟩ := hex
      have hil : i ≠ l := fun e => (e ▸ hl).not_ge hi
      have hyl : restSum (stretch k q) l < stretch k q l := by
        rw [(restSum_stretch (V := 0) hq k hl).2.1, stretch_of_lt k hl]
        exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 hl) (hk l hl))
      have := le_restSum_of_restSum_lt (fun j => (hnn j).1) hil hyl
      rwa [stretch_of_le k hi] at this
    · simp only [not_exists, not_lt] at hex
      rwa [show stretch k q = q from funext fun j => stretch_of_le k (hex j)]
  · rw [stretch_of_lt k hi]
    exact hbound i hi

/-- Stretches with factors of degree zero are homogeneous. -/
theorem stretch_smul {k : (Fin 4 → ℝ) → Fin 4 → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hk : ∀ i, k (s • q) i = k q i) : stretch k (s • q) = s • stretch k q := by
  funext i
  have hR : restSum (s • q) i = s * restSum q i := by
    simp only [restSum, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring
  simp only [stretch, hk, hR, Pi.smul_apply, smul_eq_mul]
  rw [← mul_sub, ← mul_zero s, ← mul_max_of_nonneg _ _ hs, mul_zero]
  ring

/-- The factor has degree zero. -/
theorem stretchFactor_smul {s : ℝ} (hs : s ≠ 0) (i : Fin 4) :
    stretchFactor V (s • q) i = stretchFactor V q i := by
  simp only [stretchFactor, restSum, cutValue, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  rw [show 2 * (s * ∑ j, q j - s * q i) = s * (2 * ((∑ j, q j) - q i)) by ring,
    show 3 * ((s * (V *ᵥ q) i - V i i * (s * q i)) / -V i i) - (s * ∑ j, q j - s * q i) =
      s * (3 * (((V *ᵥ q) i - V i i * q i) / -V i i) - ((∑ j, q j) - q i)) by ring,
    mul_div_mul_left _ _ hs]

variable (h : IsNearRegular V)
include h

/-- The corner form compares a coordinate with the bound `R / 2 + 3 X / 2`. -/
theorem cornerForm_eq (q : Fin 4 → ℝ) (i : Fin 4) : cornerForm V i q =
    -V i i * (2 / 3) * (restSum q i / 2 + 3 * cutValue V q i / 2 - q i) := by
  have := (h.diag i).2
  have hne : V i i ≠ 0 := by linarith
  simp only [cornerForm, restSum, cutValue, div_neg]
  field_simp
  ring

/-- The cut value is nearly the sum of the other coordinates. -/
theorem le_cutValue (hq : ∀ i, 0 ≤ q i) (i : Fin 4) :
    12 / 13 * restSum q i ≤ cutValue V q i := by
  have hd := h.diag i
  rw [cutValue, le_div_iff₀ (by linarith : 0 < -V i i)]
  simp only [restSum, mulVec, dotProduct]
  rw [← add_sum_erase _ _ (Finset.mem_univ i),
    ← add_sum_erase _ (fun x => V i x * q x) (Finset.mem_univ i), add_sub_cancel_left,
    add_sub_cancel_left]
  rw [mul_sum, sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := mul_le_mul_of_nonneg_right (h.off (ne_of_mem_erase hj).symm).1 (hq j)
  have h2 := mul_le_mul_of_nonneg_left (show -V i i ≤ 26 / 100 by linarith) (hq j)
  nlinarith

/-- On the blown-up tetrahedron the other coordinates are not all zero. -/
theorem restSum_pos (hq : ∀ i, 0 ≤ q i) (hs : 0 < ∑ i, q i) {i : Fin 4}
    (hc : 0 ≤ cornerForm V i q) : 0 < restSum q i := by
  have hd := h.diag i
  have hR : 0 ≤ restSum q i := by
    rw [restSum, ← add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left]
    exact sum_nonneg fun l _ => hq l
  refine hR.lt_of_ne fun e => ?_
  have hz : ∀ j, j ≠ i → q j = 0 := fun j hj => by
    rw [restSum, ← add_sum_erase _ _ (Finset.mem_univ i), add_sub_cancel_left, eq_comm] at e
    exact (sum_eq_zero_iff_of_nonneg fun l _ => hq l).1 e j (mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  have hX : cutValue V q i = 0 := by
    simp only [cutValue, mulVec, dotProduct]
    rw [sum_eq_single i (fun j _ hj => by simp [hz j hj]) fun hn => absurd (Finset.mem_univ i) hn]
    simp
  have hqi : q i = ∑ j, q j := by
    simp only [restSum] at e; linarith
  rw [cornerForm_eq h, hX, ← e] at hc
  nlinarith

/-- The stretch carries the cone of the blown-up tetrahedron to that of the block, invertibly. -/
theorem stretch_spec (hq : ∀ i, 0 ≤ q i) (hs : 0 < ∑ i, q i) (hc : ∀ i, 0 ≤ cornerForm V i q) :
    (∀ i, 0 ≤ stretch (stretchFactor V) q i) ∧
      (∀ i, stretch (stretchFactor V) q i ≤ 2 * restSum (stretch (stretchFactor V) q) i) ∧
      0 < ∑ i, stretch (stretchFactor V) q i ∧
      stretch (fun y i => (stretchFactor V y i)⁻¹) (stretch (stretchFactor V) q) = q := by
  have hpos : ∀ i, 0 < stretchFactor V q i := fun i => by
    have := restSum_pos h hq hs (hc i)
    have := le_cutValue h hq i
    exact div_pos (by linarith) (by linarith)
  obtain ⟨h0, hB, hlow⟩ := stretch_le hq (fun i _ => hpos i) (fun y i => 2 * restSum y i)
    (fun y i hy hi => by linarith [hy i]) fun i hi => by
      rw [(restSum_stretch (V := V) hq _ hi).2.1]
      have hR := restSum_pos h hq hs (hc i)
      have hX := le_cutValue h hq i
      have hd := h.diag i
      have hT : q i - restSum q i ≤ (3 * cutValue V q i - restSum q i) / 2 := by
        have := hc i
        rw [cornerForm_eq h] at this
        nlinarith
      have := mul_le_mul_of_nonneg_right hT (hpos i).le
      have e : (3 * cutValue V q i - restSum q i) / 2 * stretchFactor V q i = restSum q i := by
        rw [stretchFactor]
        field_simp [show (3 * cutValue V q i - restSum q i) ≠ 0 by linarith]
      linarith
  refine ⟨h0, hB, ?_, stretch_stretch hq fun i hi => ⟨hpos i, ?_⟩⟩
  · obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hn
      simp only [not_exists, not_lt] at hn
      exact hs.not_ge (sum_nonpos fun i _ => hn i)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun l _ => h0 l) (Finset.mem_univ i))
    rcases hlow i with h1 | h1
    · exact hi.trans_le h1
    · exact (restSum_pos h hq hs (hc i)).trans_le h1
  · rw [show stretchFactor V (stretch (stretchFactor V) q) i = stretchFactor V q i by
      rw [stretchFactor, stretchFactor, (restSum_stretch (V := V) hq _ hi).2.1,
        (restSum_stretch (V := V) hq _ hi).2.2]]
    exact mul_inv_cancel₀ (hpos i).ne'

/-- The inverse stretch carries the cone of the block back. -/
theorem stretch_inv_spec (hq : ∀ i, 0 ≤ q i) (hs : 0 < ∑ i, q i)
    (hb : ∀ i, q i ≤ 2 * restSum q i) :
    let k : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y i => (stretchFactor V y i)⁻¹
    (∀ i, 0 ≤ stretch k q i) ∧ (∀ i, 0 ≤ cornerForm V i (stretch k q)) ∧
      0 < ∑ i, stretch k q i ∧ stretch (stretchFactor V) (stretch k q) = q := by
  intro k
  have hR : ∀ i, 0 < restSum q i := fun i => by
    by_contra hn
    have : q i ≤ 0 := by linarith [hb i, not_lt.1 hn]
    have : ∑ j, q j ≤ 0 := by
      have := not_lt.1 hn
      simp only [restSum] at this
      linarith
    linarith
  have hpos : ∀ i, 0 < stretchFactor V q i := fun i => by
    have := hR i
    have := le_cutValue h hq i
    exact div_pos (by linarith) (by linarith)
  obtain ⟨h0, hB, hlow⟩ := stretch_le hq (k := k) (fun i _ => inv_pos.2 (hpos i))
    (fun y i => restSum y i / 2 + 3 * cutValue V y i / 2)
    (fun y i hy hi => by
      have := le_cutValue h hy i
      linarith [hy i]) fun i hi => by
      rw [(restSum_stretch (V := V) hq _ hi).2.1, (restSum_stretch (V := V) hq _ hi).2.2]
      have := hR i
      have := le_cutValue h hq i
      have hT : q i - restSum q i ≤ restSum q i := by linarith [hb i]
      have := mul_le_mul_of_nonneg_right hT (inv_pos.2 (hpos i)).le
      have e : restSum q i * (stretchFactor V q i)⁻¹ =
          (3 * cutValue V q i - restSum q i) / 2 := by
        rw [stretchFactor, inv_div]
        field_simp
      change restSum q i + (q i - restSum q i) * (stretchFactor V q i)⁻¹ ≤ _
      linarith
  refine ⟨h0, fun i => ?_, ?_, stretch_stretch hq fun i hi => ⟨inv_pos.2 (hpos i), ?_⟩⟩
  · rw [cornerForm_eq h]
    have := (h.diag i).2
    exact mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (sub_nonneg.2 (hB i))
  · obtain ⟨i, hi⟩ : ∃ i, 0 < q i := by
      by_contra hn
      simp only [not_exists, not_lt] at hn
      exact hs.not_ge (sum_nonpos fun i _ => hn i)
    refine lt_of_lt_of_le ?_ (single_le_sum (fun l _ => h0 l) (Finset.mem_univ i))
    rcases hlow i with h1 | h1
    · exact hi.trans_le h1
    · exact (hR i).trans_le h1
  · rw [show stretchFactor V (stretch k q) i = stretchFactor V q i by
      rw [stretchFactor, stretchFactor, (restSum_stretch (V := V) hq _ hi).2.1,
        (restSum_stretch (V := V) hq _ hi).2.2]]
    exact inv_mul_cancel₀ (hpos i).ne'

/-- The stretched blown-up point. -/
theorem stretch_blowUp_spec {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V) :
    (∀ i, 0 ≤ blowUp z i) ∧ 0 < ∑ i, blowUp z i ∧ (∀ i, 0 ≤ cornerForm V i (blowUp z)) := by
  obtain ⟨h0, h3, hc⟩ := mapsTo_blowUp h hz
  exact ⟨h0, by rw [h3]; norm_num, hc⟩

/-- The map to the block is onto it and injective. -/
theorem bijOn_blockMap : BijOn (blockMap V) (blowUpGraph V) blockSet := by
  set k : (Fin 4 → ℝ) → Fin 4 → ℝ := fun y i => (stretchFactor V y i)⁻¹ with hk
  have hhom : ∀ (s : ℝ), 0 < s → ∀ q, stretch k (s • q) = s • stretch k q := fun s hs q =>
    stretch_smul hs.le fun i => by simp only [hk, stretchFactor_smul hs.ne']
  refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun b hb => ?_⟩
  · obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
    obtain ⟨y0, yb, ys, -⟩ := stretch_spec h h0 hs hc
    refine ⟨fun i => ⟨mul_nonneg (inv_nonneg.2 ys.le) (y0 i), ?_⟩, ?_⟩
    · simp only [blockMap, Pi.smul_apply, smul_eq_mul]
      rw [inv_mul_le_iff₀ ys]
      have := yb i
      simp only [restSum] at this
      linarith
    · simp only [blockMap, Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ ys.ne']
  · obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
    obtain ⟨-, -, ys, yi⟩ := stretch_spec h h0 hs hc
    obtain ⟨h0', hs', hc'⟩ := stretch_blowUp_spec h hz'
    obtain ⟨-, -, ys', yi'⟩ := stretch_spec h h0' hs' hc'
    refine injOn_blowUp h hz hz' ?_
    have e' := congrArg (stretch k) e
    simp only [blockMap] at e'
    rw [hhom _ (inv_pos.2 ys), hhom _ (inv_pos.2 ys'), yi, yi'] at e'
    have hsum := congrArg (fun q : Fin 4 → ℝ => ∑ i, q i) e'
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, (mapsTo_blowUp h hz).2.1,
      (mapsTo_blowUp h hz').2.1] at hsum
    rw [mul_right_cancel₀ (by norm_num) hsum] at e'
    exact smul_right_injective _ (inv_ne_zero ys'.ne') e'
  · have hb' : ∀ i, b i ≤ 2 * restSum b i := fun i => by
      simp only [restSum, hb.2]; linarith [(hb.1 i).2]
    obtain ⟨q0, qc, qs, qe⟩ := stretch_inv_spec h (fun i => (hb.1 i).1) (by rw [hb.2]; norm_num) hb'
    set q := stretch k b with hq
    have h3 : 0 < 3 / ∑ i, q i := div_pos three_pos qs
    have hmem : (3 / ∑ i, q i) • q ∈ blownUpPolytope V := by
      refine ⟨fun i => mul_nonneg h3.le (q0 i), ?_, fun i => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]; field_simp
      · have : cornerForm V i ((3 / ∑ j, q j) • q) = (3 / ∑ j, q j) * cornerForm V i q := by
          simp only [cornerForm, mulVec_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]; ring
        rw [this]
        exact mul_nonneg h3.le (qc i)
    obtain ⟨z, hz, hze⟩ := (image_blowUp h).symm ▸ hmem
    refine ⟨z, hz, ?_⟩
    rw [blockMap, hze, stretch_smul h3.le fun i => stretchFactor_smul h3.ne' i, qe]
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, hb.2, mul_one]
    rw [smul_smul, inv_mul_cancel₀ h3.ne', one_smul]

/-- The faces are kept. -/
theorem blockMap_eq_zero_iff {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V) (i : Fin 4) :
    blockMap V z i = 0 ↔ z.1 i = 0 := by
  obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
  obtain ⟨y0, -, ys, -⟩ := stretch_spec h h0 hs hc
  rw [← blowUp_apply_eq_zero_iff h hz i]
  simp only [blockMap, Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, ys.ne', false_or]
  rcases le_or_gt (blowUp z i) (restSum (blowUp z) i) with hi | hi
  · rw [stretch_of_le _ hi]
  · have hR := restSum_pos h h0 hs (hc i)
    rw [stretch_of_lt _ hi]
    have hX := le_cutValue h h0 i
    have hk : 0 < stretchFactor V (blowUp z) i := div_pos (by linarith) (by linarith)
    have := mul_pos (sub_pos.2 hi) hk
    constructor <;> intro e <;> linarith

/-- The triangles of the block are the blown-up truncations. -/
theorem blockMap_eq_two_thirds_iff {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V)
    (i : Fin 4) : blockMap V z i = 2 / 3 ↔ (V *ᵥ z.1) i = 0 ∧ z.2 = Pi.single i 1 := by
  obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
  obtain ⟨y0, yb, ys, -⟩ := stretch_spec h h0 hs hc
  have hR := restSum_pos h h0 hs (hc i)
  have hX := le_cutValue h h0 i
  have hd := h.diag i
  have hcz : cornerForm V i (blowUp z) = 0 ↔ (V *ᵥ z.1) i = 0 ∧ z.2 = Pi.single i 1 := by
    rw [cornerForm_blowUp hz.1.1.2 hz.2.1.2]
    have hnn : ∀ j, 0 ≤ (V i j - V i i) * z.2 j := fun j => by
      refine mul_nonneg ?_ (hz.2.1.1 j)
      rcases eq_or_ne i j with rfl | hij
      · simp
      · linarith [(h.off hij).1]
    rw [add_eq_zero_iff_of_nonneg (mul_nonneg zero_le_two (hz.1.2 i)) (sum_nonneg fun j _ => hnn j),
      sum_eq_zero_iff_of_nonneg fun j _ => hnn j]
    refine and_congr (by simp) ⟨fun hj => funext fun j => ?_, fun e j _ => ?_⟩
    · have hzero : ∀ j, j ≠ i → z.2 j = 0 := fun j hji => by
        have := (h.off hji.symm).1
        exact (mul_eq_zero.1 (hj j (Finset.mem_univ j))).resolve_left (by linarith)
      rcases eq_or_ne j i with rfl | hji
      · rw [Pi.single_eq_same, ← hz.2.1.2]
        exact (sum_eq_single j (fun l _ hl => hzero l hl) fun hn => absurd (Finset.mem_univ j) hn).symm
      · rw [Pi.single_eq_of_ne hji, hzero j hji]
    · rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [e, hji]
  rw [← hcz, cornerForm_eq h]
  have e2 : blockMap V z i = 2 / 3 ↔ stretch (stretchFactor V) (blowUp z) i =
      2 * restSum (stretch (stretchFactor V) (blowUp z)) i := by
    simp only [blockMap, Pi.smul_apply, smul_eq_mul, restSum]
    rw [inv_mul_eq_iff_eq_mul₀ ys.ne']
    constructor <;> intro e <;> linarith
  rw [e2, mul_eq_zero, or_iff_right (mul_ne_zero (by linarith) (by norm_num))]
  rcases le_or_gt (blowUp z i) (restSum (blowUp z) i) with hi | hi
  · have h1 := stretch_of_le (stretchFactor V) hi
    constructor
    · intro e
      have hle : stretch (stretchFactor V) (blowUp z) i ≤
          restSum (stretch (stretchFactor V) (blowUp z)) i := by
        by_cases hex : ∃ l, restSum (blowUp z) l < blowUp z l
        · obtain ⟨l, hl⟩ := hex
          obtain ⟨hj, hRl, -⟩ := restSum_stretch (V := V) h0 (stretchFactor V) hl
          have hXl := le_cutValue h h0 l
          have hRlp := restSum_pos h h0 hs (hc l)
          refine le_restSum_of_restSum_lt y0 (fun e' => (e' ▸ hl).not_ge hi) (i := l) ?_
          rw [hRl, stretch_of_lt _ hl]
          exact lt_add_of_pos_right _ (mul_pos (sub_pos.2 hl) (div_pos (by linarith) (by linarith)))
        · simp only [not_exists, not_lt] at hex
          rwa [show stretch (stretchFactor V) (blowUp z) = blowUp z from
            funext fun j => stretch_of_le _ (hex j)]
      have hy : stretch (stretchFactor V) (blowUp z) i ≤ 0 := by linarith
      exfalso
      simp only [restSum] at e
      linarith [y0 i]
    · intro e
      linarith
  · obtain ⟨-, hRi, -⟩ := restSum_stretch (V := V) h0 (stretchFactor V) hi
    rw [hRi, stretch_of_lt _ hi, stretchFactor, ← mul_div_assoc]
    have hd' : 0 < 3 * cutValue V (blowUp z) i - restSum (blowUp z) i := by linarith
    rw [← eq_sub_iff_add_eq', div_eq_iff hd'.ne']
    constructor <;> intro e <;> nlinarith

/-- On a truncation the map keeps the ratios of the other three coordinates. -/
theorem blockMap_apply_of_single {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V)
    {i j : Fin 4} (hji : j ≠ i) (hi : (V *ᵥ z.1) i = 0) (he : z.2 = Pi.single i 1) :
    blockMap V z j = z.1 j / (3 * (1 - z.1 i)) := by
  have h23 := (blockMap_eq_two_thirds_iff h hz i).2 ⟨hi, he⟩
  obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
  obtain ⟨y0, -, ys, -⟩ := stretch_spec h h0 hs hc
  have hR : restSum (blowUp z) i = 2 * (1 - z.1 i) := by
    rw [restSum, (mapsTo_blowUp h hz).2.1, blowUp, he, Pi.single_eq_same]; ring
  have hcorner : cornerForm V i (blowUp z) = 0 := by
    rw [cornerForm_blowUp hz.1.1.2 hz.2.1.2, hi, he]
    simp [Pi.single_apply]
  have hlt : restSum (blowUp z) i < blowUp z i := by
    have := restSum_pos h h0 hs (hc i)
    have := le_cutValue h h0 i
    rw [cornerForm_eq h, mul_eq_zero,
      or_iff_right (mul_ne_zero (by linarith [(h.diag i).2]) (by norm_num))] at hcorner
    linarith
  obtain ⟨hj, hRi, -⟩ := restSum_stretch (V := V) h0 (stretchFactor V) hlt
  have htot : ∑ l, stretch (stretchFactor V) (blowUp z) l = 6 * (1 - z.1 i) := by
    simp only [blockMap, Pi.smul_apply, smul_eq_mul] at h23
    rw [inv_mul_eq_iff_eq_mul₀ ys.ne'] at h23
    rw [restSum] at hRi
    linarith
  simp only [blockMap, Pi.smul_apply, smul_eq_mul, htot, hj j hji]
  simp only [blowUp, he, Pi.single_eq_of_ne hji, add_zero]
  rw [inv_mul_eq_div, div_eq_div_iff (by rw [← htot]; exact ys.ne') (by linarith)]
  ring

/-- Over the truncated tetrahedron without ideal points the graph is a function. -/
theorem existsUnique_blowUpGraph {p : Fin 4 → ℝ} (hp : p ∈ openPolytope V) :
    ∃! δ, (p, δ) ∈ blowUpGraph V := by
  have hone : ∀ i, (V *ᵥ p) i = 0 → ∀ j, j ≠ i → (V *ᵥ p) j ≠ 0 := fun i hi j hji hj => by
    obtain ⟨hz, -⟩ := h.of_mulVec_eq_zero_pair hp.1.1 hji.symm hi hj
    refine hp.2.ne' (sum_eq_zero fun l _ => ?_)
    rcases eq_or_ne l i with rfl | hli
    · rw [hi, mul_zero]
    rcases eq_or_ne l j with rfl | hlj
    · rw [hj, mul_zero]
    rw [hz l hli hlj, zero_mul]
  by_cases hex : ∃ i, (V *ᵥ p) i = 0
  · obtain ⟨i, hi⟩ := hex
    refine ⟨Pi.single i 1, ⟨hp.1, single_mem_stdSimplex ℝ i, fun a b => ?_⟩,
      fun δ hδ => eq_single_of_mulVec_eq_zero h hδ hi (hone i hi)⟩
    rcases eq_or_ne a i with rfl | ha <;> rcases eq_or_ne b a with rfl | hb <;>
      simp +contextual [Pi.single_apply, *]
  · simp only [not_exists] at hex
    have hw : ∀ i, 0 < (V *ᵥ p) i := fun i => (hp.1.2 i).lt_of_ne (Ne.symm (hex i))
    have hZ : 0 < ∑ j, p j / (V *ᵥ p) j := by
      obtain ⟨i, hi⟩ : ∃ i, 0 < p i := by
        by_contra hn
        simp only [not_exists, not_lt] at hn
        linarith [hp.1.1.2, sum_nonpos (s := (Finset.univ : Finset (Fin 4))) fun i _ => hn i]
      exact lt_of_lt_of_le (div_pos hi (hw i))
        (single_le_sum (fun l _ => div_nonneg (hp.1.1.1 l) (hw l).le) (Finset.mem_univ i))
    refine ⟨fun i => p i / (V *ᵥ p) i / ∑ j, p j / (V *ᵥ p) j, ⟨hp.1, ⟨fun i => ?_, ?_⟩, fun a b => ?_⟩,
      fun δ hδ => funext fun i => ?_⟩
    · exact div_nonneg (div_nonneg (hp.1.1.1 i) (hw i).le) hZ.le
    · simp only [← sum_div]; exact div_self hZ.ne'
    · have := hw a; have := hw b
      field_simp
    · have hm : ∀ j, δ j = (δ ⬝ᵥ (V *ᵥ p)) * (p j / (V *ᵥ p) j) := fun j => by
        rw [← mul_div_assoc, eq_div_iff (hw j).ne']
        exact mul_mulVec_of_mem_blowUpGraph hδ j
      have hl : (δ ⬝ᵥ (V *ᵥ p)) * ∑ j, p j / (V *ᵥ p) j = 1 := by
        rw [mul_sum, ← sum_congr rfl fun j _ => hm j]
        exact hδ.2.1.2
      rw [hm i, eq_div_iff hZ.ne', mul_right_comm, hl, one_mul]

/-- A point of the graph lies over an ideal point exactly when its block point is on an edge of
angle zero. -/
theorem blockMap_mem_cuspEdges_iff {z : (Fin 4 → ℝ) × (Fin 4 → ℝ)} (hz : z ∈ blowUpGraph V) :
    blockMap V z ∈ cuspEdges V ↔ z.1 ⬝ᵥ (V *ᵥ z.1) ≤ 0 := by
  constructor
  · rintro ⟨i, j, hij, hV, hk⟩
    have hp : ∀ k, k ≠ i → k ≠ j → z.1 k = 0 := fun k h1 h2 =>
      (blockMap_eq_zero_iff h hz k).1 (hk k h1 h2)
    have hw : ∀ l, (V *ᵥ z.1) l = V l i * z.1 i + V l j * z.1 j := fun l => by
      show ∑ k, V l k * z.1 k = _
      refine (sum_subset (Finset.subset_univ {i, j}) fun k _ hk' => ?_).symm.trans (sum_pair hij)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      rw [hp k hk'.1 hk'.2, mul_zero]
    have h1 := hz.1.2 i
    have h2 := hz.1.2 j
    rw [hw] at h1 h2
    rw [h.symm.apply i j] at h2
    have hoff := (h.off hij).1
    have hii := (h.diag i).2
    have e1 : (V *ᵥ z.1) i = 0 := by
      rw [hw]
      have : V i j * (V i i * z.1 i + V i j * z.1 j) =
          V i i * (V i j * z.1 i + V j j * z.1 j) := by linear_combination -(z.1 j) * hV
      nlinarith
    have e2 : (V *ᵥ z.1) j = 0 := by
      rw [hw, h.symm.apply i j]
      have : V i i * (V i j * z.1 i + V j j * z.1 j) =
          V i j * (V i i * z.1 i + V i j * z.1 j) := by linear_combination (z.1 j) * hV
      rw [← hw i, e1, mul_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (by linarith)
    refine le_of_eq (sum_eq_zero fun l _ => ?_)
    rcases eq_or_ne l i with rfl | hli
    · rw [e1, mul_zero]
    rcases eq_or_ne l j with rfl | hlj
    · rw [e2, mul_zero]
    rw [hp l hli hlj, zero_mul]
  · intro hle
    have hnn : ∀ l ∈ Finset.univ, 0 ≤ z.1 l * (V *ᵥ z.1) l := fun l _ =>
      mul_nonneg (hz.1.1.1 l) (hz.1.2 l)
    have hz0 := (sum_eq_zero_iff_of_nonneg hnn).1 (le_antisymm hle (sum_nonneg hnn))
    obtain ⟨i, hi⟩ : ∃ i, 0 < z.1 i := by
      by_contra hn
      simp only [not_exists, not_lt] at hn
      linarith [hz.1.1.2, sum_nonpos (s := (Finset.univ : Finset (Fin 4))) fun i _ => hn i]
    have hwi : (V *ᵥ z.1) i = 0 := (mul_eq_zero.1 (hz0 i (Finset.mem_univ i))).resolve_left hi.ne'
    obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < z.1 j := by
      by_contra hn
      simp only [not_exists, not_and, not_lt] at hn
      have hzero : ∀ j, j ≠ i → z.1 j = 0 := fun j hj => le_antisymm (hn j hj) (hz.1.1.1 j)
      have : (V *ᵥ z.1) i = V i i * z.1 i := by
        simp only [mulVec, dotProduct]
        exact sum_eq_single i (fun j _ hj => by simp [hzero j hj]) fun hn => absurd (Finset.mem_univ i) hn
      rw [hwi, eq_comm, mul_eq_zero] at this
      rcases this with e | e <;> linarith [(h.diag i).2]
    have hwj : (V *ᵥ z.1) j = 0 := (mul_eq_zero.1 (hz0 j (Finset.mem_univ j))).resolve_left hj.ne'
    obtain ⟨hk, hV⟩ := h.of_mulVec_eq_zero_pair hz.1.1 hji.symm hwi hwj
    exact ⟨i, j, hji.symm, hV, fun k h1 h2 => (blockMap_eq_zero_iff h hz k).2 (hk k h1 h2)⟩

/-- **The truncated tetrahedron without ideal points is the block without the edges of angle
zero**: faces go to faces and truncations to triangles, on which the map is the projection to the
coordinates dual to the other faces. -/
theorem exists_homeomorph_blockSet :
    ∃ e : openPolytope V ≃ₜ (blockSet \ cuspEdges V : Set (Fin 4 → ℝ)),
      ∀ (p : openPolytope V) (i : Fin 4), ((e p).1 i = 0 ↔ p.1 i = 0) ∧
        ((e p).1 i = 2 / 3 ↔ (V *ᵥ p.1) i = 0) ∧
        ((V *ᵥ p.1) i = 0 → ∀ j, j ≠ i → (e p).1 j = p.1 j / (3 * (1 - p.1 i))) := by
  have hcB : ContinuousOn (blockMap V) (blowUpGraph V) := by
    intro z hz
    obtain ⟨h0, hs, hc⟩ := stretch_blowUp_spec h hz
    obtain ⟨-, -, ys, -⟩ := stretch_spec h h0 hs hc
    refine ContinuousAt.continuousWithinAt ?_
    have hq : ContinuousAt (blowUp : (Fin 4 → ℝ) × (Fin 4 → ℝ) → _) z :=
      (by unfold blowUp; fun_prop : Continuous (blowUp : (Fin 4 → ℝ) × (Fin 4 → ℝ) → _)).continuousAt
    have hst : ContinuousAt (stretch (stretchFactor V)) (blowUp z) := by
      refine continuousAt_pi.2 fun i => ?_
      have hR : Continuous fun q : Fin 4 → ℝ => restSum q i := by unfold restSum; fun_prop
      have hX : Continuous fun q : Fin 4 → ℝ => cutValue V q i := by
        simp only [cutValue, mulVec, dotProduct]; fun_prop
      have := restSum_pos h h0 hs (hc i)
      have := le_cutValue h h0 i
      have hk : ContinuousAt (fun q : Fin 4 → ℝ => stretchFactor V q i) (blowUp z) := by
        unfold stretchFactor
        exact ContinuousAt.div (by fun_prop) (by fun_prop) (by linarith)
      exact (continuous_apply i).continuousAt.add
        ((continuousAt_const.max ((continuous_apply i).continuousAt.sub hR.continuousAt)).mul
          (hk.sub continuousAt_const))
    have hy : ContinuousAt (fun w => stretch (stretchFactor V) (blowUp w)) z := hst.comp hq
    exact ((tendsto_finsetSum _ fun j _ => (continuousAt_pi.1 hy j)).inv₀ ys.ne').smul hy
  have := isCompact_iff_compactSpace.1 (isCompact_blowUpGraph (V := V))
  set G := blowUpGraph V with hG
  set Ψ : G ≃ blockSet := (bijOn_blockMap h).equiv (blockMap V) with hΨ
  have hΨc : Continuous Ψ := (continuousOn_iff_continuous_domRestrict.1 hcB).subtype_mk _
  set ΨH : G ≃ₜ blockSet := hΨc.homeoOfEquivCompactToT2
  set S : Set G := (fun z : G => z.1.1) ⁻¹' openPolytope V with hS
  set π : S → openPolytope V := (openPolytope V).restrictPreimage fun z : G => z.1.1 with hπ
  have hπc : Continuous π := (continuous_fst.comp continuous_subtype_val).restrictPreimage
  have hπcl : IsClosedMap π :=
    ((continuous_fst.comp continuous_subtype_val).isClosedMap).restrictPreimage _
  have hπb : Function.Bijective π := by
    refine ⟨fun a b e => ?_, fun p => ?_⟩
    · have e' : a.1.1.1 = b.1.1.1 := congrArg Subtype.val e
      have hu := existsUnique_blowUpGraph h a.2
      refine Subtype.ext (Subtype.ext (Prod.ext e' (hu.unique a.1.2 ?_)))
      have hb : ((b.1.1.1, b.1.1.2) : (Fin 4 → ℝ) × (Fin 4 → ℝ)) ∈ blowUpGraph V := b.1.2
      rw [← e'] at hb
      exact hb
    · obtain ⟨δ, hδ, -⟩ := existsUnique_blowUpGraph h p.2
      exact ⟨⟨⟨(p.1, δ), hδ⟩, p.2⟩, rfl⟩
  set πH : S ≃ₜ openPolytope V :=
    (Equiv.ofBijective π hπb).toHomeomorphOfContinuousClosed hπc hπcl
  have hmem : ∀ z : G, z ∈ S ↔ (ΨH z).1 ∈ blockSet \ cuspEdges V := fun z => by
    show z.1.1 ∈ openPolytope V ↔ blockMap V z.1 ∈ blockSet \ cuspEdges V
    rw [Set.mem_sdiff, blockMap_mem_cuspEdges_iff h z.2, not_le]
    exact ⟨fun hp => ⟨(bijOn_blockMap h).mapsTo z.2, hp.2⟩, fun hp => ⟨z.2.1, hp.2⟩⟩
  let σ : {b : blockSet // b.1 ∈ blockSet \ cuspEdges V} ≃ₜ
      (blockSet \ cuspEdges V : Set (Fin 4 → ℝ)) :=
    { toFun := fun b => ⟨b.1.1, b.2⟩
      invFun := fun b => ⟨⟨b.1, b.2.1⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨πH.symm.trans ((ΨH.subtype hmem).trans σ), fun p i => ?_⟩
  set z := πH.symm p with hz
  have hzp : z.1.1.1 = p.1 := congrArg Subtype.val (πH.apply_symm_apply p)
  have heq : ((πH.symm.trans ((ΨH.subtype hmem).trans σ)) p).1 = blockMap V z.1.1 := rfl
  have hsingle : (V *ᵥ p.1) i = 0 → z.1.1.2 = Pi.single i 1 := fun hi => by
    obtain ⟨δ, -, hu⟩ := existsUnique_blowUpGraph h p.2
    refine eq_single_of_mulVec_eq_zero h z.1.2 (hzp.symm ▸ hi) fun j hji hj => ?_
    rw [hzp] at hj
    obtain ⟨hk, -⟩ := h.of_mulVec_eq_zero_pair p.2.1.1 hji.symm hi hj
    refine p.2.2.ne' (sum_eq_zero fun l _ => ?_)
    rcases eq_or_ne l i with rfl | hli
    · rw [hi, mul_zero]
    rcases eq_or_ne l j with rfl | hlj
    · rw [hj, mul_zero]
    rw [hk l hli hlj, zero_mul]
  rw [heq]
  refine ⟨?_, ?_, fun hi j hji => ?_⟩
  · rw [blockMap_eq_zero_iff h z.1.2, hzp]
  · rw [blockMap_eq_two_thirds_iff h z.1.2, hzp]
    exact ⟨fun e => e.1, fun e => ⟨e, hsingle e⟩⟩
  · rw [blockMap_apply_of_single h z.1.2 hji (hzp.symm ▸ hi) (hsingle hi), hzp]

end UpperHalfSpace.TruncatedTetrahedron

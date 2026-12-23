import Canon.Lemmas.NormalSurface.GluingPieces
import Canon.Published3.NormalSurface.FlatSurface
import Canon.Published3.NormalSurface.ProductBlock
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The blocks between flat normal discs

Flat normal discs are the zero sets of affine functions on the tetrahedron.  The blocks between
disjoint flat discs are given by the signs of these functions, and the product blocks are the
regions between two neighbouring discs of one type.

## Main definitions and results

* `Published3.FlatBlock.isBlock_wall_iff`: the blocks.
* `Published3.FlatBlock.IsStack c`: disjoint flat discs, numbered in their order.
* `Published3.FlatBlock.exists_isStack`: disjoint flat discs can be numbered in their order.
* `Published3.FlatBlock.IsStack.productBlockEquiv`: the product blocks and their numbers.
-/

namespace Published3.FlatBlock

open NormalSurface NormalSurfaces Set

/-! ### Affine functions on the tetrahedron -/

/-- The value at a point of a segment. -/
theorem affineValue_eq (c : Fin 4 → ℝ) {y z w : stdSimplex ℝ (Fin 4)} {s t : ℝ}
    (h : s • (y : Fin 4 → ℝ) + t • (z : Fin 4 → ℝ) = w) :
    affineValue c w = s * affineValue c y + t * affineValue c z := by
  have h' : ∀ i, w i = s * y i + t * z i := fun i => (congrFun h i).symm
  simp only [affineValue, h', Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A subset of the tetrahedron is connected if it contains the segments between its points. -/
theorem isPreconnected_of_segment {R : Set (stdSimplex ℝ (Fin 4))}
    (h : ∀ y ∈ R, ∀ z ∈ R, ∀ (w : stdSimplex ℝ (Fin 4)) (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      s • (y : Fin 4 → ℝ) + t • (z : Fin 4 → ℝ) = w → w ∈ R) : IsPreconnected R := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  refine Convex.isPreconnected ?_
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ s t hs ht hst
  exact ⟨⟨_, convex_stdSimplex ℝ (Fin 4) y.2 z.2 hs ht hst⟩, h y hy z hz _ s t hs ht hst rfl, rfl⟩

/-- On a connected set where it has no zero, an affine function has one sign. -/
theorem mul_pos_of_isPreconnected {R : Set (stdSimplex ℝ (Fin 4))} (hR : IsPreconnected R)
    {c : Fin 4 → ℝ} (h0 : ∀ y ∈ R, affineValue c y ≠ 0) {y z : stdSimplex ℝ (Fin 4)} (hy : y ∈ R)
    (hz : z ∈ R) : 0 < affineValue c y * affineValue c z := by
  have hI := hR.image (affineValue c) (continuous_affineValue c).continuousOn
  rcases lt_or_gt_of_ne (h0 y hy) with h1 | h1 <;> rcases lt_or_gt_of_ne (h0 z hz) with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · obtain ⟨w, hw, e⟩ := hI.Icc_subset (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      ⟨h1.le, h2.le⟩
    exact absurd e (h0 w hw)
  · obtain ⟨w, hw, e⟩ := hI.Icc_subset (mem_image_of_mem _ hz) (mem_image_of_mem _ hy)
      ⟨h2.le, h1.le⟩
    exact absurd e (h0 w hw)
  · exact mul_pos h1 h2

/-! ### The blocks of a union of flat discs -/

section Block

variable {ι : Type*} (c : ι → Fin 4 → ℝ)

/-- The union of the flat discs on which the affine functions `c p` vanish. -/
def wall : Set (stdSimplex ℝ (Fin 4)) :=
  {y | ∃ p, affineValue (c p) y = 0}

/-- The points on the same sides of the flat discs as `y`, or on the discs. -/
def cell (y : stdSimplex ℝ (Fin 4)) : Set (stdSimplex ℝ (Fin 4)) :=
  {z | ∀ p, 0 ≤ affineValue (c p) z * affineValue (c p) y}

variable {c} {y : stdSimplex ℝ (Fin 4)}

/-- The component of a point in the complement of flat discs. -/
theorem connectedComponentIn_eq (hy : y ∉ wall c) : connectedComponentIn (wall c)ᶜ y =
    {z | ∀ p, 0 < affineValue (c p) z * affineValue (c p) y} := by
  have hy' : ∀ p, affineValue (c p) y ≠ 0 := fun p e => hy ⟨p, e⟩
  refine Subset.antisymm (fun z hz p => ?_) (IsPreconnected.subset_connectedComponentIn
    (isPreconnected_of_segment fun z hz z' hz' w s t hs ht hst h p => ?_) (fun p => ?_)
      fun z hz h => ?_)
  · have h0 : ∀ w ∈ connectedComponentIn (wall c)ᶜ y, w ∉ wall c := fun w hw =>
      connectedComponentIn_subset _ _ hw
    exact mul_pos_of_isPreconnected isPreconnected_connectedComponentIn
      (fun w hw e => h0 w hw ⟨p, e⟩) hz (mem_connectedComponentIn hy)
  · rw [affineValue_eq _ h, add_mul, mul_assoc, mul_assoc]
    rcases hs.eq_or_lt with rfl | hs
    · obtain rfl : t = 1 := by linarith
      simpa using hz' p
    · exact add_pos_of_pos_of_nonneg (mul_pos hs (hz p)) (mul_nonneg ht (hz' p).le)
  · exact mul_self_pos.2 (hy' p)
  · obtain ⟨p, e⟩ := h
    have := hz p
    rw [e, zero_mul] at this
    exact this.false

/-- The closure of this component. -/
theorem closure_eq (hy : y ∉ wall c) : closure (connectedComponentIn (wall c)ᶜ y) = cell c y := by
  rw [connectedComponentIn_eq hy]
  refine (closure_minimal (t := cell c y) (fun z hz p => (hz p).le) ?_).antisymm fun z hz => ?_
  · rw [cell, ofPred_forall]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const ((continuous_affineValue _).mul continuous_const)
  · rw [closure_subtype]
    refine closure_mono ?_ (segment_subset_closure_openSegment
      (left_mem_segment ℝ (z : Fin 4 → ℝ) (y : Fin 4 → ℝ)))
    rintro _ ⟨s, t, hs, ht, hst, rfl⟩
    refine ⟨⟨_, convex_stdSimplex ℝ (Fin 4) z.2 y.2 hs.le ht.le hst⟩, fun p => ?_, rfl⟩
    rw [affineValue_eq _ rfl, add_mul, mul_assoc, mul_assoc]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs.le (hz p))
      (mul_pos ht (mul_self_pos.2 fun e => hy ⟨p, e⟩))

/-- The blocks of the tetrahedron cut along flat discs. -/
theorem isBlock_wall_iff {B : Set (stdSimplex ℝ (Fin 4))} :
    IsBlock (wall c) B ↔ ∃ y ∉ wall c, B = cell c y :=
  exists_congr fun y => and_congr_right fun hy => by rw [closure_eq hy]

end Block

/-! ### Discs and edges -/

section Edge

variable {c : Fin 4 → ℝ}

/-- An affine function with different signs at two corners has a zero between them.  There the
value of another affine function is a mean of its values at the corners. -/
theorem exists_edgePoint {a b : Fin 4} (ha : c a < 0) (hb : 0 < c b) :
    ∃ y, affineValue c y = 0 ∧
      ∀ c' : Fin 4 → ℝ, affineValue c' y * (c b - c a) = c b * c' a - c a * c' b := by
  have hd : 0 < c b - c a := by linarith
  have hval (c' : Fin 4 → ℝ) : affineValue c' (edgePoint a b (c b / (c b - c a))
      (div_pos hb hd).le ((div_le_one hd).2 (by linarith))) * (c b - c a) =
        c b * c' a - c a * c' b := by
    rw [affineValue_edgePoint]
    field_simp
    ring
  refine ⟨_, ?_, hval⟩
  have h := hval c
  rw [mul_comm (c b), sub_self] at h
  exact (mul_eq_zero.1 h).resolve_right hd.ne'

/-- The type of a normal disc is unique. -/
theorem eq_of_isDiscSeparating {k l : Fin 7} {D : Set (stdSimplex ℝ (Fin 4))}
    (hk : IsDiscSeparating (discSide k) D) (hl : IsDiscSeparating (discSide l) D) : k = l :=
  (by decide : ∀ k l : Fin 7, (∀ a b, a ≠ b → ((a ∈ discSide k ↔ b ∉ discSide k) ↔
    (a ∈ discSide l ↔ b ∉ discSide l))) → k = l) k l fun _ _ hab =>
      (hk.inter_edgeOf_nonempty_iff hab).symm.trans (hl.inter_edgeOf_nonempty_iff hab)

/-- A flat disc is connected. -/
theorem isPreconnected_disc (c : Fin 4 → ℝ) : IsPreconnected {y | affineValue c y = 0} :=
  isPreconnected_of_segment fun y hy z hz w s t _ _ _ h => by
    rw [mem_ofPred_eq] at *
    rw [affineValue_eq c h, hy, hz]
    simp

end Edge

/-! ### Stacks of flat discs -/

/-- Disjoint flat discs of the seven types, `x k` of the type `k`.  The affine function `c ⟨k, j⟩`
vanishes on the disc number `j` of the type `k`, and the discs of each type are numbered away from
the corners `discSide k`. -/
structure IsStack {x : Fin 7 → ℕ} (c : (Σ k : Fin 7, Fin (x k)) → Fin 4 → ℝ) : Prop where
  /-- The functions are negative at the corners on the marked side. -/
  neg (p) : ∀ i ∈ discSide p.1, c p i < 0
  /-- The functions are positive at the other corners. -/
  pos (p) : ∀ i ∉ discSide p.1, 0 < c p i
  /-- The discs are disjoint. -/
  eq_of_zero {p q y} : affineValue (c p) y = 0 → affineValue (c q) y = 0 → p = q
  /-- The discs of a type are numbered in their order. -/
  pos_of_lt {k} {i j : Fin (x k)} : i < j → ∀ {y}, affineValue (c ⟨k, j⟩) y = 0 →
    0 < affineValue (c ⟨k, i⟩) y

/-- The region between two neighbouring discs of the type `k`, with these discs. -/
def region {x : Fin 7 → ℕ} (c : (Σ k : Fin 7, Fin (x k)) → Fin 4 → ℝ)
    (q : Σ k, Fin (x k - 1)) : Set (stdSimplex ℝ (Fin 4)) :=
  {y | 0 ≤ affineValue (c ⟨q.1, q.2, by omega⟩) y ∧
    affineValue (c ⟨q.1, q.2 + 1, by omega⟩) y ≤ 0}

namespace IsStack

variable {x : Fin 7 → ℕ} {c : (Σ k : Fin 7, Fin (x k)) → Fin 4 → ℝ} (h : IsStack c)

include h

/-- On a disc the functions of the later discs of the type are negative. -/
theorem neg_of_lt {k : Fin 7} {i j : Fin (x k)} (hij : i < j) {y : stdSimplex ℝ (Fin 4)}
    (hy : affineValue (c ⟨k, i⟩) y = 0) : affineValue (c ⟨k, j⟩) y < 0 := by
  obtain ⟨a, ha, b, hb⟩ : ∃ a ∈ discSide k, ∃ b, b ∉ discSide k :=
    (by decide : ∀ k, ∃ a ∈ discSide k, ∃ b, b ∉ discSide k) k
  obtain ⟨z, hz, hz'⟩ := exists_edgePoint (h.neg ⟨k, i⟩ a ha) (h.pos ⟨k, i⟩ b hb)
  obtain ⟨w, hw, hw'⟩ := exists_edgePoint (h.neg ⟨k, j⟩ a ha) (h.pos ⟨k, j⟩ b hb)
  have h1 := mul_pos (h.pos_of_lt hij hw)
    (sub_pos.2 ((h.neg ⟨k, j⟩ a ha).trans (h.pos ⟨k, j⟩ b hb)))
  have h2 : affineValue (c ⟨k, j⟩) z < 0 := by
    refine neg_of_mul_neg_left ?_
      (sub_pos.2 ((h.neg ⟨k, i⟩ a ha).trans (h.pos ⟨k, i⟩ b hb))).le
    rw [hw'] at h1
    rw [hz']
    linarith
  refine neg_of_mul_pos_left (mul_pos_of_isPreconnected (isPreconnected_disc _)
    (fun v hv e => hij.ne ?_) hy hz) h2.le
  simpa using h.eq_of_zero hv e

/-- A disc that meets the region between two neighbouring discs of one type is one of these. -/
theorem eq_or_eq {q : Σ k, Fin (x k - 1)} {p : Σ k : Fin 7, Fin (x k)}
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∈ region c q) (hp : affineValue (c p) y = 0) :
    p = ⟨q.1, q.2, by omega⟩ ∨ p = ⟨q.1, q.2 + 1, by omega⟩ := by
  obtain ⟨k, j⟩ := q
  by_contra hne
  rw [not_or] at hne
  set lo : Σ k : Fin 7, Fin (x k) := ⟨k, j, by omega⟩
  set hi : Σ k : Fin 7, Fin (x k) := ⟨k, j + 1, by omega⟩
  have h1 : 0 < affineValue (c lo) y :=
    lt_of_le_of_ne hy.1 fun e => hne.1 (h.eq_of_zero hp e.symm)
  have h2 : affineValue (c hi) y < 0 :=
    lt_of_le_of_ne hy.2 fun e => hne.2 (h.eq_of_zero hp e)
  obtain ⟨l, i⟩ := p
  by_cases hlk : l = k
  · subst hlk
    rcases lt_trichotomy i ⟨j, by omega⟩ with hi' | hi' | hi'
    · exact (h.neg_of_lt hi' hp).not_gt h1
    · exact hne.1 (by rw [hi'])
    · rcases lt_trichotomy i ⟨j + 1, by omega⟩ with hi'' | hi'' | hi''
      · rw [Fin.lt_def] at hi' hi''
        simp only at hi' hi''
        omega
      · exact hne.2 (by rw [hi''])
      · exact (h.pos_of_lt hi'' hp).not_gt h2
  · -- the disc would separate neither the corners below the region nor those above it
    have hlo : ∀ z, affineValue (c ⟨l, i⟩) z = 0 → 0 < affineValue (c lo) z := fun z hz =>
      pos_of_mul_pos_left (mul_pos_of_isPreconnected (isPreconnected_disc _)
        (fun v hv e => hne.1 (h.eq_of_zero hv e)) hz hp) h1.le
    have hhi : ∀ z, affineValue (c ⟨l, i⟩) z = 0 → affineValue (c hi) z < 0 := fun z hz =>
      neg_of_mul_pos_left (mul_pos_of_isPreconnected (isPreconnected_disc _)
        (fun v hv e => hne.2 (h.eq_of_zero hv e)) hz hp) h2.le
    have key : ∀ a b, (a ∈ discSide k ↔ b ∈ discSide k) → 0 < c ⟨l, i⟩ a * c ⟨l, i⟩ b := by
      intro a b hab
      rw [← affineValue_cornerPoint (c ⟨l, i⟩) a, ← affineValue_cornerPoint (c ⟨l, i⟩) b]
      by_cases ha : a ∈ discSide k
      · refine mul_pos_of_isPreconnected (R := {z | affineValue (c lo) z ≤ 0})
          (isPreconnected_of_segment fun z hz z' hz' w s t hs ht _ e => ?_)
          (fun z hz e => (hlo z e).not_ge hz) ?_ ?_
        · rw [mem_ofPred_eq] at *
          rw [affineValue_eq _ e]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hz)
            (mul_nonpos_of_nonneg_of_nonpos ht hz')
        · exact (affineValue_cornerPoint _ a).trans_le (h.neg lo a ha).le
        · exact (affineValue_cornerPoint _ b).trans_le (h.neg lo b (hab.1 ha)).le
      · refine mul_pos_of_isPreconnected (R := {z | 0 ≤ affineValue (c hi) z})
          (isPreconnected_of_segment fun z hz z' hz' w s t hs ht _ e => ?_)
          (fun z hz e => (hhi z e).not_ge hz) ?_ ?_
        · rw [mem_ofPred_eq] at *
          rw [affineValue_eq _ e]
          exact add_nonneg (mul_nonneg hs hz) (mul_nonneg ht hz')
        · exact (h.pos hi a ha).le.trans_eq (affineValue_cornerPoint _ a).symm
        · exact (h.pos hi b fun hb => ha (hab.2 hb)).le.trans_eq (affineValue_cornerPoint _ b).symm
    refine hlk ((by decide : ∀ k l : Fin 7, (∀ a b, (a ∈ discSide k ↔ b ∈ discSide k) →
      (a ∈ discSide l ↔ b ∈ discSide l)) → l = k) k l fun a b hab => ?_)
    have hab' := key a b hab
    constructor
    · intro ha
      by_contra hb
      exact hab'.not_gt (mul_neg_of_neg_of_pos (h.neg ⟨l, i⟩ a ha) (h.pos ⟨l, i⟩ b hb))
    · intro hb
      by_contra ha
      exact hab'.not_gt (mul_neg_of_pos_of_neg (h.pos ⟨l, i⟩ a ha) (h.neg ⟨l, i⟩ b hb))

omit h in
/-- The region is connected. -/
theorem isPreconnected_region (q : Σ k, Fin (x k - 1)) : IsPreconnected (region c q) :=
  isPreconnected_of_segment fun y hy z hz w s t hs ht _ e => by
    rw [region, mem_ofPred_eq, affineValue_eq _ e, affineValue_eq _ e]
    exact ⟨add_nonneg (mul_nonneg hs hy.1) (mul_nonneg ht hz.1),
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs hy.2)
        (mul_nonpos_of_nonneg_of_nonpos ht hz.2)⟩

/-- A point between two neighbouring discs lies on no disc, and its block is their region. -/
theorem cell_eq {q : Σ k, Fin (x k - 1)} {y : stdSimplex ℝ (Fin 4)}
    (h1 : 0 < affineValue (c ⟨q.1, q.2, by omega⟩) y)
    (h2 : affineValue (c ⟨q.1, q.2 + 1, by omega⟩) y < 0) :
    y ∉ wall c ∧ cell c y = region c q := by
  have hy : y ∈ region c q := ⟨h1.le, h2.le⟩
  refine ⟨?_, Subset.antisymm (fun z hz => ⟨?_, ?_⟩) fun z hz p => ?_⟩
  · rintro ⟨p, e⟩
    obtain rfl | rfl := h.eq_or_eq hy e
    exacts [h1.ne' e, h2.ne e]
  · exact nonneg_of_mul_nonneg_left (hz _) h1
  · exact nonpos_of_mul_nonneg_left (hz _) h2
  · by_cases hp : p = ⟨q.1, q.2, by omega⟩
    · subst hp
      exact mul_nonneg hz.1 h1.le
    by_cases hp' : p = ⟨q.1, q.2 + 1, by omega⟩
    · subst hp'
      exact mul_nonneg_of_nonpos_of_nonpos hz.2 h2.le
    exact (mul_pos_of_isPreconnected (isPreconnected_region q)
      (fun v hv e => (h.eq_or_eq hv e).elim hp hp') hz hy).le

/-- A disc has a point. -/
theorem exists_mem (p : Σ k : Fin 7, Fin (x k)) : ∃ y, affineValue (c p) y = 0 := by
  obtain ⟨a, ha, b, hb⟩ : ∃ a ∈ discSide p.1, ∃ b, b ∉ discSide p.1 :=
    (by decide : ∀ k, ∃ a ∈ discSide k, ∃ b, b ∉ discSide k) p.1
  obtain ⟨y, hy, -⟩ := exists_edgePoint (h.neg p a ha) (h.pos p b hb)
  exact ⟨y, hy⟩

/-- The first disc of a region is in it. -/
theorem mem_region_lower {q : Σ k, Fin (x k - 1)} {y : stdSimplex ℝ (Fin 4)}
    (hy : affineValue (c ⟨q.1, q.2, by omega⟩) y = 0) : y ∈ region c q :=
  ⟨hy.ge, (h.neg_of_lt (Fin.lt_def.2 (Nat.lt_succ_self _)) hy).le⟩

/-- The second disc of a region is in it. -/
theorem mem_region_upper {q : Σ k, Fin (x k - 1)} {y : stdSimplex ℝ (Fin 4)}
    (hy : affineValue (c ⟨q.1, q.2 + 1, by omega⟩) y = 0) : y ∈ region c q :=
  ⟨(h.pos_of_lt (Fin.lt_def.2 (Nat.lt_succ_self _)) hy).le, hy.le⟩

/-- The discs are normal discs of their types. -/
theorem isDiscSeparating (p : Σ k : Fin 7, Fin (x k)) :
    IsDiscSeparating (discSide p.1) {y | affineValue (c p) y = 0} :=
  ⟨Homeomorph.refl _, c p, fun _ _ => Iff.rfl, h.neg p, h.pos p, (image_id _).symm⟩

/-- The region between two neighbouring discs of one type is a product block. -/
theorem isProductBlock_region (q : Σ k, Fin (x k - 1)) : IsProductBlock (wall c) (region c q) := by
  obtain ⟨z, hz⟩ := h.exists_mem ⟨q.1, q.2, by omega⟩
  obtain ⟨w, hw⟩ := h.exists_mem ⟨q.1, q.2 + 1, by omega⟩
  have hlt : (⟨q.2, by omega⟩ : Fin (x q.1)) < ⟨q.2 + 1, by omega⟩ :=
    Fin.lt_def.2 (Nat.lt_succ_self _)
  let y : stdSimplex ℝ (Fin 4) := ⟨_, convex_stdSimplex ℝ (Fin 4) z.2 w.2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)⟩
  have hy := h.cell_eq (q := q) (y := y)
    (by rw [affineValue_eq _ rfl, hz]; linarith [h.pos_of_lt hlt hw])
    (by rw [affineValue_eq _ rfl, hw]; linarith [h.neg_of_lt hlt hz])
  refine ⟨isBlock_wall_iff.2 ⟨y, hy.1, hy.2.symm⟩, q.1, _, _,
    h.isDiscSeparating ⟨q.1, q.2, by omega⟩, h.isDiscSeparating ⟨q.1, q.2 + 1, by omega⟩,
      disjoint_left.2 fun v hv hv' => ?_, ?_⟩
  · simpa using h.eq_of_zero hv hv'
  · ext v
    constructor
    · rintro ⟨hv, p, e⟩
      obtain rfl | rfl := h.eq_or_eq hv e
      exacts [Or.inl e, Or.inr e]
    · rintro (e | e)
      exacts [⟨h.mem_region_lower e, _, e⟩, ⟨h.mem_region_upper e, _, e⟩]

/-- Different pairs of neighbouring discs have different regions. -/
theorem region_injective : Function.Injective (region c) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ e
  obtain ⟨z, hz⟩ := h.exists_mem ⟨k, i, by omega⟩
  obtain ⟨w, hw⟩ := h.exists_mem ⟨k, i + 1, by omega⟩
  have h1 := h.eq_or_eq (e.subset (h.mem_region_lower (q := ⟨k, i⟩) hz)) hz
  have h2 := h.eq_or_eq (e.subset (h.mem_region_upper (q := ⟨k, i⟩) hw)) hw
  obtain rfl : k = l := h1.elim (congrArg Sigma.fst) (congrArg Sigma.fst)
  simp only [Sigma.mk.injEq, heq_eq_eq, Fin.mk.injEq, true_and] at h1 h2
  exact congrArg _ (Fin.ext (by omega))

/-- A block that contains two discs of one type is the region between neighbouring discs. -/
theorem exists_eq_region_of_lt {k : Fin 7} {i j : Fin (x k)} (hij : i < j)
    {y : stdSimplex ℝ (Fin 4)} (hy : y ∉ wall c)
    (hi : ∀ z, affineValue (c ⟨k, i⟩) z = 0 → z ∈ cell c y)
    (hj : ∀ z, affineValue (c ⟨k, j⟩) z = 0 → z ∈ cell c y) : ∃ q, cell c y = region c q := by
  obtain ⟨z, hz⟩ := h.exists_mem ⟨k, i⟩
  obtain ⟨w, hw⟩ := h.exists_mem ⟨k, j⟩
  have hy' : ∀ p, affineValue (c p) y ≠ 0 := fun p e => hy ⟨p, e⟩
  have hlt : ∀ {r}, i < r → affineValue (c ⟨k, r⟩) y < 0 := fun {r} hr =>
    lt_of_le_of_ne (nonpos_of_mul_nonneg_right (hi z hz ⟨k, r⟩) (h.neg_of_lt hr hz)) (hy' _)
  have hgt : ∀ {r}, r < j → 0 < affineValue (c ⟨k, r⟩) y := fun {r} hr =>
    lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hj w hw ⟨k, r⟩) (h.pos_of_lt hr hw)) (hy' _).symm
  have hj' : j.val = i + 1 := by
    by_contra hne
    rw [Fin.lt_def] at hij
    let r : Fin (x k) := ⟨i + 1, by omega⟩
    exact (hlt (r := r) (Fin.lt_def.2 (Nat.lt_succ_self _))).not_gt
      (hgt (Fin.lt_def.2 (show i.val + 1 < j by omega)))
  obtain ⟨j, hjx⟩ := j
  obtain rfl : j = i + 1 := hj'
  exact ⟨⟨k, i, by omega⟩, (h.cell_eq (q := ⟨k, i, by omega⟩) (hgt hij) (hlt hij)).2⟩

/-- A connected set in the union of the discs is in one of them. -/
theorem exists_subset_disc {D : Set (stdSimplex ℝ (Fin 4))} (hD : IsPreconnected D)
    (hne : D.Nonempty) (hw : D ⊆ wall c) : ∃ p, ∀ y ∈ D, affineValue (c p) y = 0 := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨p, hp⟩ := hw hz
  refine ⟨p, fun w hw' => ?_⟩
  by_contra hne
  have hcl : ∀ p, IsClosed {y | affineValue (c p) y = 0} := fun p =>
    isClosed_eq (continuous_affineValue _) continuous_const
  have hcov : ∀ y ∈ D, affineValue (c p) y ≠ 0 →
      y ∈ ⋃ r : {r // r ≠ p}, {y | affineValue (c r) y = 0} := fun y hy hyp => by
    obtain ⟨r, hr⟩ := hw hy
    exact mem_iUnion.2 ⟨⟨r, fun e => hyp (e ▸ hr)⟩, hr⟩
  obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 hD _ _ (hcl p)
    (isClosed_iUnion_of_finite fun r : {r // r ≠ p} => hcl r)
    (fun y hy => or_iff_not_imp_left.2 (hcov y hy)) ⟨z, hz, hp⟩ ⟨w, hw', hcov w hw' hne⟩
  obtain ⟨r, hr⟩ := mem_iUnion.1 hv'
  exact r.2 (h.eq_of_zero hr hv)

/-- Every product block is the region between two neighbouring discs of one type. -/
theorem exists_eq_region {B : Set (stdSimplex ℝ (Fin 4))} (hB : IsProductBlock (wall c) B) :
    ∃ q, B = region c q := by
  obtain ⟨hb, k, D, D', hD, hD', hdis, e⟩ := hB
  obtain ⟨y, hy, rfl⟩ := isBlock_wall_iff.1 hb
  have hconn : ∀ {D}, IsDiscSeparating (discSide k) D →
      IsPreconnected D ∧ D.Nonempty ∧ IsClosed D := by
    intro D hD
    have hn := hD.isNormalDisc ((by decide : ∀ k, (discSide k).Nonempty) k)
      ((by decide : ∀ k, discSide k ≠ Finset.univ) k)
    obtain ⟨φ, c', -, -, -, rfl⟩ := hD
    exact ⟨(isPreconnected_disc c').image φ φ.continuous.continuousOn, hn.nonempty, hn.isClosed⟩
  -- a disc that meets the block is in the block
  have hsub : ∀ {p z}, z ∈ cell c y → affineValue (c p) z = 0 →
      ∀ w, affineValue (c p) w = 0 → w ∈ cell c y := by
    intro p z hz hp w hw r
    by_cases hr : r = p
    · rw [hr, hw, zero_mul]
    · have h1 := mul_pos_of_isPreconnected (isPreconnected_disc (c p)) (c := c r)
        (fun v hv e => hr (h.eq_of_zero e hv)) hw hp
      have h2 := mul_nonneg h1.le (hz r)
      have h3 : 0 < affineValue (c r) z ^ 2 := sq_pos_of_ne_zero fun e => by simp [e] at h1
      exact nonneg_of_mul_nonneg_left (h2.trans_eq (by ring) :
        0 ≤ affineValue (c r) w * affineValue (c r) y * affineValue (c r) z ^ 2) h3
  have key : ∀ {D D'}, IsDiscSeparating (discSide k) D → IsDiscSeparating (discSide k) D' →
      Disjoint D D' → cell c y ∩ wall c = D ∪ D' → ∃ i : Fin (x k),
        (∀ z, affineValue (c ⟨k, i⟩) z = 0 → z ∈ cell c y) ∧
          D = {z | affineValue (c ⟨k, i⟩) z = 0} := by
    intro D D' hD hD' hdis e
    obtain ⟨hc, ⟨z, hz⟩, hcl⟩ := hconn hD
    obtain ⟨hc', hne', hcl'⟩ := hconn hD'
    obtain ⟨p, hp⟩ := h.exists_subset_disc hc ⟨z, hz⟩ fun w hw => (e.superset (Or.inl hw)).2
    have hin := hsub (e.superset (Or.inl hz)).1 (hp z hz)
    have hDp : D = {z | affineValue (c p) z = 0} := by
      refine Subset.antisymm hp fun w hw => ?_
      by_contra hwD
      obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 (isPreconnected_disc (c p)) D D' hcl
        hcl' (fun v hv => e.subset ⟨hin v hv, p, hv⟩) ⟨z, hp z hz, hz⟩
        ⟨w, hw, (e.subset ⟨hin w hw, p, hw⟩).resolve_left hwD⟩
      exact disjoint_left.1 hdis hv hv'
    obtain ⟨l, i⟩ := p
    obtain rfl : l = k := eq_of_isDiscSeparating (h.isDiscSeparating ⟨l, i⟩) (hDp ▸ hD)
    exact ⟨i, hin, hDp⟩
  obtain ⟨i, hi, rfl⟩ := key hD hD' hdis e
  obtain ⟨j, hj, rfl⟩ := key hD' hD hdis.symm (e.trans (union_comm _ _))
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact h.exists_eq_region_of_lt hij hy hi hj
  · obtain ⟨z, hz⟩ := h.exists_mem ⟨k, i⟩
    exact (disjoint_left.1 hdis hz hz).elim
  · exact h.exists_eq_region_of_lt hij hy hj hi

/-- **The product blocks** are numbered by the type of their discs and the number of the first of
the two discs. -/
noncomputable def productBlockEquiv : (Σ k, Fin (x k - 1)) ≃ {B // IsProductBlock (wall c) B} :=
  Equiv.ofBijective (fun q => ⟨region c q, h.isProductBlock_region q⟩)
    ⟨fun _ _ e => h.region_injective (congrArg Subtype.val e), fun B =>
      (h.exists_eq_region B.2).imp fun _ e => Subtype.ext e.symm⟩

end IsStack

/-- Disjoint flat normal discs can be numbered in their order. -/
theorem exists_isStack {x : Fin 7 → ℕ} {D : (Σ k : Fin 7, Fin (x k)) → Set (stdSimplex ℝ (Fin 4))}
    (hD : ∀ p, IsFlatNormalDisc (discSide p.1) (D p))
    (hdis : Pairwise fun p q => Disjoint (D p) (D q)) :
    ∃ c : (Σ k : Fin 7, Fin (x k)) → Fin 4 → ℝ, IsStack c ∧ wall c = ⋃ p, D p := by
  choose c hneg hpos hDc using hD
  have heq : ∀ {p q y}, affineValue (c p) y = 0 → affineValue (c q) y = 0 → p = q :=
    fun {p q y} hp hq => by
      by_contra hne
      exact disjoint_left.1 (hdis hne) ((hDc p).superset hp) ((hDc q).superset hq)
  choose a ha b hb using (by decide : ∀ k, ∃ a ∈ discSide k, ∃ b, b ∉ discSide k)
  -- the place of a disc on the edge from `a k` to `b k`
  let f (k : Fin 7) (j : Fin (x k)) : ℝ :=
    -c ⟨k, j⟩ (a k) / (c ⟨k, j⟩ (b k) - c ⟨k, j⟩ (a k))
  let σ (k : Fin 7) : Equiv.Perm (Fin (x k)) := Tuple.sort (f k)
  refine ⟨fun p => c ⟨p.1, σ p.1 p.2⟩, ⟨fun p => hneg ⟨p.1, σ p.1 p.2⟩,
    fun p => hpos ⟨p.1, σ p.1 p.2⟩, fun {p q y} hp hq => ?_, fun {k i j} hij y hy => ?_⟩, ?_⟩
  · obtain ⟨k, i⟩ := p
    obtain ⟨l, j⟩ := q
    have h := heq hp hq
    obtain rfl : k = l := congrArg Sigma.fst h
    simpa using h
  · have h1 := hneg ⟨k, σ k i⟩ (a k) (ha k)
    have h2 := hpos ⟨k, σ k i⟩ (b k) (hb k)
    have h3 := hneg ⟨k, σ k j⟩ (a k) (ha k)
    have h4 := hpos ⟨k, σ k j⟩ (b k) (hb k)
    obtain ⟨z, hz, hz'⟩ := exists_edgePoint h3 h4
    have hne : affineValue (c ⟨k, σ k i⟩) z ≠ 0 := fun e => hij.ne (by simpa using heq e hz)
    have hle : f k (σ k i) ≤ f k (σ k j) := Tuple.monotone_sort (f k) hij.le
    rw [div_le_div_iff₀ (by linarith) (by linarith)] at hle
    have hz0 : 0 ≤ affineValue (c ⟨k, σ k i⟩) z := by
      refine nonneg_of_mul_nonneg_left ?_ (show 0 < c ⟨k, σ k j⟩ (b k) - c ⟨k, σ k j⟩ (a k) by
        linarith)
      rw [hz']
      linarith
    exact pos_of_mul_pos_left (mul_pos_of_isPreconnected (isPreconnected_disc _)
      (fun v hv e => hij.ne (by simpa using heq e hv)) hy hz) hz0
  · ext y
    simp only [wall, mem_ofPred_eq, mem_iUnion, hDc, Sigma.exists]
    exact exists_congr fun k =>
      ⟨fun ⟨j, h⟩ => ⟨_, h⟩, fun ⟨j, h⟩ => ⟨(σ k).symm j, by simpa using h⟩⟩

end Published3.FlatBlock

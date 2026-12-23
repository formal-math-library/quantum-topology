import Canon.Cluster.MTriangulationQuiver
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.LayerMinors
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Steps

/-!
# The values of a triangle along the run of the involution

A lower triangular matrix `M` of determinant one, the standard frame and the opposite one scaled
to determinant one are three frames whose minors are the values at the start of the run.  At the
heights `ℓ` the inner vertices of the row `p` carry the layer minors at the height `ℓ p`; along
each row, with its ends, the monomials of `Involution.rowValue` in these values are the minors of
that layer, so the octahedron relation is the exchange relation at a row that is a local minimum.

## Main definitions

* `GarsideBaxter.DonaldsonThomas.Involution.unitFrames`: the three frames.
* `GarsideBaxter.DonaldsonThomas.Involution.layerValue`: the values at given heights.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.prod_layerValue_rowValue`: monomials along a row.
* `GarsideBaxter.DonaldsonThomas.Involution.layerValue_exchange`: the exchange relation.
-/

open Matrix Cluster FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {K : Type*} [Field K] {m : ℕ}

/-- The standard frame, the opposite one with its last vector scaled by the sign that makes the
determinant one, and `M`. -/
def unitFrames (M : Matrix (Fin m) (Fin m) K) : Fin 3 → Matrix (Fin m) (Fin m) K :=
  ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *
    diagonal fun r : Fin m => if (r : ℕ) + 1 = m then (-1) ^ m.choose 2 else 1, M]

/-- The minors of the three frames are those of the normal form, up to the sign at the corner of
the opposite frame. -/
theorem frameMinor_unitFrames (M : Matrix (Fin m) (Fin m) K) {a b c : ℕ} (h : a + b + c = m) :
    frameMinor (unitFrames M) a b c = (if b = m ∧ 0 < m then (-1) ^ m.choose 2 else 1) *
      frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] a b c := by
  simp only [frameMinor, unitFrames, cons_val_zero, cons_val_one, cons_val_two, head_cons,
    tail_cons]
  rw [rowsDet_prefixCols_mul _ _ (blockTriangular_diagonal _) b _ _ (by simp; omega)]
  congr 1
  simp only [diagProd, diagonal_apply_eq]
  by_cases hb : b = m ∧ 0 < m
  · rw [if_pos hb, Finset.prod_eq_single (⟨m - 1, by omega⟩ : Fin m)]
    · rw [if_pos (show m - 1 < b by omega), if_pos (show m - 1 + 1 = m by omega)]
    · intro r _ hr
      have : (r : ℕ) ≠ m - 1 := fun e => hr (Fin.ext e)
      simp [show (r : ℕ) + 1 ≠ m by omega]
    · simp
  · rw [if_neg hb]
    refine Finset.prod_eq_one fun r _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨by omega, by omega⟩ hb
    · rfl
    · rfl

/-- Away from the corner of the opposite frame the minors are those of the normal form. -/
theorem frameMinor_unitFrames_of_lt (M : Matrix (Fin m) (Fin m) K) {a b c : ℕ}
    (h : a + b + c = m) (hb : b < m) :
    frameMinor (unitFrames M) a b c =
      frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] a b c := by
  rw [frameMinor_unitFrames M h, if_neg (by omega), one_mul]

variable {M : Matrix (Fin m) (Fin m) K}

/-- At the corner of `M` the minor is its determinant. -/
theorem frameMinor_unitFrames_third (hdet : M.det = 1) : frameMinor (unitFrames M) 0 0 m = 1 := by
  rw [frameMinor_unitFrames M (by omega), frameMinor_normalForm M (by omega)]
  have hblock : blockMinor (entryArray M) 0 0 m = 1 := by
    rw [blockMinor, ← hdet]
    congr 1
    ext p q
    simp [entryArray]
  rw [hblock, windowSign]
  simp [show ¬(0 = m ∧ 0 < m) by omega, Nat.choose_eq_zero_of_lt]

/-- At the corner of the standard frame the minor is one. -/
theorem frameMinor_unitFrames_first (M : Matrix (Fin m) (Fin m) K) :
    frameMinor (unitFrames M) m 0 0 = 1 := by
  rw [frameMinor_unitFrames M (by omega), frameMinor_normalForm M (by omega), blockMinor_zero,
    windowSign, if_neg (by omega)]
  simp

/-- At the corner of the opposite frame the minor is one. -/
theorem frameMinor_unitFrames_second (M : Matrix (Fin m) (Fin m) K) :
    frameMinor (unitFrames M) 0 m 0 = 1 := by
  rw [frameMinor_unitFrames M (by omega), frameMinor_normalForm M (by omega), blockMinor_zero,
    windowSign]
  by_cases h : 0 < m
  · simp [h, ← mul_pow]
  · simp [show m = 0 by omega]

/-- The minors of the layer `t` in the row `p`. -/
def rowLayer (M : Matrix (Fin m) (Fin m) K) (t p a : ℕ) : K :=
  if t = 0 then frameMinor (unitFrames M) a p (m - a - p) else layerMinor M t a (m - a - p)

/-- The values of the vertices at the heights `ℓ`. -/
def layerValue (M : Matrix (Fin m) (Fin m) K) (ℓ : ℕ → ℕ) (v : TriangleVertex m) : K :=
  if v.x ≠ 0 ∧ v.y ≠ 0 ∧ v.z ≠ 0 then
    if ℓ v.z = 0 then
      frameMinor (unitFrames M) (faceWeight v 0) (faceWeight v 1) (faceWeight v 2)
    else layerMinor M (ℓ v.z) v.x v.y
  else frameMinor (unitFrames M) (faceWeight v 0) (faceWeight v 1) (faceWeight v 2)

/-- An inner vertex carries the minor of its layer. -/
theorem layerValue_inner (M : Matrix (Fin m) (Fin m) K) (ℓ : ℕ → ℕ) {v : TriangleVertex m}
    (hx : v.x ≠ 0) (hy : v.y ≠ 0) (hz : v.z ≠ 0) :
    layerValue M ℓ v = rowLayer M (ℓ v.z) v.z v.x := by
  have := v.valid
  rw [layerValue, if_pos ⟨hx, hy, hz⟩, rowLayer, show m - v.x - v.z = v.y by omega]
  rfl

/-- A unit has no negative value along a row. -/
theorem rowValue_single_nonneg (j : TriangleVertex m) (t q a : ℕ) :
    0 ≤ rowValue m t (placeValue (Pi.single j (1 : ℤ))) q a := by
  simp only [rowValue, placeValue_single]
  split_ifs <;> norm_num

/-- The monomial of a sum of exponents that are not negative. -/
theorem prod_zpow_add_of_nonneg {α : Type*} (s : Finset α) (A : α → K) {u w : α → ℤ}
    (hu : ∀ j ∈ s, 0 ≤ u j) (hw : ∀ j ∈ s, 0 ≤ w j) :
    ∏ j ∈ s, A j ^ (u j + w j) = (∏ j ∈ s, A j ^ u j) * ∏ j ∈ s, A j ^ w j := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj => zpow_add' ?_
  have := hu j hj
  have := hw j hj
  omega

/-- The monomial of a place is its value, and one at a corner. -/
theorem prod_layerValue_placeValue (M : Matrix (Fin m) (Fin m) K) (ℓ : ℕ → ℕ) (a q : ℕ) :
    ∏ j, layerValue M ℓ j ^ placeValue (Pi.single j (1 : ℤ)) a q =
      if h : a + q ≤ m ∧ a < m ∧ q < m ∧ 0 < a + q then
        layerValue M ℓ (.of a (m - a - q) q ⟨by omega, h.2.1, by omega, h.2.2.1⟩)
      else 1 := by
  split_ifs with h
  · rw [Finset.prod_eq_single
      (.of a (m - a - q) q ⟨by omega, h.2.1, by omega, h.2.2.1⟩ : TriangleVertex m)]
    · rw [placeValue_single, if_pos ⟨rfl, rfl⟩, zpow_one]
    · intro j _ hj
      rw [placeValue_single, if_neg, zpow_zero]
      rintro ⟨rfl, rfl⟩
      exact hj (TriangleVertex.ext rfl (by have := j.valid; simp; omega) rfl)
    · simp
  · exact Finset.prod_eq_one fun j _ => by rw [placeValue, dif_neg h, zpow_zero]

/-- On the boundary of the triangle the monomial of a place is the minor of the frames. -/
theorem prod_layerValue_placeValue_edge (hdet : M.det = 1) (ℓ : ℕ → ℕ) {a q : ℕ}
    (h : a + q ≤ m) (he : a = 0 ∨ q = 0 ∨ a + q = m) :
    ∏ j, layerValue M ℓ j ^ placeValue (Pi.single j (1 : ℤ)) a q =
      frameMinor (unitFrames M) a q (m - a - q) := by
  rw [prod_layerValue_placeValue]
  split_ifs with hv
  · rw [layerValue, if_neg (show ¬(a ≠ 0 ∧ m - a - q ≠ 0 ∧ q ≠ 0) by omega)]
    rfl
  · obtain ⟨rfl, rfl⟩ | ⟨rfl, hq⟩ | ⟨ha, rfl⟩ :
        (a = 0 ∧ q = 0) ∨ (a = 0 ∧ q = m) ∨ (a = m ∧ q = 0) := by omega
    · simp [frameMinor_unitFrames_third hdet]
    · rw [hq, show m - 0 - m = 0 by omega, frameMinor_unitFrames_second]
    · rw [ha, show m - m - 0 = 0 by omega, frameMinor_unitFrames_first]

/-- **The monomials along a row are the minors of its layer.** -/
theorem prod_layerValue_rowValue (hM : M.IsLowerTriangular) (hdet : M.det = 1) (ℓ : ℕ → ℕ)
    {q a : ℕ} (hle : ℓ q ≤ q) (h : a + q ≤ m) :
    ∏ j, layerValue M ℓ j ^ rowValue m (ℓ q) (placeValue (Pi.single j (1 : ℤ))) q a =
      rowLayer M (ℓ q) q a := by
  rcases Nat.eq_zero_or_pos (ℓ q) with ht | ht
  · simp only [ht, rowValue_zero (isCornerFree_placeValue _), rowLayer, ↓reduceIte]
    by_cases he : a = 0 ∨ q = 0 ∨ a + q = m
    · exact prod_layerValue_placeValue_edge hdet ℓ h he
    · rw [prod_layerValue_placeValue, dif_pos (by omega),
        layerValue_inner M ℓ (show a ≠ 0 by omega) (show m - a - q ≠ 0 by omega)
          (show q ≠ 0 by omega), rowLayer]
      simp only [ht, ↓reduceIte]
  · rw [rowLayer, if_neg ht.ne']
    have hnn : ∀ (c p : ℕ) (j : TriangleVertex m), 0 ≤ placeValue (Pi.single j (1 : ℤ)) c p :=
      fun c p j => by rw [placeValue_single]; split_ifs <;> norm_num
    have hend : ∀ {b c d : ℕ}, b + c ≤ m → (b = 0 ∨ c = 0 ∨ b + c = m) → d ≤ m →
        ∏ j, layerValue M ℓ j ^ (placeValue (Pi.single j (1 : ℤ)) b c +
          placeValue (Pi.single j (1 : ℤ)) 0 d) =
        frameMinor (unitFrames M) b c (m - b - c) * frameMinor (unitFrames M) 0 d (m - 0 - d) :=
      fun hbc he hd => by
        rw [prod_zpow_add_of_nonneg _ _ (fun j _ => hnn _ _ j) (fun j _ => hnn _ _ j),
          prod_layerValue_placeValue_edge hdet ℓ hbc he,
          prod_layerValue_placeValue_edge hdet ℓ (by omega) (.inl rfl)]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp only [rowValue_left (isCornerFree_placeValue _) hle]
      rw [hend (by omega) (by omega) (by omega),
        frameMinor_unitFrames_of_lt M (by omega) (by omega),
        frameMinor_unitFrames_of_lt M (by omega) (by omega),
        show m - 0 - q = m - ℓ q - (q - ℓ q) by omega, layerMinor_left hM (by omega)]
      (congr 2; omega)
    · rcases eq_or_ne (a + q) m with haq | haq
      · simp only [rowValue_right (isCornerFree_placeValue _) hle ha.ne' haq]
        rw [hend (by omega) (by omega) (by omega),
          frameMinor_unitFrames_of_lt M (by omega) (by omega),
          frameMinor_unitFrames_of_lt M (by omega) (by omega),
          show m - a - q = 0 by omega]
        conv_rhs => rw [show a = m - ℓ q - (q - ℓ q) by omega, layerMinor_right hM (by omega)]
        congr 2 <;> omega
      · simp only [rowValue_inner _ _ ha.ne' haq]
        rw [prod_layerValue_placeValue, dif_pos (by omega),
          layerValue_inner M ℓ ha.ne' (show m - a - q ≠ 0 by omega) (show q ≠ 0 by omega),
          rowLayer]
        simp only [ht.ne', ↓reduceIte]

/-- Inside the triangle the bottom layer is the layer zero up to the sign. -/
theorem rowLayer_eq (M : Matrix (Fin m) (Fin m) K) (t : ℕ) {p a : ℕ} (h : a + p ≤ m)
    (hp : p < m) :
    rowLayer M t p a =
      (if t = 0 then (-1) ^ m.choose 2 else 1) * layerMinor M t a (m - a - p) := by
  by_cases ht : t = 0
  · subst ht
    rw [rowLayer, if_pos rfl, if_pos rfl, frameMinor_unitFrames_of_lt M (by omega) hp,
      layerMinor_zero M (show a + p + (m - a - p) = m by omega), ← mul_assoc, ← mul_pow]
    simp
  · rw [rowLayer, if_neg ht, if_neg ht, one_mul]

/-- **The exchange relation at a row that is a local minimum of the heights.** -/
theorem layerValue_exchange (hM : M.IsLowerTriangular) (hdet : M.det = 1) {i : ℕ} {ℓ ℓ' : ℕ → ℕ}
    (hlow : ℓ i = ℓ (i + 1)) (hup : ℓ (i + 1 + 1) = ℓ (i + 1) + 1) (hle : ℓ (i + 1) ≤ i)
    (hrow : ℓ' (i + 1) = ℓ (i + 1) + 1) {v : TriangleVertex m} (hv : IsRowVertex i v) :
    layerValue M ℓ v * layerValue M ℓ' v =
      ∏ j, layerValue M ℓ j ^ outValue m ℓ (placeValue (Pi.single j (1 : ℤ))) v.z v.x +
        ∏ j, layerValue M ℓ j ^ inValue m ℓ (placeValue (Pi.single j (1 : ℤ))) v.z v.x := by
  obtain ⟨hz, hx, hy⟩ := hv
  have := v.valid
  simp only [outValue, inValue]
  rw [layerValue_inner M ℓ hx hy (by omega), layerValue_inner M ℓ' hx hy (by omega),
    prod_zpow_add_of_nonneg _ _ (fun j _ => rowValue_single_nonneg j _ _ _)
      (fun j _ => rowValue_single_nonneg j _ _ _),
    prod_zpow_add_of_nonneg _ _ (fun j _ => rowValue_single_nonneg j _ _ _)
      (fun j _ => rowValue_single_nonneg j _ _ _)]
  simp only [hz, add_tsub_cancel_right]
  rw [prod_layerValue_rowValue hM hdet ℓ (by omega) (by omega),
    prod_layerValue_rowValue hM hdet ℓ (by omega) (by omega),
    prod_layerValue_rowValue hM hdet ℓ (by omega) (by omega),
    prod_layerValue_rowValue hM hdet ℓ (by omega) (by omega), hlow, hup, hrow]
  set s := ℓ (i + 1)
  have h1 : ∀ p a, rowLayer M (s + 1) p a = layerMinor M (s + 1) a (m - a - p) := fun p a => by
    rw [rowLayer, if_neg (Nat.succ_ne_zero s)]
  rw [h1, h1, h1, rowLayer_eq M s (by omega) (by omega), rowLayer_eq M s (by omega) (by omega),
    rowLayer_eq M s (by omega) (by omega)]
  have hoct := layerMinor_octahedron M (s := s) (a := v.x) (b := i + 1 - s) (c := v.y)
    (by omega) (by omega) (by omega) (by omega)
  rw [show m - v.x - (i + 1) = v.y by omega, show m - v.x - (i + 1 + 1) = v.y - 1 by omega,
    show m - v.x - i = v.y + 1 by omega, show m - (v.x - 1) - (i + 1 + 1) = v.y by omega,
    show m - (v.x + 1) - i = v.y by omega]
  linear_combination (if s = 0 then (-1 : K) ^ m.choose 2 else 1) * hoct

end GarsideBaxter.DonaldsonThomas.Involution

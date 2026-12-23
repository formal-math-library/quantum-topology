/-
Isometries matching truncation triangles of two truncated tetrahedra.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Coordinates

/-!
# Matching truncation triangles

If the angles of two truncated tetrahedra at the edges meeting a truncation agree under a
relabelling `γ` of the faces, an isometry carries one truncation triangle onto the other, keeping
the coordinates dual to the other faces and exchanging the two sides of the truncation plane.

## Main result

* `UpperHalfSpace.TruncatedTetrahedron.exists_matching`.
-/

noncomputable section

open Matrix Real Set Finset

namespace UpperHalfSpace.TruncatedTetrahedron

open Hyperbolic.UpperHalfSpace

variable (T T' : TruncatedTetrahedron)

/-- The pairings with the other normals and the truncation `i` determine a point. -/
theorem eq_of_matched_coords {X Y : Hyperbolic.UpperHalfSpace} {i : Fin 4}
    (h : ∀ j, j ≠ i → T.faceCoord X j = T.faceCoord Y j)
    (hw : (T.vertexGram *ᵥ T.faceCoord X) i = (T.vertexGram *ᵥ T.faceCoord Y) i) : X = Y := by
  refine T.faceCoord_injective (funext fun j => ?_)
  rcases eq_or_ne j i with rfl | hj
  · simp only [mulVec, dotProduct] at hw
    rw [← add_sum_erase _ _ (Finset.mem_univ j), ← add_sum_erase _ _ (Finset.mem_univ j),
      sum_congr rfl fun l hl => by rw [h l (ne_of_mem_erase hl)], add_left_inj] at hw
    exact mul_left_cancel₀ (T.minkowskiPairing_dualVertex_self_neg j).ne hw
  · exact h j hj

/-- The coefficients of a vector on the normals other than the `i`-th, once its part along the
`i`-th dual vertex is removed. -/
def planeCoeff (i : Fin 4) (y : Fin 4 → ℝ) (j : Fin 4) : ℝ :=
  minkowskiPairing y (T.dualVertex j) -
    minkowskiPairing y (T.dualVertex i) / T.vertexGram i i * T.vertexGram i j

/-- The linear map that carries the normals other than the `i`-th to those of `T'` under `γ` and
the truncation `i` to the truncation `γ i`, with the other side. -/
def matchLin (γ : Equiv.Perm (Fin 4)) (i : Fin 4) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  (∑ j, T.planeCoeff i y j • T'.unitNormal (γ j)) +
    (minkowskiPairing y (T.dualVertex i) /
      (√(-T.vertexGram i i) * √(-T'.vertexGram (γ i) (γ i)))) • T'.dualVertex (γ i)

/-- The removed part leaves no coefficient at `i`. -/
theorem planeCoeff_self (i : Fin 4) (y : Fin 4 → ℝ) : T.planeCoeff i y i = 0 := by
  have := (T.minkowskiPairing_dualVertex_self_neg i).ne
  simp only [planeCoeff, vertexGram, of_apply]
  field_simp
  ring

/-- A vector from its coefficients. -/
theorem eq_planeCoeff_sum (i : Fin 4) (y : Fin 4 → ℝ) :
    y = (∑ j, T.planeCoeff i y j • T.unitNormal j) +
      (minkowskiPairing y (T.dualVertex i) / T.vertexGram i i) • T.dualVertex i := by
  have hd : ∀ t s, minkowskiPairing (T.unitNormal t) (T.dualVertex s) = if t = s then 1 else 0 :=
    fun t s => by
      rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal]
      simp only [eq_comm]
  have he : T.dualVertex i = ∑ j, T.vertexGram i j • T.unitNormal j :=
    (sum_pairing_smul_of_dual hd (T.dualVertex i)).symm
  conv_rhs => rw [he, smul_sum, ← sum_add_distrib]
  conv_lhs => rw [← sum_pairing_smul_of_dual hd y]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul, planeCoeff]
  congr 1
  rw [← he]
  ring

/-- The pairing in the coefficients. -/
theorem pairing_eq_planeCoeff (i : Fin 4) (y z : Fin 4 → ℝ) : minkowskiPairing y z =
    (∑ j, ∑ k, T.planeCoeff i y j * T.planeCoeff i z k *
        minkowskiPairing (T.unitNormal j) (T.unitNormal k)) +
      minkowskiPairing y (T.dualVertex i) * minkowskiPairing z (T.dualVertex i) /
        T.vertexGram i i := by
  have hne := (T.minkowskiPairing_dualVertex_self_neg i).ne
  have hw : minkowskiPairing (T.dualVertex i) z = minkowskiPairing z (T.dualVertex i) :=
    minkowskiPairing_comm _ _
  conv_lhs => rw [T.eq_planeCoeff_sum i y]
  rw [minkowskiPairing_add_left, minkowskiPairing_smul_left, hw, minkowskiPairing_sum_left]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [minkowskiPairing_smul_left]
    conv_lhs => rw [T.eq_planeCoeff_sum i z]
    rw [minkowskiPairing_add_right, minkowskiPairing_smul_right, minkowskiPairing_sum_right,
      mul_add, mul_sum, minkowskiPairing_comm (T.unitNormal j),
      T.minkowskiPairing_dualVertex_unitNormal]
    rcases eq_or_ne i j with rfl | hij
    · simp [T.planeCoeff_self]
    · simp only [if_neg hij, mul_zero, add_zero, minkowskiPairing_smul_right]
      exact sum_congr rfl fun k _ => by ring
  · ring

variable {T T'} {γ : Equiv.Perm (Fin 4)} {i : Fin 4}
  (hang : ∀ j k, j ≠ i → k ≠ i → gramMatrix T'.angles (γ j) (γ k) = gramMatrix T.angles j k)
include hang

/-- The linear map preserves the pairing. -/
theorem matchLin_pairing (y z : Fin 4 → ℝ) :
    minkowskiPairing (T.matchLin T' γ i y) (T.matchLin T' γ i z) = minkowskiPairing y z := by
  have hne := T.minkowskiPairing_dualVertex_self_neg i
  have hne' := T'.minkowskiPairing_dualVertex_self_neg (γ i)
  rw [T.pairing_eq_planeCoeff i y z]
  have hexp : ∀ w : Fin 4 → ℝ, minkowskiPairing (T.matchLin T' γ i y) w =
      (∑ j, T.planeCoeff i y j * minkowskiPairing (T'.unitNormal (γ j)) w) +
        minkowskiPairing y (T.dualVertex i) /
            (√(-T.vertexGram i i) * √(-T'.vertexGram (γ i) (γ i))) *
          minkowskiPairing (T'.dualVertex (γ i)) w := fun w => by
    simp only [matchLin, minkowskiPairing_add_left, minkowskiPairing_sum_left,
      minkowskiPairing_smul_left]
  have hexp' : ∀ w : Fin 4 → ℝ, minkowskiPairing w (T.matchLin T' γ i z) =
      (∑ j, T.planeCoeff i z j * minkowskiPairing w (T'.unitNormal (γ j))) +
        minkowskiPairing z (T.dualVertex i) /
            (√(-T.vertexGram i i) * √(-T'.vertexGram (γ i) (γ i))) *
          minkowskiPairing w (T'.dualVertex (γ i)) := fun w => by
    simp only [matchLin, minkowskiPairing_add_right, minkowskiPairing_sum_right,
      minkowskiPairing_smul_right]
  rw [hexp]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp [T.planeCoeff_self]
    rw [hexp', mul_add, ← mul_assoc (T.planeCoeff i y j) (_ / _), mul_comm (T.planeCoeff i y j) (_ / _),
      mul_assoc (_ / _), minkowskiPairing_comm (T'.unitNormal (γ j)) (T'.dualVertex (γ i)),
      T'.minkowskiPairing_dualVertex_unitNormal, if_neg (γ.injective.ne hj.symm), mul_zero,
      mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k i with rfl | hk
    · simp [T.planeCoeff_self]
    rw [T'.minkowskiPairing_unitNormal, T.minkowskiPairing_unitNormal, hang j k hj hk]
    ring
  · rw [hexp', sum_eq_zero fun k _ => ?_, zero_add]
    · simp only [vertexGram, of_apply]
      set A := minkowskiPairing (T.dualVertex i) (T.dualVertex i)
      set B := minkowskiPairing (T'.dualVertex (γ i)) (T'.dualVertex (γ i))
      have hA : √(-A) * √(-A) = -A := Real.mul_self_sqrt (by linarith)
      have hB : √(-B) * √(-B) = -B := Real.mul_self_sqrt (by linarith)
      have hA0 : (0 : ℝ) < √(-A) := Real.sqrt_pos.2 (by linarith)
      have hB0 : (0 : ℝ) < √(-B) := Real.sqrt_pos.2 (by linarith)
      field_simp
      rw [sq (√(-A)), sq (√(-B)), hA, hB]
      field_simp [hne.ne]
    · rcases eq_or_ne i k with rfl | hik
      · simp [T.planeCoeff_self]
      · simp [T'.minkowskiPairing_dualVertex_unitNormal, γ.injective.ne hik]

/-- The coordinates of an image. -/
theorem matchLin_coords (y : Fin 4 → ℝ) :
    (∀ j, j ≠ i → minkowskiPairing (T.matchLin T' γ i y) (T'.unitNormal (γ j)) =
      minkowskiPairing y (T.unitNormal j)) ∧
    minkowskiPairing (T.matchLin T' γ i y) (T'.dualVertex (γ i)) / √(-T'.vertexGram (γ i) (γ i)) =
      -(minkowskiPairing y (T.dualVertex i) / √(-T.vertexGram i i)) := by
  constructor
  · intro j hj
    conv_rhs => rw [T.eq_planeCoeff_sum i y]
    simp only [matchLin, minkowskiPairing_add_left, minkowskiPairing_sum_left,
      minkowskiPairing_smul_left, T.minkowskiPairing_dualVertex_unitNormal,
      T'.minkowskiPairing_dualVertex_unitNormal, if_neg (γ.injective.ne hj.symm), if_neg hj.symm,
      mul_zero, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rcases eq_or_ne k i with rfl | hk
    · simp [T.planeCoeff_self]
    rw [T'.minkowskiPairing_unitNormal, T.minkowskiPairing_unitNormal, hang k j hk hj]
  · simp only [matchLin, minkowskiPairing_add_left, minkowskiPairing_sum_left,
      minkowskiPairing_smul_left]
    have hzero : ∀ j, T.planeCoeff i y j *
        minkowskiPairing (T'.unitNormal (γ j)) (T'.dualVertex (γ i)) = 0 := fun j => by
      rw [minkowskiPairing_comm, T'.minkowskiPairing_dualVertex_unitNormal]
      rcases eq_or_ne i j with rfl | hij
      · simp [T.planeCoeff_self]
      · simp [γ.injective.ne hij]
    simp only [hzero, sum_const_zero, zero_add, vertexGram, of_apply]
    set B := minkowskiPairing (T'.dualVertex (γ i)) (T'.dualVertex (γ i))
    have hB' : B < 0 := T'.minkowskiPairing_dualVertex_self_neg (γ i)
    have hB : √(-B) * √(-B) = -B := Real.mul_self_sqrt (by linarith)
    have hA0 : (0 : ℝ) < √(-minkowskiPairing (T.dualVertex i) (T.dualVertex i)) :=
      Real.sqrt_pos.2 (by linarith [T.minkowskiPairing_dualVertex_self_neg i])
    have hB0 : (0 : ℝ) < √(-B) := Real.sqrt_pos.2 (by linarith)
    field_simp
    rw [sq, hB]
    ring

/-- The matching map is future on the sheet. -/
theorem matchLin_future (hV : IsNearRegular T.vertexGram)
    (X : Hyperbolic.UpperHalfSpace) : 0 < T.matchLin T' γ i (sheetVector X) 0 := by
  set V := T.vertexGram with hVdef
  set u : Fin 4 → ℝ := Function.update 1 i ((∑ j ∈ univ.erase i, V i j) / -V i i) with hu
  have hd := hV.diag i
  have hui : ∀ j, j ≠ i → u j = 1 := fun j hj => by simp [hu, hj]
  have hii : u i = (∑ j ∈ univ.erase i, V i j) / -V i i := by simp [hu]
  have hsum3 : 72 / 100 ≤ ∑ j ∈ univ.erase i, V i j ∧ ∑ j ∈ univ.erase i, V i j ≤ 78 / 100 := by
    have h1 := sum_le_sum fun j (hj : j ∈ univ.erase i) => (hV.off (ne_of_mem_erase hj).symm).1
    have h2 := sum_le_sum fun j (hj : j ∈ univ.erase i) => (hV.off (ne_of_mem_erase hj).symm).2
    simp only [sum_const, card_erase_of_mem (Finset.mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1 h2
    push_cast at h1 h2
    constructor <;> linarith
  have hui' : 2 ≤ u i := by
    rw [hii, le_div_iff₀ (by linarith)]
    linarith
  have hw : (V *ᵥ u) i = 0 := by
    simp only [mulVec, dotProduct]
    rw [← add_sum_erase _ _ (Finset.mem_univ i), hii,
      sum_congr rfl (f := fun j => V i j * u j) (g := fun j => V i j)
        fun j hj => by simp only [hui j (ne_of_mem_erase hj), mul_one]]
    have : V i i ≠ 0 := by linarith
    field_simp
    ring
  have hwj : ∀ j, j ≠ i → 0 < (V *ᵥ u) j := fun j hj => by
    simp only [mulVec, dotProduct]
    rw [← add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 := sum_le_sum (s := univ.erase i) (f := fun k => (if j = k then -(26 / 100) else 0 : ℝ))
      (g := fun k => V j k * u k) fun k hk => by
        rw [hui k (ne_of_mem_erase hk), mul_one]
        rcases eq_or_ne j k with rfl | hjk
        · simp [(hV.diag j).1]
        · rw [if_neg hjk]; linarith [(hV.off hjk).1]
    rw [sum_ite_eq, if_pos (mem_erase.2 ⟨hj, Finset.mem_univ j⟩)] at h1
    have := mul_le_mul (hV.off hj).1 hui' zero_le_two (by linarith [(hV.off hj).1])
    linarith
  have hq : 0 < u ⬝ᵥ (V *ᵥ u) := by
    obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne i
    refine lt_of_lt_of_le ?_ (single_le_sum (f := fun k => u k * (V *ᵥ u) k) (fun k _ => ?_)
      (Finset.mem_univ j))
    · simp only [hui j hj, one_mul]; exact hwj j hj
    · rcases eq_or_ne k i with rfl | hk
      · simp [hw]
      · rw [hui k hk, one_mul]; exact (hwj k hk).le
  have hu0 : ∀ k, 0 ≤ u k := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · linarith
    · rw [hui k hk]; exact zero_le_one
  set s := (√(u ⬝ᵥ (V *ᵥ u)))⁻¹
  have hs : 0 < s := inv_pos.2 (Real.sqrt_pos.2 hq)
  obtain ⟨X₀, hX₀⟩ := T.exists_faceCoord_eq (u := s • u) (fun k => mul_nonneg hs.le (hu0 k)) (by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne'])
  obtain ⟨hc, hwc⟩ := matchLin_coords hang (sheetVector X₀)
  set y' := T.matchLin T' γ i (sheetVector X₀) with hy'
  have hw0 : minkowskiPairing y' (T'.dualVertex (γ i)) = 0 := by
    rw [← T.vertexGram_mulVec_faceCoord, hX₀, mulVec_smul, Pi.smul_apply, hw, smul_zero, zero_div,
      neg_zero, div_eq_zero_iff] at hwc
    refine hwc.resolve_right (Real.sqrt_ne_zero'.2 ?_)
    simp only [vertexGram, of_apply]
    linarith [T'.minkowskiPairing_dualVertex_self_neg (γ i)]
  have hy'0 : ∀ k, k ≠ γ i → 0 < minkowskiPairing y' (T'.unitNormal k) := fun k hk => by
    obtain ⟨j, rfl⟩ := γ.surjective k
    have hj : j ≠ i := fun e => hk (e ▸ rfl)
    rw [hc j hj]
    show 0 < T.faceCoord X₀ j
    rw [hX₀, Pi.smul_apply, hui j hj, smul_eq_mul, mul_one]
    exact hs
  have hy'i : 0 ≤ minkowskiPairing y' (T'.unitNormal (γ i)) := by
    rw [T'.minkowskiPairing_eq_sum, ← add_sum_erase _ _ (Finset.mem_univ (γ i))] at hw0
    have h1 : 0 ≤ ∑ k ∈ univ.erase (γ i), minkowskiPairing y' (T'.unitNormal k) *
        minkowskiPairing (T'.dualVertex k) (T'.dualVertex (γ i)) :=
      sum_nonneg fun k hk => mul_nonneg (hy'0 k (ne_of_mem_erase hk)).le
        (T'.dualVertex_pairing_bounds (ne_of_mem_erase hk)).1.le
    have hneg := T'.minkowskiPairing_dualVertex_self_neg (γ i)
    by_contra hn
    nlinarith [mul_pos_of_neg_of_neg (not_le.1 hn) hneg]
  have hfut : 0 < y' 0 := by
    have hyy : minkowskiPairing y' y' = 1 := by
      rw [hy', matchLin_pairing hang, sheetVector_self]
    refine (minkowskiPairing_pos_iff T'.axis_self_pos (hyy.symm ▸ one_pos) T'.axis_zero_pos).1 ?_
    rw [← T'.sum_pairing_smul_dualVertex y']
    simp only [minkowskiPairing_sum_right, minkowskiPairing_smul_right]
    obtain ⟨k, hk⟩ : ∃ k, k ≠ γ i := exists_ne (γ i)
    refine lt_of_lt_of_le (mul_pos (hy'0 k hk) (T'.axis_dualVertex_pos k))
      (single_le_sum (f := fun l => minkowskiPairing y' (T'.unitNormal l) *
          minkowskiPairing T'.axis (T'.dualVertex l))
        (fun l _ => mul_nonneg ?_ (T'.axis_dualVertex_pos l).le) (Finset.mem_univ k))
    rcases eq_or_ne l (γ i) with rfl | hl
    · exact hy'i
    · exact (hy'0 l hl).le
  refine (minkowskiPairing_pos_iff (by rw [hy', matchLin_pairing hang, sheetVector_self]; exact one_pos)
    (by rw [matchLin_pairing hang, sheetVector_self]; exact one_pos) hfut).1 ?_
  rw [hy', matchLin_pairing hang]
  exact minkowskiPairing_pos (by rw [sheetVector_self]; exact zero_le_one) (sheetVector_zero_pos _)
    (by rw [sheetVector_self]; exact one_pos) (sheetVector_zero_pos _)

/-- **Matched truncation triangles.**  An isometry keeps the coordinates dual to the other faces and
reverses the side of the truncation. -/
theorem exists_matching (hV : IsNearRegular T.vertexGram) (hV' : IsNearRegular T'.vertexGram) :
    ∃ G : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace, ∀ X,
      (∀ j, j ≠ i → T'.faceCoord (G X) (γ j) = T.faceCoord X j) ∧
      (T'.vertexGram *ᵥ T'.faceCoord (G X)) (γ i) / √(-T'.vertexGram (γ i) (γ i)) =
        -((T.vertexGram *ᵥ T.faceCoord X) i / √(-T.vertexGram i i)) := by
  have hang' : ∀ j k, j ≠ γ i → k ≠ γ i →
      gramMatrix T.angles (γ.symm j) (γ.symm k) = gramMatrix T'.angles j k := fun j k hj hk => by
    rw [← hang (γ.symm j) (γ.symm k) (fun e => hj (by rw [← e, Equiv.apply_symm_apply]))
      (fun e => hk (by rw [← e, Equiv.apply_symm_apply])), Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  obtain ⟨G, hG, hGv⟩ := exists_isometry_sheetVector_eq _ (matchLin_pairing hang)
    (matchLin_future hang hV)
  obtain ⟨H, hH, hHv⟩ := exists_isometry_sheetVector_eq _ (matchLin_pairing hang')
    (matchLin_future hang' hV')
  have hspec : ∀ X, (∀ j, j ≠ i → T'.faceCoord (G X) (γ j) = T.faceCoord X j) ∧
      (T'.vertexGram *ᵥ T'.faceCoord (G X)) (γ i) / √(-T'.vertexGram (γ i) (γ i)) =
        -((T.vertexGram *ᵥ T.faceCoord X) i / √(-T.vertexGram i i)) := fun X => by
    rw [T'.vertexGram_mulVec_faceCoord, T.vertexGram_mulVec_faceCoord, hGv]
    exact ⟨fun j hj => by rw [faceCoord, hGv]; exact (matchLin_coords hang _).1 j hj,
      (matchLin_coords hang _).2⟩
  have hspec' : ∀ Y, (∀ j, j ≠ i → T.faceCoord (H Y) j = T'.faceCoord Y (γ j)) ∧
      (T.vertexGram *ᵥ T.faceCoord (H Y)) i / √(-T.vertexGram i i) =
        -((T'.vertexGram *ᵥ T'.faceCoord Y) (γ i) / √(-T'.vertexGram (γ i) (γ i))) := fun Y => by
    rw [T'.vertexGram_mulVec_faceCoord, T.vertexGram_mulVec_faceCoord, hHv]
    have h2 := matchLin_coords hang' (sheetVector Y)
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [faceCoord, hHv]
      have := h2.1 (γ j) (γ.injective.ne hj)
      rw [Equiv.symm_apply_apply] at this
      exact this
    · simpa using h2.2
  have hsA : ∀ (S : TruncatedTetrahedron) k, (0 : ℝ) < √(-S.vertexGram k k) := fun S k =>
    Real.sqrt_pos.2 (neg_pos.2 (S.minkowskiPairing_dualVertex_self_neg k))
  have hleft : ∀ X, H (G X) = X := fun X => by
    refine T.eq_of_matched_coords (i := i)
      (fun j hj => ((hspec' _).1 j hj).trans ((hspec X).1 j hj)) ?_
    have h := (hspec' (G X)).2
    rw [(hspec X).2, neg_neg, div_left_inj' (hsA T i).ne'] at h
    exact h
  have hright : ∀ Y, G (H Y) = Y := fun Y => by
    refine T'.eq_of_matched_coords (i := γ i) (fun k hk => ?_) ?_
    · obtain ⟨j, rfl⟩ := γ.surjective k
      have hj : j ≠ i := fun e => hk (e ▸ rfl)
      exact ((hspec _).1 j hj).trans ((hspec' Y).1 j hj)
    · have h := (hspec (H Y)).2
      rw [(hspec' Y).2, neg_neg, div_left_inj' (hsA T' (γ i)).ne'] at h
      exact h
  exact ⟨⟨⟨G, H, hleft, hright⟩, hG.edist_eq⟩, hspec⟩

omit hang in
/-- A point in terms of the normals, with the pairings with the vertices as coefficients. -/
theorem sum_mulVec_smul_unitNormal (X : Hyperbolic.UpperHalfSpace) :
    ∑ s, (T.vertexGram *ᵥ T.faceCoord X) s • T.unitNormal s = sheetVector X := by
  simp only [T.vertexGram_mulVec_faceCoord]
  exact sum_pairing_smul_of_dual (v := T.unitNormal) (n := T.dualVertex) (fun t s => by
    rw [minkowskiPairing_comm, T.minkowskiPairing_dualVertex_unitNormal]
    simp only [eq_comm]) _

/-- **Matched points of matched triangles**: they have the same pairings with the other vertices,
and the image lies in the tetrahedron. -/
theorem mem_body_of_matched (hV' : IsNearRegular T'.vertexGram) {X Y : Hyperbolic.UpperHalfSpace}
    (hX : X ∈ T.body) (hXi : (T.vertexGram *ᵥ T.faceCoord X) i = 0)
    (hc : ∀ j, j ≠ i → T'.faceCoord Y (γ j) = T.faceCoord X j)
    (hYi : (T'.vertexGram *ᵥ T'.faceCoord Y) (γ i) = 0) :
    Y ∈ T'.body ∧ ∀ j, j ≠ i →
      (T'.vertexGram *ᵥ T'.faceCoord Y) (γ j) = (T.vertexGram *ᵥ T.faceCoord X) j := by
  set w := T.vertexGram *ᵥ T.faceCoord X
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ s, w s • T'.unitNormal (γ s) := ⟨_, rfl⟩
  have hZd : ∀ s, minkowskiPairing Z (T'.dualVertex (γ s)) = w s := fun s => by
    rw [hZ]
    simp [minkowskiPairing_sum_left, minkowskiPairing_smul_left,
      minkowskiPairing_comm (T'.unitNormal _), T'.minkowskiPairing_dualVertex_unitNormal]
  have hZn : ∀ k, k ≠ i → minkowskiPairing Z (T'.unitNormal (γ k)) = T.faceCoord X k :=
      fun k hk => by
    rw [hZ, faceCoord, ← sum_mulVec_smul_unitNormal (T := T) X]
    simp only [minkowskiPairing_sum_left, minkowskiPairing_smul_left]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases eq_or_ne s i with rfl | hs
    · change w s * _ = w s * _
      rw [hXi, zero_mul, zero_mul]
    · rw [T'.minkowskiPairing_unitNormal, T.minkowskiPairing_unitNormal, hang s k hs hk]
  have hYZ : sheetVector Y = Z := by
    set d := sheetVector Y - Z with hd
    have hn : ∀ k, k ≠ γ i → minkowskiPairing d (T'.unitNormal k) = 0 := fun k hk => by
      obtain ⟨j, rfl⟩ := γ.surjective k
      have hj : j ≠ i := fun e => hk (e ▸ rfl)
      rw [hd, minkowskiPairing_sub_left, hZn j hj, ← hc j hj, faceCoord, sub_self]
    have hde : d = minkowskiPairing d (T'.unitNormal (γ i)) • T'.dualVertex (γ i) := by
      conv_lhs => rw [← T'.sum_pairing_smul_dualVertex d]
      refine Finset.sum_eq_single (γ i) (fun k _ hk => by rw [hn k hk, zero_smul]) ?_
      simp
    have hd0 : minkowskiPairing d (T'.dualVertex (γ i)) = 0 := by
      rw [hd, minkowskiPairing_sub_left, ← T'.vertexGram_mulVec_faceCoord, hYi, hZd, hXi, sub_zero]
    rw [hde, minkowskiPairing_smul_left, mul_eq_zero, or_iff_left
      (T'.minkowskiPairing_dualVertex_self_neg _).ne] at hd0
    rw [← sub_eq_zero, ← hd, hde, hd0, zero_smul]
  have hw : ∀ s, (T'.vertexGram *ᵥ T'.faceCoord Y) (γ s) = w s := fun s => by
    rw [T'.vertexGram_mulVec_faceCoord, hYZ, hZd]
  refine ⟨fun k => ?_, fun j _ => hw j⟩
  obtain ⟨j, rfl⟩ := γ.surjective k
  refine ⟨?_, (hw j).symm ▸ (hX j).2⟩
  rcases eq_or_ne j i with rfl | hj
  · have h0 := hYi
    rw [mulVec, dotProduct, ← add_sum_erase _ _ (Finset.mem_univ (γ j))] at h0
    have h1 : 0 ≤ ∑ k ∈ Finset.univ.erase (γ j), T'.vertexGram (γ j) k * T'.faceCoord Y k := by
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨l, rfl⟩ := γ.surjective k
      have hl : l ≠ j := fun e => ne_of_mem_erase hk (e ▸ rfl)
      rw [hc l hl]
      exact mul_nonneg ((by norm_num : (0 : ℝ) ≤ 24 / 100).trans
        (hV'.off (ne_of_mem_erase hk).symm).1) (hX l).1
    nlinarith [(hV'.diag (γ j)).2]
  · exact (hc j hj).symm ▸ (hX j).1

end UpperHalfSpace.TruncatedTetrahedron

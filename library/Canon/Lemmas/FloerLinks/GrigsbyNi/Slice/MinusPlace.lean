/-
The Euler characteristic of the outer states of the slice, and how twists move its place.
-/
import Canon.Lemmas.Burau.Laurent
import Canon.Lemmas.Grid.BraidWordExponent
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CutDeterminant
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.OuterStates
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WindowMinor

/-!
# The Euler characteristic on the outer states

The sum of `(-1) ^ M T ^ A` over the outer states of the slice, with a given inner state, is up to
sign a power of `T` times `(1 - T⁻¹) ^ (size w - n)` times the determinant `P` of the cut braid
(`Grid.BraidGrid.exists_outerEuler_eq`).  When every component runs through a cut position, `P`
is a unit at `T = 1` (`Grid.BraidGrid.isUnit_eval_cutPolynomial`), so the sum is not zero.  When
it is `± T ^ s (1 - T⁻¹) ^ (size w - n)`, appending a word of exponent sum `e` on the cut strands
carries `2 s - l` to `2 s - l - e`, `l` the number of components with the axis
(`Grid.BraidGrid.two_mul_place_append`).

## Main declarations

* `Grid.BraidGrid.outerEuler`, `Grid.BraidGrid.cutPolynomial`.
* `Grid.BraidGrid.exists_outerEuler_eq`, `Grid.BraidGrid.outerEuler_ne_zero`,
  `Grid.BraidGrid.two_mul_place_append`.
-/

open Finset Equiv LaurentPolynomial Burau Matrix

namespace Grid.BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m) (e : Bool)

/-- The Euler characteristic of the outer states with the inner state `x₀`. -/
noncomputable def outerEuler (x₀ : Perm (Fin (n + 1))) : ℤ[T;T⁻¹] :=
  ∑ v : Perm (Fin (size w - n + 1)),
    (((axisDiagram w hnm (crossings w) e).maslov ((axisSplit w hnm).lift x₀ v)).negOnePow : ℤ) •
      T ((axisDiagram w hnm (crossings w) e).totalAlexander ((axisSplit w hnm).lift x₀ v))

/-- A product of powers of `T`. -/
theorem prod_T {ι : Type*} [Fintype ι] (f : ι → ℤ) :
    ∏ i, (T (f i) : ℤ[T;T⁻¹]) = T (∑ i, f i) := by
  classical
  have key : ∀ s : Finset ι, ∏ i ∈ s, (T (f i) : ℤ[T;T⁻¹]) = T (∑ i ∈ s, f i) := fun s => by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, T_add]
  exact key univ

/-- A power of `T` up to sign determines the exponent. -/
theorem eq_of_smul_T_eq {ε δ : ℤˣ} {a b : ℤ}
    (h : (ε : ℤ) • (T a : ℤ[T;T⁻¹]) = (δ : ℤ) • T b) : a = b := by
  by_contra hne
  have h' := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff a) h
  simp [LaurentPolynomial.T, -single_eq_C_mul_T, Ne.symm hne] at h'

/-- The difference of one and `T⁻¹` is not zero. -/
theorem one_sub_T_ne_zero : (1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := fun h => by
  have h' := eq_of_smul_T_eq (ε := 1) (δ := 1) (a := 0) (b := -1)
    (by simpa using sub_eq_zero.1 h)
  omega

/-- The crossings of the designed grid in the columns from `n` on. -/
def cutLetters (n : ℕ) : List (ℕ × Bool) :=
  ((List.finRange m).drop n).flatMap (fun k =>
      (List.range (m - 1 - k.val)).map fun a => (m - 1 - 1 - a, true)) ++
    w.map (fun l => (l.1.val, l.2)) ++ untwist m

/-- The exponent sum of those crossings. -/
def cutExponent (n : ℕ) : ℤ :=
  ((cutLetters w n).countP fun l => l.2 = true : ℕ) -
    ((cutLetters w n).countP fun l => l.2 = false : ℕ)

/-- The Burau determinant of the cut braid, at `T⁻¹`. -/
noncomputable def cutPolynomial (n : ℕ) : ℤ[T;T⁻¹] :=
  (cutShift ℤ[T;T⁻¹] m n -
    timeMat tUnit⁻¹ ((cutLetters w n).filterMap (letterOfNat m))).det

include hnm in
/-- The designed grid is cut at the first `n` columns. -/
theorem isCutWindow_diagram :
    (diagram w (crossings w)).IsCutWindow n (size w - n) := by
  refine ⟨fun r hr => ?_, fun r hr h0 => ?_, fun c hc => ?_⟩
  · obtain ⟨x, rfl⟩ := (rowIdx w).surjective r
    obtain ⟨k, hk, rfl⟩ := (rowIdx_ge_iff w hnm x).1 hr
    rw [mem_rowsBefore_left w (Nat.zero_le m), mem_rowsBefore_left w hnm]
    refine ⟨Or.inl ⟨k, Nat.zero_le _, rfl⟩, ?_, ?_⟩
    · rintro (⟨j, hj, he⟩ | ⟨j, hj, he⟩)
      · obtain rfl := Row.top.inj he; omega
      · exact nomatch he
    · rw [show (diagram w (crossings w)).O.symm (rowIdx w (.top k)) = colIdx w (.right k) by
        rw [symm_apply_eq, diagram_O, rowO]]
      by_contra h
      obtain ⟨j, -, hj⟩ := (colIdx_lt_iff w hnm _).1 (not_le.1 h)
      exact nomatch hj
  · obtain ⟨x, rfl⟩ := (rowIdx w).surjective r
    rw [mem_rowsBefore_left w (Nat.zero_le m)] at h0
    rw [mem_rowsBefore_left w hnm]
    rcases h0 with ⟨k, -, rfl⟩ | ⟨k, hk, -⟩
    · refine Or.inl ⟨k, not_lt.1 fun hk => ?_, rfl⟩
      exact absurd ((rowIdx_ge_iff w hnm _).2 ⟨k, hk, rfl⟩) (not_le.2 hr)
    · exact absurd hk (Nat.not_lt_zero _)
  · obtain ⟨d, rfl⟩ := (colIdx w).surjective c
    obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm d).1 hc
    rw [diagram_O, mem_rowsBefore_left w (Nat.zero_le m), mem_rowsBefore_left w hnm]
    refine ⟨Or.inr ⟨k, hk, rfl⟩, ?_⟩
    rintro (⟨j, -, he⟩ | ⟨j, hj, -⟩)
    · exact nomatch he
    · exact absurd hj (Nat.not_lt_zero _)

include hnm in
/-- The rows met at both ends of the cut are shifted by `n`. -/
theorem strandIncl_transpose_mul_eq_cutShift (R : Type*) [CommRing R] :
    ((diagram w (crossings w)).strandIncl R 0).transpose *
        (diagram w (crossings w)).strandIncl R n =
      cutShift R (diagram w (crossings w)).braidStrands n := by
  set G := diagram w (crossings w)
  have hrank : ∀ i k, i ≤ m → ∀ hk : k < m, G.rankBefore i (rowIdx w (.top ⟨k, hk⟩)) =
      i + (m - max i (k + 1)) := fun i k hi hk => by
    rw [← card_cut_below w hi (show k + 1 ≤ m from hk), Diagram.rankBefore]
    congr 1
    refine filter_congr fun r _ => ?_
    rw [Fin.lt_def, rowIdx_top_val, show size w - 1 - k = size w - (k + 1) by omega]
  ext a b
  obtain ⟨x, hx⟩ := (rowIdx w).surjective (G.strandRow a)
  have hmem := G.strandRow_mem a
  have hra := G.rankBefore_strandRow a
  rw [← hx] at hmem hra
  rw [mem_rowsBefore_left w (Nat.zero_le m)] at hmem
  rcases hmem with ⟨⟨k, hk⟩, -, rfl⟩ | ⟨k, hk, -⟩
  swap
  · exact absurd hk (Nat.not_lt_zero _)
  rw [hrank 0 k (Nat.zero_le m) hk] at hra
  rw [Matrix.mul_apply, Finset.sum_eq_single (G.strandRow a)]
  · rw [Matrix.transpose_apply, G.strandIncl_zero_apply, if_pos rfl, one_mul, ← hx]
    simp only [Diagram.strandIncl, cutShift, Matrix.of_apply]
    refine if_congr ?_ rfl rfl
    rw [mem_rowsBefore_left w hnm]
    have hb : (b : ℕ) < m := lt_of_lt_of_le b.isLt (braidStrands_diagram w).le
    constructor
    · rintro ⟨⟨j, hj, he⟩ | ⟨j, -, he⟩, hr⟩
      · obtain rfl := Row.top.inj he
        rw [hrank n k hnm hk] at hr
        simp only at hj
        omega
      · exact nomatch he
    · intro h
      refine ⟨Or.inl ⟨⟨k, hk⟩, by simp only; omega, rfl⟩, ?_⟩
      rw [hrank n k hnm hk]
      omega
  · intro r _ hr
    rw [Matrix.transpose_apply, G.strandIncl_zero_apply, if_neg hr, zero_mul]
  · exact fun h => absurd (mem_univ _) h

include hnm in
/-- The crossings of the columns from `n` on. -/
theorem flatMap_drop_columnLetters :
    ((List.finRange (size w)).drop n).flatMap (diagram w (crossings w)).columnLetters =
      cutLetters w n := by
  have hw : (List.finRange w.length).flatMap (fun t => [(pos w t, sgn w t)]) =
      w.map fun l => (l.1.val, l.2) := by
    rw [← List.map_eq_flatMap]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [pos, sgn]
  rw [← map_colIdx_colList, ← List.map_drop, List.flatMap_map, colList,
      List.append_assoc, List.drop_append_of_le_length (by simpa using hnm), ← List.map_drop,
      List.flatMap_append, List.flatMap_append, List.flatMap_map, List.flatMap_map,
      List.flatMap_assoc, cutLetters, ← hw, untwist, List.append_assoc]
  refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
  · exact List.flatMap_congr fun k _ => columnLetters_left w k
  · refine List.flatMap_congr fun t _ => ?_
    simp [List.flatMap_append, List.flatMap_map, columnLetters_step, columnLetters_exit_false,
      columnLetters_exit_true]
  · exact List.flatMap_congr fun k _ => columnLetters_right w k

include hnm in
/-- The window minor is the cut polynomial up to sign and a power of `T`. -/
theorem exists_sign_cutPolynomial :
    ∃ ε : ℤˣ, cutPolynomial w n = (ε : ℤ) •
      (T (∑ i : Fin (size w - n), ((diagram w (crossings w)).rankBefore (n + i + 1)
          ((diagram w (crossings w)).O ⟨n + i, by have := le_size w; omega⟩) : ℤ)) *
        ((diagram w (crossings w)).windowMinor
          (Nat.add_sub_cancel' (hnm.trans (le_size w))) (T (-1) : ℤ[T;T⁻¹])).det) := by
  set G := diagram w (crossings w)
  have hN := Nat.add_sub_cancel' (hnm.trans (le_size w))
  obtain ⟨ε, hε⟩ := G.exists_sign_det_sub_timeMat (R := ℤ[T;T⁻¹]) hN
    (isCutWindow_diagram w hnm) tUnit⁻¹
  refine ⟨ε, ?_⟩
  rw [tUnit_inv_val] at hε
  rw [strandIncl_transpose_mul_eq_cutShift w hnm] at hε
  have hword : G.windowWord n (size w - n) =
      (cutLetters w n).filterMap (letterOfNat G.braidStrands) := by
    have h := flatMap_drop_columnLetters w hnm
    rw [← h, Diagram.windowWord, List.take_of_length_le (by simp), List.filterMap_flatMap]
    rfl
  have hb : ∀ b, b = m → (cutShift ℤ[T;T⁻¹] b n -
      timeMat tUnit⁻¹ ((cutLetters w n).filterMap (letterOfNat b))).det = cutPolynomial w n := by
    rintro _ rfl
    rfl
  rw [hword, hb _ (braidStrands_diagram w)] at hε
  rw [hε]
  congr 2
  rw [inv_inv, tUnit_val]
  simp only [T_pow, mul_one]
  exact prod_T _

include hnm in
/-- The exponent of the crossings from the column `n` on, by the positions of the jumps. -/
theorem cutExponent_eq :
    cutExponent w n = windowSum w n - 2 * ∑ i : Fin (size w - n),
      ((diagram w (crossings w)).rankBefore (n + i + 1)
        ((diagram w (crossings w)).O ⟨n + i, by have := le_size w; omega⟩) : ℤ) := by
  set G := diagram w (crossings w)
  have h := flatMap_drop_columnLetters w hnm
  have key : ∀ cols : List (Fin (size w)),
      (((cols.flatMap G.columnLetters).countP fun l => l.2 = true : ℕ) : ℤ) -
          ((cols.flatMap G.columnLetters).countP fun l => l.2 = false : ℕ) =
        (cols.map fun i : Fin (size w) =>
          (G.rankBefore i (G.X i) : ℤ) - G.rankBefore (i + 1) (G.O i)).sum := by
    intro cols
    induction cols with
    | nil => simp
    | cons i cols ih =>
      rw [List.flatMap_cons, List.countP_append, List.countP_append, List.map_cons,
        List.sum_cons, ← ih, ← G.countP_columnLetters]
      push_cast
      ring
  have hlen : n + (size w - n) = size w := Nat.add_sub_cancel' (hnm.trans (le_size w))
  have hdrop : (List.finRange (size w)).drop n =
      List.ofFn fun i : Fin (size w - n) => (⟨n + i, by omega⟩ : Fin (size w)) :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have hwin : windowSum w n = ∑ i : Fin (size w - n),
      ((G.rankBefore (n + i) (G.X ⟨n + i, by omega⟩) : ℤ) +
        G.rankBefore (n + i + 1) (G.O ⟨n + i, by omega⟩)) := by
    rw [windowSum, ← (Fin.castOrderIso hlen).toEquiv.sum_comp, Fin.sum_univ_add]
    rw [sum_eq_zero fun (i : Fin n) _ => if_neg (by simp), zero_add]
    exact sum_congr rfl fun i _ => if_pos (by simp)
  rw [cutExponent, ← h, key, hdrop, List.map_ofFn, List.sum_ofFn, hwin, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring

variable (hn : 0 < n) (x₀ : Perm (Fin (n + 1)))

include hn in
/-- **The Euler characteristic of the outer states.** -/
theorem exists_outerEuler_eq :
    ∃ K : ℤ, ∀ w : List (Fin (m - 1) × Bool), ∃ (ε : ℤˣ) (c : ℤ),
      2 * c = Fintype.card (axisDiagram w hnm (crossings w) e).Component + K + cutExponent w n ∧
      outerEuler w hnm e x₀ = (ε : ℤ) •
        (T c * (1 - T (-1)) ^ (size w - n) * cutPolynomial w n) := by
  obtain ⟨K, hK⟩ := exists_two_mul_totalAlexander_lift hnm e hn x₀
  refine ⟨K, fun w => ?_⟩
  have hms := le_size w
  set D := axisDiagram w hnm (crossings w) e
  set G := diagram w (crossings w)
  set S := axisSplit w hnm
  have hnS : n ≤ size w := hnm.trans hms
  let R : Perm (Fin (size w - n + 1)) → ℕ := fun v => ∑ i : Fin (size w - n + 1),
    G.rankBefore (outerLine n i) ⟨(v i : ℕ), by omega⟩
  set C : ℤ := D.totalAlexander (S.lift x₀ 1) + R 1 with hC
  have hA : ∀ v, D.totalAlexander (S.lift x₀ v) = C - R v := fun v => by
    have h1 := hK w v
    have h2 := hK w 1
    simp only [R, Nat.cast_sum, hC]
    linarith
  obtain ⟨η, hη⟩ : ∃ η : ℤˣ, ∀ v, (D.maslov (S.lift x₀ v)).negOnePow = η * Perm.sign v := by
    refine ⟨(-1) ^ (size w + 2 + 1) * Perm.sign D.O *
      Perm.sign (fuseLift S.col S.base x₀), fun v => ?_⟩
    rw [D.negOnePow_maslov, S.lift_eq', fuseLift, map_mul, Perm.viaFintypeEmbedding_sign]
    simp only [mul_assoc]
  have hN : n + (size w - n) = size w := Nat.add_sub_cancel' (hnm.trans hms)
  set u : ℤ[T;T⁻¹] := T (-1) with hu
  let M : Matrix (Fin (size w - n + 1)) (Fin (size w - n + 1)) ℤ[T;T⁻¹] :=
    Matrix.of fun i j => u ^ G.rankBefore (outerLine n i) ⟨(j : ℕ), by omega⟩
  have hsum : outerEuler w hnm e x₀ = (η : ℤ) • (T C * M.det) := by
    rw [← Matrix.det_transpose, Matrix.det_apply, mul_sum, smul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [hη, hA, Units.smul_def, mul_smul_comm, smul_smul, Units.val_mul]
    congr 1
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    rw [prod_pow_eq_pow_sum, hu, T_pow, ← T_add]
    congr 1
    simp only [R, Nat.cast_sum]
    ring
  have hrot : M.submatrix (finRotate (size w - n + 1)) id =
      Matrix.of fun i j : Fin (size w - n + 1) =>
        u ^ G.rankBefore (n + i) ⟨(j : ℕ), by omega⟩ := by
    ext i j
    simp only [Matrix.submatrix_apply, id, M, Matrix.of_apply]
    congr 1
    rcases Fin.eq_castSucc_or_eq_last i with ⟨i, rfl⟩ | rfl
    · rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i), outerLine,
        if_neg (Nat.succ_ne_zero _), Fin.val_castSucc,
        show (i : ℕ) + 1 + n - 1 = n + i by omega]
    · rw [finRotate_last, Fin.val_zero, outerLine, if_pos rfl, Fin.val_last, hN]
      unfold Diagram.rankBefore
      rw [G.rowsBefore_grid]
  have hdet := congrArg Matrix.det hrot
  rw [Matrix.det_permute, G.det_pow_rankBefore_window hN hn] at hdet
  obtain ⟨ε, hε⟩ := exists_sign_cutPolynomial w hnm
  set π : ℤ := ∑ i : Fin (size w - n),
    (G.rankBefore (n + i + 1) (G.O ⟨n + i, by omega⟩) : ℤ) with hπ
  refine ⟨η * Perm.sign (finRotate (size w - n + 1)) * ε * (-1) ^ (size w - n), C - π, ?_, ?_⟩
  · have h2 := hK w 1
    have h3 := cutExponent_eq w hnm
    simp only [R, Nat.cast_sum, hC, hπ]
    linarith
  · rw [hsum, hε]
    have hs : ((Perm.sign (finRotate (size w - n + 1)) : ℤˣ) : ℤ[T;T⁻¹]) *
        ((Perm.sign (finRotate (size w - n + 1)) : ℤˣ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have he : ((ε : ℤ) : ℤ[T;T⁻¹]) * ((ε : ℤ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hT : (T (C - π) : ℤ[T;T⁻¹]) * T π = T C := by rw [← T_add, sub_add_cancel]
    have hm1 : ((-1 : ℤ[T;T⁻¹]) ^ (size w - n)) * (1 - u) ^ (size w - n) =
        (u - 1) ^ (size w - n) := by
      rw [← mul_pow]; congr 1; ring
    simp only [zsmul_eq_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hdet ⊢
    linear_combination ((η : ℤ) : ℤ[T;T⁻¹]) * T C *
        ((Perm.sign (finRotate (size w - n + 1)) : ℤˣ) : ℤ[T;T⁻¹]) * hdet -
      ((η : ℤ) : ℤ[T;T⁻¹]) * T C * M.det * hs -
      ((η : ℤ) : ℤ[T;T⁻¹]) * ((Perm.sign (finRotate (size w - n + 1)) : ℤˣ) : ℤ[T;T⁻¹]) *
        (G.windowMinor hN u).det *
        (T C * hm1 + ((-1 : ℤ[T;T⁻¹]) ^ (size w - n)) * (1 - u) ^ (size w - n) *
          (T (C - π) * T π * he + hT))

include hnm in
/-- **The cut polynomial is a unit at one** when every component runs through a cut position. -/
theorem isUnit_eval_cutPolynomial
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k))) :
    IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1 (cutPolynomial w n)) := by
  set G := diagram w (crossings w)
  set φ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  have hφ : ∀ k : ℤ, φ (T k) = 1 := fun k => by
    rw [LaurentPolynomial.eval₂_T, _root_.one_zpow, Units.val_one]
  obtain ⟨ε, hε⟩ := exists_sign_cutPolynomial w hnm
  rw [hε, map_zsmul, map_mul, hφ, one_mul, RingHom.map_det, zsmul_eq_mul, Int.cast_id]
  refine (Units.isUnit ε).mul ?_
  have hN := Nat.add_sub_cancel' (hnm.trans (le_size w))
  have hmap : φ.mapMatrix (G.windowMinor hN (T (-1) : ℤ[T;T⁻¹])) = G.windowMinor hN (1 : ℤ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Diagram.windowMinor,
      Matrix.submatrix_apply, Diagram.jumpMatrix, Matrix.of_apply, Diagram.strandVec, map_sub,
      apply_ite φ, map_pow, hφ, map_zero]
  rw [hmap]
  refine G.isUnit_det_windowMinor_one hN (fun c hc => ?_) fun c => ?_
  · obtain ⟨d, rfl⟩ := (colIdx w).surjective c
    rw [diagram_X]
    by_contra h
    obtain ⟨k, hk, hx⟩ := (rowIdx_ge_iff w hnm _).1 (not_lt.1 h)
    have : d = .left k := by rw [← colX_rowX w (crossings w) d, hx, colX]
    rw [this, colIdx_left_val] at hc
    omega
  · obtain ⟨k, hk, hck⟩ := hcut c
    have h : G.next.SameCycle c (colIdx w (.left k)) := Quotient.exact hck
    obtain ⟨t, ht⟩ := h.exists_nat_pow_eq
    exact ⟨t, by rw [ht, colIdx_left_val]; exact hk⟩

include hn in
/-- The Euler characteristic of the outer states does not vanish. -/
theorem outerEuler_ne_zero
    (hcut : ∀ c, ∃ k : Fin m, (k : ℕ) < n ∧
      (diagram w (crossings w)).comp c = (diagram w (crossings w)).comp (colIdx w (.left k))) :
    outerEuler w hnm e x₀ ≠ 0 := by
  obtain ⟨K, hK⟩ := exists_outerEuler_eq hnm e hn x₀
  obtain ⟨ε, c, -, hc⟩ := hK w
  rw [hc, zsmul_eq_mul]
  have hT : (T c : ℤ[T;T⁻¹]) ≠ 0 := (isUnit_T c).ne_zero
  have h1 := one_sub_T_ne_zero
  have hQ : cutPolynomial w n ≠ 0 := fun h => by
    have := isUnit_eval_cutPolynomial w hnm hcut
    rw [h, map_zero] at this
    exact not_isUnit_zero this
  exact mul_ne_zero ((Units.isUnit ε).map (Int.castRingHom ℤ[T;T⁻¹])).ne_zero
    (mul_ne_zero (mul_ne_zero hT (pow_ne_zero _ h1)) hQ)

include hnm in
/-- A word on the cut strands appended multiplies the cut polynomial by a monomial. -/
theorem cutPolynomial_append (v : List (Fin (m - 1) × Bool))
    (hv : ∀ l ∈ v, (l.1 : ℕ) + 1 < n) :
    ∃ ε : ℤˣ, cutPolynomial (w ++ v) n = (ε : ℤ) •
      (T (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
        (Braid.BraidGroup.mk m (FreeGroup.mk v)))) * cutPolynomial w n) ∧
      cutExponent (w ++ v) n = cutExponent w n + Multiplicative.toAdd
        (Braid.BraidGroup.exponentSum m (Braid.BraidGroup.mk m (FreeGroup.mk v))) := by
  set E := Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
    (Braid.BraidGroup.mk m (FreeGroup.mk v)))
  have hid : ∀ l : List (Fin (m - 1) × Bool),
      (l.map fun a => (a.1.val, a.2)).filterMap (letterOfNat m) = l := fun l => by
    rw [List.filterMap_map]
    exact (List.filterMap_congr fun a _ => by simp [letterOfNat]).trans List.filterMap_some
  have hup : (untwist m).filterMap (letterOfNat m) = upWord m m := by
    rw [untwist, upWord, ← List.map_coe_finRange_eq_range, ← List.map_reverse, List.flatMap_map]
  obtain ⟨tail, htail⟩ : ∃ tail, ∀ w' : List (Fin (m - 1) × Bool),
      (cutLetters w' n).filterMap (letterOfNat m) = tail ++ w' ++ upWord m m :=
    ⟨_, fun w' => by rw [cutLetters, List.filterMap_append, List.filterMap_append, hid, hup]⟩
  refine ⟨if Even E then 1 else -1, ?_, ?_⟩
  · rw [cutPolynomial, cutPolynomial, htail, htail, ← List.append_assoc tail w v,
      det_cutShift_sub_timeMat_twist _ hnm (tail ++ w) v hv, zsmul_eq_mul, ← mul_assoc]
    congr 1
    rcases Int.even_or_odd E with hE | hE
    · rw [if_pos hE, hE.neg_zpow, _root_.inv_zpow', tUnit_zpow_val]
      simp
    · rw [if_neg (Int.not_even_iff_odd.2 hE), hE.neg_zpow, _root_.inv_zpow',
        Units.val_neg, tUnit_zpow_val]
      simp
  · simp only [E, cutExponent, cutLetters, List.map_append, List.countP_append, List.countP_map,
      Braid.BraidGroup.toAdd_exponentSum_mk, Function.comp_def]
    push_cast
    ring

include hn in
/-- **How a twist moves the place.**  See the module docstring. -/
theorem two_mul_place_append (v : List (Fin (m - 1) × Bool))
    (hv : ∀ l ∈ v, (l.1 : ℕ) + 1 < n) {ε δ : ℤˣ} {s s' : ℤ}
    (hs : outerEuler w hnm e x₀ = (ε : ℤ) • (T s * (1 - T (-1)) ^ (size w - n)))
    (hs' : outerEuler (w ++ v) hnm e x₀ =
      (δ : ℤ) • (T s' * (1 - T (-1)) ^ (size (w ++ v) - n))) :
    2 * s' - Fintype.card (axisDiagram (w ++ v) hnm (crossings (w ++ v)) e).Component =
      2 * s - Fintype.card (axisDiagram w hnm (crossings w) e).Component -
        Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
          (Braid.BraidGroup.mk m (FreeGroup.mk v))) := by
  obtain ⟨K, hK⟩ := exists_outerEuler_eq hnm e hn x₀
  have key : ∀ (w' : List (Fin (m - 1) × Bool)) (ε' : ℤˣ) (s : ℤ),
      outerEuler w' hnm e x₀ = (ε' : ℤ) • (T s * (1 - T (-1)) ^ (size w' - n)) →
      ∃ (ζ : ℤˣ) (c : ℤ),
        2 * c = Fintype.card (axisDiagram w' hnm (crossings w') e).Component + K +
          cutExponent w' n ∧
        cutPolynomial w' n = (ζ : ℤ) • T (s - c) := by
    intro w' ε' s h
    obtain ⟨η, c, hc, hE⟩ := hK w'
    refine ⟨η * ε', c, hc, ?_⟩
    have h1 : (1 - T (-1) : ℤ[T;T⁻¹]) ^ (size w' - n) ≠ 0 := pow_ne_zero _ one_sub_T_ne_zero
    rw [hE] at h
    simp only [zsmul_eq_mul, Units.val_mul, Int.cast_mul] at h ⊢
    refine mul_left_cancel₀ h1 (mul_left_cancel₀ (isUnit_T c).ne_zero ?_)
    have he : ((η : ℤ) : ℤ[T;T⁻¹]) * ((η : ℤ) : ℤ[T;T⁻¹]) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
    have hT : (T c : ℤ[T;T⁻¹]) * T (s - c) = T s := by rw [← T_add, add_sub_cancel]
    linear_combination ((η : ℤ) : ℤ[T;T⁻¹]) * h -
      T c * (1 - T (-1)) ^ (size w' - n) * cutPolynomial w' n * he -
      ((η : ℤ) : ℤ[T;T⁻¹]) * ((ε' : ℤ) : ℤ[T;T⁻¹]) * (1 - T (-1)) ^ (size w' - n) * hT
  obtain ⟨a, c, hc, hP⟩ := key w ε s hs
  obtain ⟨b, c', hc', hP'⟩ := key (w ++ v) δ s' hs'
  obtain ⟨z, hz, hexp⟩ := cutPolynomial_append w hnm v hv
  rw [hP, hP', mul_smul_comm, smul_smul, ← T_add, ← Units.val_mul] at hz
  have := eq_of_smul_T_eq hz
  linarith

end Grid.BraidGrid

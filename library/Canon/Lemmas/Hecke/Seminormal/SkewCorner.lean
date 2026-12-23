/-
The corner of the Hecke algebra cut out by the sign idempotent of the last strands.
-/
import Canon.Lemmas.Hecke.Seminormal.Skew
import Canon.Lemmas.Hecke.Seminormal.SkewSign
import Canon.Lemmas.Hecke.Seminormal.SignIdem

/-!
# The corner of the sign idempotent of the last strands

Let `ε` be an element of the Hecke algebra on `n` strands on which every generator acts by
`-1` from the left (for instance the sign idempotent), and let `e` be its image in the Hecke
algebra on `m + n` strands under the shift map, so that `e` lives on the last `n` strands.
In the seminormal matrices on standard tableaux with `m + n` cells:

* `HeckeAlgebraB.ContentRep.seminormalRep_shift_mul_eq`: on the tableaux with given first
  `m` cells and given shape, the matrix of `e` has rank at most one (all its `2 × 2` minors
  with rows in such a class vanish);
* `HeckeAlgebraB.ContentRep.tailBox_fst_injective_of_seminormalRep_shift_ne_zero`: the rows of
  the non-zero entries are tableaux whose last `n` cells lie in pairwise different rows;
* `HeckeAlgebraB.ContentRep.exists_incl_mul_shift_eq`: for every element `x` of the Hecke
  algebra on `m + n` strands there is an element `y` of the Hecke algebra on the first `m`
  strands such that `e * x * e` and `y * e` have the same seminormal matrix entries in all the
  blocks of shapes with at most `n` rows;
* `HeckeAlgebraB.ContentRep.exists_incl_mul_shift_signIdem`: the same for the sign idempotent
  of the last `n` strands.
-/

namespace HeckeAlgebraB

namespace ContentRep

open TensorRep YoungDiagram

variable {R : Type*} [CommRing R] {t : Rˣ} {m n : ℕ} (ht : Admissible t)
  {ε : HeckeAlgebraB R ((t : R) - 1) t n}

/-- If every generator acts by `-1` on `ε` from the left, every generator of the last strands
acts by `-1` on the image of `ε` under the shift map. -/
theorem T_mul_shift_of_le (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε)
    (i : Fin (m + n - 1)) (hi : m ≤ i.val) :
    T ((t : R) - 1) (t : R) i * shift ((t : R) - 1) (t : R) m ε =
      -shift ((t : R) - 1) (t : R) m ε := by
  have hlt : i.val - m < n - 1 := by
    have := i.isLt
    omega
  have h1 : i = shiftIdx m (⟨i.val - m, hlt⟩ : Fin (n - 1)) :=
    Fin.ext (by simp only [shiftIdx_val]; omega)
  rw [h1, ← shift_T, ← map_mul, hε, map_neg]

/-- The columns of the seminormal matrix of the image of `ε` under the shift map are vectors on
which the generators of the last strands act by `-1`. -/
theorem isSkewSign_seminormalRep_shift
    (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε) (V : Std (m + n)) :
    IsSkewSign ht m fun U =>
      seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U V := by
  refine isSkewSign_col ht (fun i hi => ?_) V
  rw [← map_mul, T_mul_shift_of_le hε i hi, map_neg]

/-- **Rank at most one.** In the seminormal matrix of the image of `ε` under the shift map,
the `2 × 2` minors with rows at two tableaux with the same first `m` cells and the same shape
vanish. -/
theorem seminormalRep_shift_mul_eq (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε)
    {U U' : Std (m + n)} (htake : U.take n = U'.take n) (hshape : U.shape = U'.shape)
    (V V' : Std (m + n)) :
    seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U V *
        seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U' V' =
      seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U V' *
        seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U' V :=
  (isSkewSign_seminormalRep_shift ht hε V).mul_eq_mul_of_shape_eq
    (isSkewSign_seminormalRep_shift ht hε V') hshape
    fun j hj => congrArg (fun P : Std m => P.box ⟨j.val, hj⟩) htake

/-- The rows of the non-zero entries of the seminormal matrix of the image of `ε` under the
shift map are tableaux whose last `n` cells lie in pairwise different rows. -/
theorem tailBox_fst_injective_of_seminormalRep_shift_ne_zero
    (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε) {U V : Std (m + n)}
    (h : seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) U V ≠ 0) :
    Function.Injective fun j => (U.tailBox m j).1 :=
  (isSkewSign_seminormalRep_shift ht hε V).isSkewSupported.tailBox_fst_injective h

/-- **The corner of the image of `ε`.** Let every generator act by `-1` on `ε` from the left,
and let `e` be the image of `ε` in the Hecke algebra on `m + n` strands under the shift map. For
every element `x` of the Hecke algebra on `m + n` strands there is an element `y` of the Hecke
algebra on `m` strands such that the seminormal matrices of `e * x * e` and of `y * e` have the
same entries in the rows of all tableaux whose shape has at most `n` rows. -/
theorem exists_incl_mul_shift_eq (hε : ∀ i : Fin (n - 1), T ((t : R) - 1) (t : R) i * ε = -ε)
    (x : HeckeAlgebraB R ((t : R) - 1) t (m + n)) :
    ∃ y : HeckeAlgebraB R ((t : R) - 1) t m, ∀ U W : Std (m + n), U.shape.colLen 0 ≤ n →
      seminormalRep ht (m + n)
          (shift ((t : R) - 1) (t : R) m ε * x * shift ((t : R) - 1) (t : R) m ε) U W =
        seminormalRep ht (m + n)
          (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) y *
            shift ((t : R) - 1) (t : R) m ε) U W := by
  classical
  set E := seminormalRep ht (m + n) (shift ((t : R) - 1) (t : R) m ε) with hE
  set X := seminormalRep ht (m + n) x with hX
  have hEκ : ∀ U V : Std (m + n), E U V = if U.take n = V.take n then
      skewEntry ht ε (V.take n) (U.tailContent m) (V.tailContent m) else 0 :=
    fun U V => seminormalRep_shift_apply ht ε U V
  have hE0 : ∀ U V : Std (m + n), E U V ≠ 0 → U.take n = V.take n := by
    intro U V h
    by_contra hne
    exact h (by rw [hEκ, if_neg hne])
  have hEs : ∀ U V : Std (m + n), E U V ≠ 0 → U.shape = V.shape := by
    intro U V h
    by_contra hne
    exact h (seminormalRep_apply_of_shape_ne ht _ U V hne)
  have hEr : ∀ U V : Std (m + n), E U V ≠ 0 → Function.Injective fun j => (U.tailBox m j).1 :=
    fun U V h => tailBox_fst_injective_of_seminormalRep_shift_ne_zero ht hε h
  let c : Std m → Std m → R := fun P P' => ∑ V : Std (m + n), ∑ V' : Std (m + n),
    if V.take n = P ∧ V'.take n = P' ∧ V.shape.colLen 0 ≤ n then
      X V V' * skewEntry ht ε P (V'.tailContent m) (V.tailContent m) else 0
  obtain ⟨y, hy⟩ := (mem_range_seminormalRep ht
    (Matrix.of fun P P' : Std m => if P.shape = P'.shape then c P P' else 0)).2
    (fun P P' h => if_neg h)
  have hy' : ∀ P P' : Std m,
      seminormalRep ht m y P P' = if P.shape = P'.shape then c P P' else 0 :=
    fun P P' => congrFun (congrFun hy P) P'
  refine ⟨y, fun U W hU => ?_⟩
  have hL : seminormalRep ht (m + n)
      (shift ((t : R) - 1) (t : R) m ε * x * shift ((t : R) - 1) (t : R) m ε) U W =
        ∑ V : Std (m + n), ∑ V' : Std (m + n), E U V * X V V' * E V' W := by
    rw [map_mul, map_mul, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hR : seminormalRep ht (m + n)
      (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) y *
        shift ((t : R) - 1) (t : R) m ε) U W =
        ∑ V : Std (m + n), (if U.tailBox m = V.tailBox m then
          (if (U.take n).shape = (V.take n).shape then c (U.take n) (V.take n) else 0)
          else 0) * E V W := by
    rw [map_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [seminormalRep_incl_add, hy']
  rw [hL, hR]
  by_cases hPP : (U.take n).shape = (W.take n).shape
  · -- the right side has one non-zero term
    have hR' : ∑ V : Std (m + n), (if U.tailBox m = V.tailBox m then
          (if (U.take n).shape = (V.take n).shape then c (U.take n) (V.take n) else 0)
          else 0) * E V W =
        c (U.take n) (W.take n) *
          skewEntry ht ε (U.take n) (U.tailContent m) (W.tailContent m) := by
      rw [Finset.sum_eq_single (U.replaceTake (W.take n) hPP.symm)]
      · rw [Std.tailBox_replaceTake, if_pos rfl, Std.take_replaceTake, if_pos hPP, hEκ,
          Std.take_replaceTake, if_pos rfl, Std.tailContent_replaceTake,
          skewEntry_congr ht ε hPP.symm]
      · intro V _ hV
        by_cases h1 : U.tailBox m = V.tailBox m
        · by_cases h2 : V.take n = W.take n
          · exfalso
            refine hV (Std.ext_take_tailBox ?_ ?_)
            · rw [Std.take_replaceTake, h2]
            · rw [Std.tailBox_replaceTake, h1]
          · rw [hEκ V W, if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hR', Finset.sum_mul]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun V' _ => ?_
    by_cases hV : V.take n = U.take n
    swap
    · rw [hEκ U V, if_neg (fun h => hV h.symm), zero_mul, zero_mul,
        if_neg (fun h => hV h.1), zero_mul]
    by_cases hV' : V'.take n = W.take n
    swap
    · rw [hEκ V' W, if_neg hV', mul_zero, if_neg (fun h => hV' h.2.1), zero_mul]
    by_cases hX0 : X V V' = 0
    · rw [hX0, mul_zero, zero_mul, zero_mul, ite_self, zero_mul]
    have hVV' : V.shape = V'.shape := by
      by_contra hne
      exact hX0 (seminormalRep_apply_of_shape_ne ht x V V' hne)
    -- the tableaux `V'` and `W` with their first cells replaced by those of `U`
    have hP' : (U.take n).shape = (V'.take n).shape := hPP.trans (congrArg Std.shape hV'.symm)
    have hB : E (V'.replaceTake (U.take n) hP') (W.replaceTake (U.take n) hPP) =
        skewEntry ht ε (U.take n) (V'.tailContent m) (W.tailContent m) := by
      rw [hEκ, Std.take_replaceTake, Std.take_replaceTake, if_pos rfl,
        Std.tailContent_replaceTake, Std.tailContent_replaceTake]
    have hB' : E V' W = skewEntry ht ε (U.take n) (V'.tailContent m) (W.tailContent m) := by
      rw [hEκ, if_pos hV', skewEntry_congr ht ε hPP.symm]
    have hC : E (V'.replaceTake (U.take n) hP') V =
        skewEntry ht ε (U.take n) (V'.tailContent m) (V.tailContent m) := by
      rw [hEκ, Std.take_replaceTake, if_pos hV.symm, Std.tailContent_replaceTake, hV]
    have hD : E U (W.replaceTake (U.take n) hPP) =
        skewEntry ht ε (U.take n) (U.tailContent m) (W.tailContent m) := by
      rw [hEκ, Std.take_replaceTake, if_pos rfl, Std.tailContent_replaceTake]
    rw [hB', ← hB, ← hC, ← hD]
    by_cases hUV : U.shape = V.shape
    · have hcol : V.shape.colLen 0 ≤ n := hUV ▸ hU
      rw [if_pos ⟨hV, hV', hcol⟩]
      have hminor := seminormalRep_shift_mul_eq ht hε
        (U := U) (U' := V'.replaceTake (U.take n) hP')
        (by rw [Std.take_replaceTake]) (by rw [Std.shape_replaceTake, hUV, hVV'])
        V (W.replaceTake (U.take n) hPP)
      linear_combination X V V' * hminor
    · have hA0 : E U V = 0 := seminormalRep_apply_of_shape_ne ht _ U V hUV
      rw [hA0, zero_mul, zero_mul]
      by_cases hcol : V.shape.colLen 0 ≤ n
      · rw [if_pos ⟨hV, hV', hcol⟩]
        by_contra hne
        have hne' : E (V'.replaceTake (U.take n) hP') V *
            E U (W.replaceTake (U.take n) hPP) ≠ 0 := by
          intro h0
          exact hne (by rw [mul_assoc, h0, mul_zero])
        have h1 := hEr _ _ (left_ne_zero_of_mul hne')
        have h2 := hEr _ _ (right_ne_zero_of_mul hne')
        have h3 : (V'.replaceTake (U.take n) hP').shape.colLen 0 ≤ n := by
          rw [Std.shape_replaceTake, ← hVV']
          exact hcol
        have h4 := (Std.shape_eq_iff_of_tailBox_injective h2 hU h1 h3).2
          (by rw [Std.take_replaceTake])
        rw [Std.shape_replaceTake, ← hVV'] at h4
        exact hUV h4
      · rw [if_neg (fun h => hcol h.2.2), zero_mul]
  · -- both sides vanish
    have hR' : ∑ V : Std (m + n), (if U.tailBox m = V.tailBox m then
          (if (U.take n).shape = (V.take n).shape then c (U.take n) (V.take n) else 0)
          else 0) * E V W = 0 := by
      refine Finset.sum_eq_zero fun V _ => ?_
      by_cases h2 : V.take n = W.take n
      · rw [h2, if_neg hPP, ite_self, zero_mul]
      · rw [hEκ V W, if_neg h2, mul_zero]
    rw [hR']
    refine Finset.sum_eq_zero fun V _ => Finset.sum_eq_zero fun V' _ => ?_
    by_contra hne
    have hA : E U V ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hXne : X V V' ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hB : E V' W ≠ 0 := right_ne_zero_of_mul hne
    have hVV' : V.shape = V'.shape := by
      by_contra hs
      exact hXne (seminormalRep_apply_of_shape_ne ht x V V' hs)
    have h3 : V'.shape.colLen 0 ≤ n := by
      rw [← hVV', ← hEs U V hA]
      exact hU
    have h4 := (Std.shape_eq_iff_of_tailBox_injective (hEr U V hA) hU (hEr V' W hB) h3).1
      ((hEs U V hA).trans hVV')
    rw [hE0 V' W hB] at h4
    exact hPP h4

/-- **The corner of the sign idempotent of the last strands.** Let `e` be the image, in the
Hecke algebra on `m + n` strands, of the sign idempotent of the Hecke algebra on the last `n`
strands. For every element `x` of the Hecke algebra on `m + n` strands there is an element `y`
of the Hecke algebra on `m` strands such that the seminormal matrices of `e * x * e` and of
`y * e` have the same entries in the rows of all tableaux whose shape has at most `n` rows. -/
theorem exists_incl_mul_shift_signIdem (x : HeckeAlgebraB R ((t : R) - 1) t (m + n)) :
    ∃ y : HeckeAlgebraB R ((t : R) - 1) t m, ∀ U W : Std (m + n), U.shape.colLen 0 ≤ n →
      seminormalRep ht (m + n)
          (shift ((t : R) - 1) (t : R) m (signIdem ht n) * x *
            shift ((t : R) - 1) (t : R) m (signIdem ht n)) U W =
        seminormalRep ht (m + n)
          (incl ((t : R) - 1) (t : R) (Nat.le_add_right m n) y *
            shift ((t : R) - 1) (t : R) m (signIdem ht n)) U W :=
  exists_incl_mul_shift_eq ht (T_mul_signIdem ht) x

end ContentRep

end HeckeAlgebraB

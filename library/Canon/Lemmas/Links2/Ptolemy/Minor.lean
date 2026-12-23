/-
The Ptolemy relation for determinants of initial columns.
-/
import Canon.Published2.Ptolemy.Coordinates
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Published2.Ptolemy

open Matrix

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The determinant of the matrix whose columns are the first `n` members of a list of vectors. -/
def listDet (l : List (Fin n → R)) : R :=
  (Matrix.of fun r j : Fin n => l.getD j 0 r).det

/-- Two neighbouring columns may be exchanged at the cost of a sign. -/
theorem listDet_swap (l r : List (Fin n → R)) (x y : Fin n → R) (h : l.length + 1 < n) :
    listDet (l ++ x :: y :: r) = -listDet (l ++ y :: x :: r) := by
  have hne : (⟨l.length, by omega⟩ : Fin n) ≠ ⟨l.length + 1, h⟩ := by simp
  have h1 := Matrix.det_permute' (Equiv.swap (⟨l.length, by omega⟩ : Fin n) ⟨l.length + 1, h⟩)
    (Matrix.of fun r' j : Fin n => (l ++ y :: x :: r).getD j 0 r')
  rw [Equiv.Perm.sign_swap hne] at h1
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h1
  rw [listDet, listDet, ← h1]
  congr 1
  ext r' j
  simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
  by_cases h0 : j = ⟨l.length, by omega⟩
  · subst h0
    rw [Equiv.swap_apply_left, List.getD_append_right _ _ _ _ le_rfl,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  by_cases h2 : j = ⟨l.length + 1, h⟩
  · subst h2
    rw [Equiv.swap_apply_right, List.getD_append_right _ _ _ _ le_rfl,
      List.getD_append_right _ _ _ _ (by simp)]
    simp
  rw [Equiv.swap_apply_of_ne_of_ne h0 h2]
  rcases lt_or_ge (j : ℕ) l.length with hj | hj
  · rw [List.getD_append _ _ _ _ hj, List.getD_append _ _ _ _ hj]
  · rw [List.getD_append_right _ _ _ _ hj, List.getD_append_right _ _ _ _ hj]
    obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) - l.length = m + 2 := ⟨j - l.length - 2, by
      have : (j : ℕ) ≠ l.length := fun e => h0 (Fin.ext e)
      have : (j : ℕ) ≠ l.length + 1 := fun e => h2 (Fin.ext e)
      omega⟩
    rw [hm]
    rfl

/-- A column may be moved past `m` others. -/
theorem listDet_move (l m r : List (Fin n → R)) (x : Fin n → R) (h : l.length + m.length < n) :
    listDet (l ++ x :: (m ++ r)) = (-1) ^ m.length * listDet (l ++ (m ++ x :: r)) := by
  induction m generalizing l with
  | nil => simp
  | cons y m ih =>
    have h1 := ih (l ++ [y]) (by simp at h ⊢; omega)
    simp only [List.append_assoc, List.singleton_append] at h1
    rw [List.cons_append, listDet_swap _ _ _ _ (by simp at h; omega), h1, List.length_cons,
      pow_succ]
    simp

/-- The three-term Plücker relation: `n - 2` fixed columns are completed by two of four vectors. -/
theorem listDet_plucker (L : List (Fin n → R)) (hL : L.length + 2 = n) (a b c d : Fin n → R) :
    listDet (L ++ [a, d]) * listDet (L ++ [b, c]) + listDet (L ++ [a, b]) * listDet (L ++ [c, d]) =
      listDet (L ++ [a, c]) * listDet (L ++ [b, d]) := by
  set M : (Fin n → R) → (Fin n → R) → Matrix (Fin n) (Fin n) R := fun x y =>
    Matrix.of fun r j => (L ++ [x, y]).getD j 0 r with hM
  set p : Fin n := ⟨L.length, by omega⟩ with hp
  set q : Fin n := ⟨L.length + 1, by omega⟩ with hq
  have hpq : p ≠ q := by simp [hp, hq]
  have hj (j : Fin n) (h1 : j ≠ p) (h2 : j ≠ q) : (j : ℕ) < L.length := by
    have h1' : (j : ℕ) ≠ L.length := fun e => h1 (Fin.ext e)
    have h2' : (j : ℕ) ≠ L.length + 1 := fun e => h2 (Fin.ext e)
    omega
  have colp (x y r) : M x y r p = x r := by
    simp only [hM, hp, Matrix.of_apply]
    rw [List.getD_append_right _ _ _ _ le_rfl]
    simp
  have colq (x y r) : M x y r q = y r := by
    simp only [hM, hq, Matrix.of_apply]
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp
  have colj (x y) (j : Fin n) (h1 : j ≠ p) (h2 : j ≠ q) (r) : M x y r j = L.getD j 0 r := by
    simp only [hM, Matrix.of_apply]
    rw [List.getD_append _ _ _ _ (hj j h1 h2)]
  have upp (x y z) : (M x y).updateCol p z = M z y := by
    ext r j
    by_cases h1 : j = p
    · subst h1; rw [Matrix.updateCol_self, colp]
    rw [Matrix.updateCol_ne h1]
    by_cases h2 : j = q
    · subst h2; rw [colq, colq]
    rw [colj _ _ _ h1 h2, colj _ _ _ h1 h2]
  have upq (x y z) : (M x y).updateCol q z = M x z := by
    ext r j
    by_cases h2 : j = q
    · subst h2; rw [Matrix.updateCol_self, colq]
    rw [Matrix.updateCol_ne h2]
    by_cases h1 : j = p
    · subst h1; rw [colp, colp]
    rw [colj _ _ _ h1 h2, colj _ _ _ h1 h2]
  have hD (x y) : listDet (L ++ [x, y]) = (M x y).det := rfl
  have hcr (x y z) : cramer (M x y) z p = (M z y).det := by rw [cramer_apply, upp]
  have hcr' (x y z) : cramer (M x y) z q = (M x z).det := by rw [cramer_apply, upq]
  have hswap (x y) : (M x y).det = -(M y x).det := by
    rw [← hD, ← hD, listDet_swap _ _ _ _ (by omega)]
  set f : (Fin n → R) →ₗ[R] R := LinearMap.proj p ∘ₗ cramer (M 0 d) with hf
  have hfz (z) : f z = (M z d).det := hcr 0 d z
  have h := congrArg f (mulVec_cramer (M b c) a)
  rw [show M b c *ᵥ cramer (M b c) a = ∑ j, cramer (M b c) a j • fun r => M b c r j by
    ext r; simp [Matrix.mulVec, dotProduct, mul_comm], map_sum, map_smul, hfz,
    Fintype.sum_eq_add p q hpq] at h
  · rw [map_smul, map_smul, hfz, hfz, hcr, hcr', funext (colp b c), funext (colq b c), hswap b a,
      smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    rw [hD, hD, hD, hD, hD, hD]
    linear_combination -h
  · rintro j ⟨h1, h2⟩
    rw [map_smul, hfz, Matrix.det_zero_of_column_eq h1 fun r => ?_, smul_zero]
    rw [colp, colj _ _ _ h1 h2, colj _ _ _ h1 h2]

/-- The members of a list that is put together from `m` lists. -/
theorem getD_flatten_ofFn {V : Type*} [Zero V] {m : ℕ} (t : Fin m → ℕ)
    (f : (i : Fin m) → Fin (t i) → V) (i : Fin m) (x : Fin (t i)) :
    (List.ofFn fun i => List.ofFn (f i)).flatten.getD
      (∑ l : Fin i, t (Fin.castLE i.2.le l) + x) 0 = f i x := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    refine Fin.cases (fun x => ?_) (fun i x => ?_) i x
    · have h0 : ∑ l : Fin ((0 : Fin (m + 1)) : ℕ), t (Fin.castLE (0 : Fin (m + 1)).2.le l) = 0 :=
        Fin.sum_univ_zero _
      rw [h0, zero_add, List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]
      simp
    · have h1 : ∑ l : Fin (i.succ : ℕ), t (Fin.castLE i.succ.2.le l) =
          t 0 + ∑ l : Fin i, t (Fin.castLE i.2.le l).succ := Fin.sum_univ_succ _
      rw [h1, List.getD_append_right _ _ _ _ (by simp; omega)]
      rw [← ih (fun i => t i.succ) (fun i => f i.succ) i x]
      congr 1
      simp
      omega

/-- The column of number `m` of a matrix. -/
def column (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (r : Fin n) : R :=
  if h : m < n then A r ⟨m, h⟩ else 0

/-- The list of the first `m` columns of a matrix. -/
def columns (A : Matrix (Fin n) (Fin n) R) (m : ℕ) : List (Fin n → R) :=
  List.ofFn fun x : Fin m => column A x

/-- The list of the first `m + 1` columns. -/
theorem columns_succ (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    columns A (m + 1) = columns A m ++ [column A m] := by
  rw [columns, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- The number of the first `m` columns. -/
theorem length_columns (A : Matrix (Fin n) (Fin n) R) (m : ℕ) : (columns A m).length = m := by
  simp [columns]

/-- The determinant of initial columns as the determinant of a list of vectors. -/
theorem minor_eq_listDet {k : ℕ} (A : Fin (k + 1) → Matrix (Fin n) (Fin n) R) (t : Fin (k + 1) → ℕ)
    (ht : ∑ i, t i = n) :
    minor A t ht = listDet (List.ofFn fun i => columns (A i) (t i)).flatten := by
  rw [minor, listDet]
  congr 1
  ext r j
  have hj : (j : ℕ) = ∑ l : Fin (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).1,
      t (Fin.castLE (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).1.2.le l) +
        (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).2 := by
    rw [← finSigmaFinEquiv_apply, Equiv.apply_symm_apply, Fin.val_cast]
  have h := getD_flatten_ofFn t (fun i x => column (A i) x)
    (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).1 (finSigmaFinEquiv.symm (Fin.cast ht.symm j)).2
  rw [← hj] at h
  refine Eq.trans ?_ (congrFun h r).symm
  rw [column, dif_pos]
  rfl

/-- The determinant of initial columns of four matrices. -/
theorem minor_four (A : Fin 4 → Matrix (Fin n) (Fin n) R) (t : Fin 4 → ℕ) (ht : ∑ i, t i = n) :
    minor (k := 3) A t ht = listDet (columns (A 0) (t 0) ++ (columns (A 1) (t 1) ++
      (columns (A 2) (t 2) ++ columns (A 3) (t 3)))) := by
  rw [minor_eq_listDet]
  simp [List.ofFn_succ]

/-- The **Ptolemy relation** for determinants of initial columns. -/
theorem minor_relation (A : Fin 4 → Matrix (Fin n) (Fin n) R) (α : Fin 4 → ℕ)
    (hα : ∑ i, α i + 2 = n) :
    let c i j h := minor (k := 3) A (edgePoint α hα i j h).1 (edgePoint α hα i j h).2.1
    c 0 3 (by decide) * c 1 2 (by decide) + c 0 1 (by decide) * c 2 3 (by decide) =
      c 0 2 (by decide) * c 1 3 (by decide) := by
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → List (Fin n → R), ∀ i, L i = columns (A i) (α i) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → Fin n → R, ∀ i, x i = column (A i) (α i) := ⟨_, fun _ => rfl⟩
  have hs (i) : columns (A i) (α i + 1) = L i ++ [x i] := by rw [columns_succ, hL, hx]
  have hlen (i) : (L i).length = α i := by rw [hL, length_columns]
  rw [Fin.sum_univ_four] at hα
  simp [minor_four, edgePoint, ← hL, hs]
  have e01 := listDet_move (L 0 ++ x 0 :: L 1) (L 2 ++ L 3) [] (x 1) (by simp [hlen]; omega)
  have e01' := listDet_move (L 0) (L 1 ++ (L 2 ++ L 3)) [x 1] (x 0) (by simp [hlen]; omega)
  have e02 := listDet_move (L 0 ++ x 0 :: (L 1 ++ L 2)) (L 3) [] (x 2) (by simp [hlen]; omega)
  have e02' := listDet_move (L 0) (L 1 ++ (L 2 ++ L 3)) [x 2] (x 0) (by simp [hlen]; omega)
  have e03' := listDet_move (L 0) (L 1 ++ (L 2 ++ L 3)) [x 3] (x 0) (by simp [hlen]; omega)
  have e12 := listDet_move (L 0 ++ (L 1 ++ x 1 :: L 2)) (L 3) [] (x 2) (by simp [hlen]; omega)
  have e12' := listDet_move (L 0 ++ L 1) (L 2 ++ L 3) [x 2] (x 1) (by simp [hlen]; omega)
  have e13' := listDet_move (L 0 ++ L 1) (L 2 ++ L 3) [x 3] (x 1) (by simp [hlen]; omega)
  have e23' := listDet_move (L 0 ++ (L 1 ++ L 2)) (L 3) [x 3] (x 2) (by simp [hlen]; omega)
  have hp := listDet_plucker (L 0 ++ (L 1 ++ (L 2 ++ L 3))) (by simp [hlen]; omega) (x 0) (x 1)
    (x 2) (x 3)
  simp [hlen] at e01 e01' e02 e02' e03' e12 e12' e13' e23' hp
  rw [e03', e12, e12', e01, e01', e23', e02, e02', e13']
  linear_combination (-1) ^ (α 1 + (α 2 + α 3)) * (-1) ^ α 3 * (-1) ^ (α 2 + α 3) * hp

/-- Initial columns may be changed by upper unitriangular column operations. -/
theorem minor_mul {k : ℕ} (A U : Fin (k + 1) → Matrix (Fin n) (Fin n) R)
    (h0 : ∀ i a b, b < a → U i a b = 0) (h1 : ∀ i a, U i a a = 1) (t : Fin (k + 1) → ℕ)
    (ht : ∑ i, t i = n) : minor (fun i => A i * U i) t ht = minor A t ht := by
  have hle (i) : t i ≤ n :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ht.le
  set e : Fin n ≃ (i : Fin (k + 1)) × Fin (t i) :=
    (finCongr ht.symm).trans finSigmaFinEquiv.symm with he
  obtain ⟨S, hS⟩ : ∃ S : Fin (k + 1) → ℕ, ∀ j : Fin n, (j : ℕ) = S (e j).1 + (e j).2 :=
    ⟨fun i => ∑ l : Fin i, t (Fin.castLE i.2.le l), fun j => by
      rw [← finSigmaFinEquiv_apply, he]
      simp⟩
  set B : Matrix (Fin n) (Fin n) R := fun a b =>
    if (e a).1 = (e b).1 then U (e b).1 (Fin.castLE (hle _) (e a).2) (Fin.castLE (hle _) (e b).2)
    else 0 with hB
  have hBdet : B.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hB, h1]
    · intro a b hab
      simp only [hB]
      split_ifs with h
      · refine h0 _ _ _ (Fin.lt_def.2 ?_)
        have hab' : (b : ℕ) < a := hab
        rw [hS a, hS b, congrArg S h] at hab'
        simpa using hab'
      · rfl
  have hmul : minor (fun i => A i * U i) t ht = ((Matrix.of fun r j =>
    A (e j).1 r (Fin.castLE (hle _) (e j).2)) * B).det := by
    rw [minor]
    congr 1
    ext r b
    change (A (e b).1 * U (e b).1) r (Fin.castLE (hle _) (e b).2) = ∑ a, A (e a).1 r
      (Fin.castLE (hle _) (e a).2) * (if (e a).1 = (e b).1 then
        U (e b).1 (Fin.castLE (hle _) (e a).2) (Fin.castLE (hle _) (e b).2) else 0)
    rw [e.sum_comp fun p : (i : Fin (k + 1)) × Fin (t i) => A p.1 r (Fin.castLE (hle _) p.2) *
      (if p.1 = (e b).1 then U (e b).1 (Fin.castLE (hle _) p.2) (Fin.castLE (hle _) (e b).2)
        else 0),
      Fintype.sum_sigma, Finset.sum_eq_single (e b).1, Matrix.mul_apply]
    · refine (Fintype.sum_of_injective (Fin.castLE (hle (e b).1)) (Fin.castLE_injective _) _ _
        (fun l hl => ?_) fun x => ?_).symm
      · rw [h0 _ _ _ (Fin.lt_def.2 ?_), mul_zero]
        by_contra h
        refine hl ⟨⟨l, ?_⟩, rfl⟩
        have := (e b).2.2
        simp only [Fin.val_castLE] at h
        omega
      · rw [if_pos rfl]
    · intro i _ hi
      exact Finset.sum_eq_zero fun x _ => by rw [if_neg hi, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hmul, Matrix.det_mul, hBdet, mul_one]
  rfl

/-- The Ptolemy coordinate of a tuple of cosets is the determinant of initial columns of any
representatives. -/
theorem coordinate_mk {k : ℕ} (A : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ)
    (t : Fin (k + 1) → ℕ) (ht : ∑ i, t i = n) :
    coordinate (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n)) t ht =
      minor (fun i => (A i).1) t ht := by
  choose u hu using fun i => QuotientGroup.mk_out_eq_mul (Ptolemy.unipotentSubgroup n) (A i)
  choose b hb hb' using fun i => (u i).2
  rw [coordinate, ← minor_mul (fun i => (A i).1) (fun i => (u i).1.1) (fun i a c hac => ?_)
    fun i a => ?_]
  · simp only [hu, SpecialLinearGroup.coe_mul]
  · rw [← hb' i]
    exact (b i).2 hac
  · rw [← hb' i]
    exact congrFun (hb i) a

/-- The Ptolemy coordinates of four cosets satisfy the Ptolemy relations. -/
theorem coordinate_relation
    (c : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ Ptolemy.unipotentSubgroup n) (α : Fin 4 → ℕ)
    (hα : ∑ i, α i + 2 = n) :
    let x i j h := coordinate (k := 3) c (edgePoint α hα i j h).1 (edgePoint α hα i j h).2.1
    x 0 3 (by decide) * x 1 2 (by decide) + x 0 1 (by decide) * x 2 3 (by decide) =
      x 0 2 (by decide) * x 1 3 (by decide) :=
  minor_relation _ α hα

end Published2.Ptolemy

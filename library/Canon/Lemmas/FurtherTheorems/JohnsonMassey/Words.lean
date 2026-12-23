/-
The corner entry of a noncommutative polynomial in strictly triangular matrices.
-/
import Canon.Lemmas.FurtherTheorems.JohnsonMassey.Leading
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Words in strictly triangular matrices

In a product of `m` strictly upper triangular matrices the entry on the `m`-th diagonal is the
product of the entries next to the diagonal.  So the corner entry of a noncommutative polynomial of
degree `k + 1` at such matrices of size `k + 2` only depends on these entries; when they are the
characteristic functions of the letters of a word, it is the coefficient of that word.

## Main results

* `FurtherTheorems.JohnsonMassey.corner_lift_congr`: the corner entry only depends on the entries next
  to the diagonal.
* `FurtherTheorems.JohnsonMassey.corner_lift_eq_repr`: the coefficient of a word as a corner entry.
-/

namespace FurtherTheorems.JohnsonMassey

variable {n : ℕ} {X : Type*}

/-- The product of the values of the `r`-th function at the `r`-th letter, the functions being
numbered from `i`. -/
def wordValue (ν : ℕ → X → ℤ) : ℕ → List X → ℤ
  | _, [] => 1
  | i, x :: l => ν i x * wordValue ν (i + 1) l

/-- A product of strictly triangular matrices lies far above the diagonal, and its first entries
are products of entries next to the diagonal. -/
theorem prod_map_apply {N : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hN : ∀ x, N x ∈ diagonalGE n 1) {ν : ℕ → X → ℤ}
    (hν : ∀ x (i j : Fin (n + 1)), (j : ℕ) = i + 1 → N x i j = ν i x) (l : List X) :
    (l.map N).prod ∈ diagonalGE n l.length ∧
      ∀ i j : Fin (n + 1), (j : ℕ) = i + l.length → (l.map N).prod i j = wordValue ν i l := by
  induction l with
  | nil =>
    refine ⟨fun i j h => Matrix.one_apply_ne fun e => ?_, fun i j h => ?_⟩
    · rw [e, List.length_nil, add_zero] at h
      exact lt_irrefl _ h
    · rw [List.length_nil, add_zero] at h
      rw [Fin.ext h.symm]
      exact Matrix.one_apply_eq _
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [List.map_cons, List.prod_cons, List.length_cons]
    refine ⟨mul_mem_diagonalGE (by omega) (hN x) h1, fun i j h => ?_⟩
    have hi : (i : ℕ) + 1 < n + 1 := by have := j.isLt; omega
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + 1, hi⟩, hν x i ⟨i + 1, hi⟩ rfl,
      h2 ⟨i + 1, hi⟩ j (by rw [h]; simp only; omega)]
    · rfl
    · intro r _ hr
      rcases Nat.lt_or_ge r (i + 1) with h' | h'
      · rw [hN x i r h', zero_mul]
      · have hne : (r : ℕ) ≠ i + 1 := fun e => hr (Fin.ext e)
        rw [h1 r j (by omega), mul_zero]
    · exact fun h' => absurd (Finset.mem_univ _) h'

/-- The characteristic functions of the letters of a word pick out that word among those of the
same length. -/
theorem wordValue_ite [DecidableEq X] (i : ℕ) (v : List X) :
    ∀ {ν : ℕ → X → ℤ}, (∀ r (hr : r < v.length) x, ν (i + r) x = if x = v[r] then 1 else 0) →
      ∀ l : List X, l.length = v.length → wordValue ν i l = if l = v then 1 else 0 := by
  induction v generalizing i with
  | nil =>
    intro ν _ l hl
    rw [List.length_nil, List.length_eq_zero_iff] at hl
    rw [hl, if_pos rfl, wordValue]
  | cons y v ih =>
    intro ν hν l hl
    cases l with
    | nil => simp at hl
    | cons x l =>
      rw [wordValue, ih (i + 1) (fun r hr z => by
        have h := hν (r + 1) (by simpa using hr) z
        rw [show i + 1 + r = i + (r + 1) by omega, h]
        simp) l (by simpa using hl)]
      have h0 := hν 0 (by simp) x
      rw [add_zero] at h0
      rw [h0]
      by_cases hx : x = y <;> by_cases hl' : l = v <;> simp [hx, hl']

/-- The corner entry of a word in strictly triangular matrices. -/
theorem corner_lift_basisFreeMonoid {k : ℕ}
    {N : X → Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ} (hN : ∀ x, N x ∈ diagonalGE (k + 1) 1)
    {ν : ℕ → X → ℤ} (hν : ∀ x (r : Fin (k + 1)), N x r.castSucc r.succ = ν r x)
    {w : FreeMonoid X} (hw : w.length = k + 1) :
    FreeAlgebra.lift ℤ N (FreeAlgebra.basisFreeMonoid ℤ X w) 0 (Fin.last (k + 1)) =
      wordValue ν 0 (FreeMonoid.toList w) := by
  have hw : (FreeMonoid.toList w).length = k + 1 := hw
  have h := (prod_map_apply hN (ν := ν) (fun x i j h => by
    have hi : (i : ℕ) < k + 1 := by have := j.isLt; omega
    have e : j = Fin.succ ⟨i, hi⟩ := Fin.ext (by simpa using h)
    rw [e]
    exact hν x ⟨i, hi⟩) (FreeMonoid.toList w)).2 0 (Fin.last (k + 1)) (by rw [hw]; simp)
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map,
    FreeAlgebra.ι_comp_lift]
  exact h

/-- The corner entry of a polynomial of degree `k + 1` only depends on the entries next to the
diagonal. -/
theorem corner_lift_congr {k : ℕ} {N N' : X → Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ}
    (hN : ∀ x, N x ∈ diagonalGE (k + 1) 1) (hN' : ∀ x, N' x ∈ diagonalGE (k + 1) 1)
    (h : ∀ x (r : Fin (k + 1)), N x r.castSucc r.succ = N' x r.castSucc r.succ)
    {P : FreeAlgebra ℤ X} (hP : P ∈ FreeAlgebra.gradedPart ℤ X (k + 1)) :
    FreeAlgebra.lift ℤ N P 0 (Fin.last (k + 1)) = FreeAlgebra.lift ℤ N' P 0 (Fin.last (k + 1)) := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    let ν : ℕ → X → ℤ := fun r x => if h : r < k + 1 then
      N' x (Fin.castSucc ⟨r, h⟩) (Fin.succ ⟨r, h⟩) else 0
    have hν : ∀ x (r : Fin (k + 1)), N' x r.castSucc r.succ = ν r x := fun x r => by
      simp only [ν, dif_pos r.isLt]
    rw [corner_lift_basisFreeMonoid hN (fun x r => (h x r).trans (hν x r)) hw,
      corner_lift_basisFreeMonoid hN' hν hw]
  | zero => simp
  | add P Q _ _ hP hQ => rw [map_add, map_add, Matrix.add_apply, Matrix.add_apply, hP, hQ]
  | smul c P _ hP => rw [map_smul, map_smul, Matrix.smul_apply, Matrix.smul_apply, hP]

/-- **The coefficient of a word as a corner entry.** -/
theorem corner_lift_eq_repr [DecidableEq X] {k : ℕ}
    {N : X → Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ} (hN : ∀ x, N x ∈ diagonalGE (k + 1) 1)
    {I : Fin (k + 1) → X}
    (hI : ∀ (r : Fin (k + 1)) x, N x r.castSucc r.succ = if x = I r then 1 else 0)
    {P : FreeAlgebra ℤ X} (hP : P ∈ FreeAlgebra.gradedPart ℤ X (k + 1)) :
    FreeAlgebra.lift ℤ N P 0 (Fin.last (k + 1)) =
      (FreeAlgebra.basisFreeMonoid ℤ X).repr P (FreeMonoid.ofList (List.ofFn I)) := by
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    let ν : ℕ → X → ℤ := fun r x => if h : r < k + 1 then (if x = I ⟨r, h⟩ then 1 else 0) else 0
    have hval := wordValue_ite 0 (List.ofFn I) (ν := ν) (fun r hr x => by
      have hr' : r < k + 1 := by simpa using hr
      simp only [zero_add, ν, dif_pos hr', List.getElem_ofFn]) (FreeMonoid.toList w)
      (by rw [List.length_ofFn]; exact hw)
    have hdec : Decidable (w = FreeMonoid.ofList (List.ofFn I)) :=
      inferInstanceAs (Decidable (FreeMonoid.toList w = List.ofFn I))
    rw [Module.Basis.repr_self, Finsupp.single_apply, corner_lift_basisFreeMonoid hN (ν := ν)
      (fun x r => by simp only [hI, ν, dif_pos r.isLt]) hw]
    exact hval.trans (if_congr Iff.rfl rfl rfl)
  | zero => simp
  | add P Q _ _ hP hQ => rw [map_add, map_add, Matrix.add_apply, Finsupp.add_apply, hP, hQ]
  | smul c P _ hP => rw [map_smul, map_smul, Matrix.smul_apply, Finsupp.smul_apply, hP]

/-- A noncommutative polynomial of degree `n` is the sum of its terms. -/
theorem eq_sum_repr_smul_prod {X : Type*} [Fintype X] {n : ℕ} {P : FreeAlgebra ℤ X}
    (hP : P ∈ FreeAlgebra.gradedPart ℤ X n) :
    P = ∑ I : Fin n → X,
      (FreeAlgebra.basisFreeMonoid ℤ X).repr P (FreeMonoid.ofList (List.ofFn I)) •
        (List.ofFn fun j => FreeAlgebra.ι ℤ (I j)).prod := by
  classical
  rw [FreeAlgebra.gradedPart_eq_span_basis] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨w, hw, rfl⟩ := hP
    obtain ⟨J, rfl⟩ : ∃ J : Fin n → X, w = FreeMonoid.ofList (List.ofFn J) := by
      subst hw
      exact ⟨(FreeMonoid.toList w).get, (congrArg FreeMonoid.ofList (List.ofFn_get _)).symm⟩
    rw [Finset.sum_eq_single J]
    · rw [Module.Basis.repr_self, Finsupp.single_eq_same, one_smul,
        FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList,
        List.map_ofFn]
      rfl
    · intro I _ hI
      rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne, zero_smul]
      exact fun e => hI (List.ofFn_injective (congrArg FreeMonoid.toList e))
    · exact fun h => absurd (Finset.mem_univ _) h
  | zero => simp
  | add P Q _ _ hP hQ =>
    conv_lhs => rw [hP, hQ]
    simp [add_smul, Finset.sum_add_distrib]
  | smul c P _ hP =>
    conv_lhs => rw [hP]
    refine Finset.smul_sum.trans (Finset.sum_congr rfl fun I _ => ?_)
    rw [map_smul, Finsupp.smul_apply, smul_assoc]

end FurtherTheorems.JohnsonMassey

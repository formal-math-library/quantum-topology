import Canon.Lemmas.FurtherProofs.QuiverAzumaya.LetterExchange
import Canon.Lemmas.ColoredJones.ColouredBraidRep

/-!
# The matrices of a quiver algebra on several strands

Each of `n` strands rests at a vertex of the quiver, in one of the basis vectors there. Neighbouring
strands are braided by the R-matrices of the vertices, and a matrix with values in the algebra can
act on the first strand.

* `FurtherProofs.QuiverAzumaya.strandBraid`: the braiding of two neighbouring strands.
* `FurtherProofs.QuiverAzumaya.strandBraid_mul_apply`: its rows.
* `FurtherProofs.QuiverAzumaya.strandBraid_braid`: the braid relation.
* `FurtherProofs.QuiverAzumaya.commute_single_strandBraid`: the first strand does not meet the
  braidings of the others.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius
open scoped Kronecker

section Strands

variable {k : Type*} [Field k] (q : kˣ) (B : Type*) [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] (d : V → ℕ)

/-- The braiding of the strands `i` and `i + 1` among `n`, or its inverse. -/
def strandBraid (n : ℕ) (s : Bool) (i : ℕ) :
    Matrix (Fin n → Σ v, Fin (d v)) (Fin n → Σ v, Fin (d v)) B :=
  if h : i + 1 < n then SiteMatrix.pair ⟨i, by omega⟩ ⟨i + 1, h⟩ (braiding q B d s) else 1

variable {B d}

/-- The coefficient with which the braiding keeps two basis vectors in their places. -/
def stayCoeff (s : Bool) (a b : Σ v, Fin (d v)) : k :=
  if a.1 = b.1 then
    if (a.2 : ℕ) = b.2 then if s then (q : k) else ((q⁻¹ : kˣ) : k)
    else if s then if (b.2 : ℕ) < a.2 then (q : k) - ((q⁻¹ : kˣ) : k) else 0
      else if (a.2 : ℕ) < b.2 then ((q⁻¹ : kˣ) : k) - q else 0
  else 0

omit [Fintype V] [DecidableEq V] in
/-- Basis vectors are given by their vertex and their number. -/
theorem basis_eq_iff {a b : Σ v, Fin (d v)} : a = b ↔ a.1 = b.1 ∧ (a.2 : ℕ) = b.2 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨v, i⟩ := a
  obtain ⟨w, j⟩ := b
  obtain rfl : v = w := h1
  exact congrArg _ (Fin.ext h2)

omit [Fintype V] in
/-- The entries of the braiding. -/
theorem braiding_apply (s : Bool) (x y : Pairs d) : braiding q B d s x y =
    (if x.1 = x.2 then 0 else if y = x.swap then 1 else 0) +
      if y = x then algebraMap k B (stayCoeff q s x.1 x.2) else 0 := by
  obtain ⟨⟨v, i⟩, w, j⟩ := x
  obtain ⟨⟨w', j'⟩, v', i'⟩ := y
  by_cases h : w' = w ∧ v' = v
  · obtain ⟨rfl, rfl⟩ := h
    refine (dif_pos ⟨rfl, rfl⟩).trans ?_
    change braidingAt q B d s v' w' (i, j) (j', i') = _
    rcases ne_or_eq v' w' with h | rfl
    · have h1 : (⟨v', i⟩ : Σ v, Fin (d v)) ≠ ⟨w', j⟩ := fun e => h (congrArg Sigma.fst e)
      have h2 : ((⟨w', j'⟩, ⟨v', i'⟩) : Pairs d) ≠ (⟨v', i⟩, ⟨w', j⟩) := fun e =>
        h (congrArg (fun z => z.1.1) e).symm
      rw [braidingAt_ne q h, if_neg h2, add_zero, if_neg h1]
      refine if_congr ?_ rfl rfl
      simp [Prod.ext_iff, eq_comm, and_comm]
    · have e : braidingAt q B d s v' v' (i, j) (j', i') = algebraMap k B
          (if s then glRMatrix q (d v') (i, j) (i', j')
            else glRMatrix q⁻¹ (d v') (j, i) (j', i')) := by
        cases s
        · simp only [braidingAt, Bool.false_eq_true, if_false, vertexRMatrix_self, Matrix.mul_apply,
            flipMat, Matrix.of_apply, Matrix.map_apply, Fintype.sum_prod_type, ite_and, ite_mul,
            one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        · simp only [braidingAt, if_true, vertexRMatrix_self, Matrix.mul_apply,
            flipMat, Matrix.of_apply, Matrix.map_apply, Fintype.sum_prod_type, ite_and, mul_ite,
            mul_one, mul_zero, if_true]
          simp
      have e1 : ((⟨v', j'⟩, ⟨v', i'⟩) : Pairs d) = (⟨v', j⟩, ⟨v', i⟩) ↔ j' = j ∧ i' = i := by simp
      have e2 : ((⟨v', j'⟩, ⟨v', i'⟩) : Pairs d) = (⟨v', i⟩, ⟨v', j⟩) ↔ j' = i ∧ i' = j := by simp
      have e3 : (⟨v', i⟩ : Σ v, Fin (d v)) = ⟨v', j⟩ ↔ i = j := by simp
      simp only [e, Prod.swap_prod_mk, e1, e2, stayCoeff, e3, glRMatrix_apply_eq,
        glRDiag, glROff, Prod.mk.injEq, Fin.lt_def, inv_inv]
      cases s <;> simp only [Bool.false_eq_true, if_true, if_false, map_add, map_zero, map_one,
        apply_ite (algebraMap k B)] <;> grind
  · refine (dif_neg h).trans ?_
    have h1 : ((⟨w', j'⟩, ⟨v', i'⟩) : Pairs d) ≠ (⟨w, j⟩, ⟨v, i⟩) := fun e =>
      h ⟨congrArg (fun z => z.1.1) e, congrArg (fun z => z.2.1) e⟩
    rw [Prod.swap_prod_mk, if_neg h1, ite_self, zero_add]
    split_ifs with h2
    · rw [stayCoeff, if_neg, map_zero]
      intro e
      simp only [Prod.mk.injEq, Sigma.mk.injEq] at h2
      exact h ⟨h2.1.1.trans e, h2.2.1.trans e.symm⟩
    · rfl

/-- The braiding of two strands on a family indexed by the basis vectors on the strands. -/
theorem strandBraid_mul_apply {n : ℕ} {ι : Type*} (s : Bool) {i : ℕ} (h : i + 1 < n)
    (Z : Matrix (Fin n → Σ v, Fin (d v)) ι B) (I : Fin n → Σ v, Fin (d v)) (J : ι) :
    (strandBraid q B d n s i * Z) I J =
      (if I ⟨i, by omega⟩ = I ⟨i + 1, h⟩ then (0 : k) else 1) •
          Z (I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) J +
        stayCoeff q s (I ⟨i, by omega⟩) (I ⟨i + 1, h⟩) • Z I J := by
  have hne : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, h⟩ := fun e => by simp at e
  rw [strandBraid, dif_pos h, Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun c _ => ?_).trans ((SiteMatrix.sum_agree_two hne I fun c =>
    braiding q B d s (I ⟨i, by omega⟩, I ⟨i + 1, h⟩) (c ⟨i, by omega⟩, c ⟨i + 1, h⟩) * Z c J).trans
    ?_)
  · rw [SiteMatrix.pair_apply, ite_mul, zero_mul]
  simp only [Function.update_self, Function.update_of_ne hne, braiding_apply, add_mul, ite_mul,
    zero_mul, one_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ((Finset.sum_eq_single (I ⟨i, by omega⟩, I ⟨i + 1, h⟩)
    (fun c _ hc => if_neg hc) fun hc => absurd (Finset.mem_univ _) hc).trans
      ((if_pos rfl).trans ?_))
  · split_ifs with he
    · rw [zero_smul, Finset.sum_const_zero]
    · rw [one_smul]
      refine (Finset.sum_eq_single (I ⟨i + 1, h⟩, I ⟨i, by omega⟩) (fun c _ hc => if_neg hc)
        fun hc => absurd (Finset.mem_univ _) hc).trans ((if_pos rfl).trans ?_)
      rw [Equiv.comp_swap_eq_update, Function.update_comm hne]
  · rw [← Algebra.smul_def]
    simp

/-- A matrix between two vertices, on the basis vectors of all vertices. -/
def block {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B := Matrix.of fun x y =>
  if h : x.1 = r ∧ y.1 = c then
    P (Fin.cast (congrArg d h.1) x.2) (Fin.cast (congrArg d h.2) y.2) else 0

omit [Fintype V] in
/-- The matrix on the first of two strands is a Kronecker product. -/
theorem strand_eq {r c : V} (P : Matrix (Fin (d r)) (Fin (d c)) B) :
    strand P = block P ⊗ₖ (1 : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) := by
  ext ⟨x, a⟩ ⟨y, b⟩
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hab : a = b
  · rw [if_pos hab, mul_one]
    by_cases h : x.1 = r ∧ y.1 = c
    · refine Eq.trans ?_ (dif_pos h).symm
      exact dif_pos ⟨h.1, h.2, hab⟩
    · refine Eq.trans ?_ (dif_neg h).symm
      exact dif_neg fun e => h ⟨e.1, e.2.1⟩
  · rw [if_neg hab, mul_zero]
    exact dif_neg fun e => hab e.2.2

variable {n : ℕ}

/-- Distant braidings commute. -/
theorem commute_strandBraid (s t : Bool) {i j : ℕ} (h : i + 1 < j) :
    Commute (strandBraid q B d n s i) (strandBraid q B d n t j) := by
  by_cases hj : j + 1 < n
  swap
  · rw [strandBraid, strandBraid, dif_neg hj]
    exact Commute.one_right _
  have hi : i + 1 < n := by omega
  suffices e : strandBraid q B d n s i * (strandBraid q B d n t j * 1) =
      strandBraid q B d n t j * (strandBraid q B d n s i * 1) by
    rwa [Matrix.mul_one, Matrix.mul_one] at e
  ext I J
  have e1 : (⟨j, by omega⟩ : Fin n) ≠ ⟨i, by omega⟩ := fun e => by simp at e; omega
  have e2 : (⟨j, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun e => by simp at e; omega
  have e3 : (⟨j + 1, hj⟩ : Fin n) ≠ ⟨i, by omega⟩ := fun e => by simp at e; omega
  have e4 : (⟨j + 1, hj⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun e => by simp at e; omega
  have hc : (I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩ =
      (I ∘ Equiv.swap ⟨j, by omega⟩ ⟨j + 1, hj⟩) ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ :=
    congrArg (fun σ : Equiv.Perm (Fin n) => I ∘ σ) (Equiv.Perm.disjoint_swap_swap (by
      simp; omega)).commute
  simp only [strandBraid_mul_apply q _ hi, strandBraid_mul_apply q _ hj, Function.comp_apply,
    Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e3 e4,
    Equiv.swap_apply_of_ne_of_ne e1.symm e3.symm, Equiv.swap_apply_of_ne_of_ne e2.symm e4.symm]
  rw [hc]
  module

omit [Fintype V] in
/-- The braid relation in the coefficients: three basis vectors stay in their places. -/
theorem stayCoeff_braid (a b c : Σ v, Fin (d v)) :
    (if a = b then 0 else 1) * stayCoeff q true a c * (if b = a then 0 else 1) +
        stayCoeff q true a b * stayCoeff q true b c * stayCoeff q true a b =
      (if b = c then 0 else 1) * stayCoeff q true a c * (if c = b then 0 else 1) +
        stayCoeff q true b c * stayCoeff q true a b * stayCoeff q true b c := by
  have hq := q.mul_inv
  simp only [stayCoeff, basis_eq_iff, if_true]
  grind

omit [Fintype V] in
/-- The braid relation in the coefficients: the first two of three basis vectors are exchanged. -/
theorem stayCoeff_braid_left (a b c : Σ v, Fin (d v)) : (if a = b then 0 else 1) *
    (stayCoeff q true a c * stayCoeff q true b a + stayCoeff q true a b * stayCoeff q true b c) =
      (if a = b then 0 else 1) * (stayCoeff q true b c * stayCoeff q true a c) := by
  simp only [stayCoeff, basis_eq_iff, if_true]
  grind

omit [Fintype V] in
/-- The braid relation in the coefficients: the last two of three basis vectors are exchanged. -/
theorem stayCoeff_braid_right (a b c : Σ v, Fin (d v)) :
    (if b = c then 0 else 1) * (stayCoeff q true a b * stayCoeff q true a c) =
      (if b = c then 0 else 1) * (stayCoeff q true a c * stayCoeff q true c b +
        stayCoeff q true b c * stayCoeff q true a b) := by
  simp only [stayCoeff, basis_eq_iff, if_true]
  grind

/-- The braid relation. -/
theorem strandBraid_braid {i : ℕ} (h : i + 2 < n) :
    strandBraid q B d n true i * (strandBraid q B d n true (i + 1) * strandBraid q B d n true i) =
      strandBraid q B d n true (i + 1) *
        (strandBraid q B d n true i * strandBraid q B d n true (i + 1)) := by
  suffices e : strandBraid q B d n true i *
      (strandBraid q B d n true (i + 1) * (strandBraid q B d n true i * 1)) =
      strandBraid q B d n true (i + 1) *
        (strandBraid q B d n true i * (strandBraid q B d n true (i + 1) * 1)) by
    rwa [Matrix.mul_one, Matrix.mul_one] at e
  have hi : i + 1 < n := by omega
  ext I J
  have e1 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1, hi⟩ := fun e => by simp at e
  have e2 : (⟨i, by omega⟩ : Fin n) ≠ ⟨i + 1 + 1, h⟩ := fun e => by simp at e; omega
  have e3 : (⟨i + 1, hi⟩ : Fin n) ≠ ⟨i + 1 + 1, h⟩ := fun e => by simp at e
  simp only [strandBraid_mul_apply q _ hi, strandBraid_mul_apply q _ h, Function.comp_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne e1 e2, Equiv.swap_apply_of_ne_of_ne e2.symm e3.symm]
  have w0 : ((I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) ∘ Equiv.swap ⟨i + 1, hi⟩ ⟨i + 1 + 1, h⟩) ∘
      Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩ =
      ((I ∘ Equiv.swap ⟨i + 1, hi⟩ ⟨i + 1 + 1, h⟩) ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) ∘
        Equiv.swap ⟨i + 1, hi⟩ ⟨i + 1 + 1, h⟩ := by
    have key : ∀ {x y z : Fin n}, x ≠ y → x ≠ z → y ≠ z →
        Equiv.swap x y * Equiv.swap y z * Equiv.swap x y =
          Equiv.swap y z * Equiv.swap x y * Equiv.swap y z := fun {x y z} h h' h'' => by
      rw [Equiv.swap_mul_swap_mul_swap h h', Equiv.swap_comm x y, Equiv.swap_comm y z,
        Equiv.swap_mul_swap_mul_swap h''.symm h'.symm, Equiv.swap_comm]
    exact congrArg (fun σ : Equiv.Perm (Fin n) => I ∘ σ) (key e1 e2 e3)
  have w1 : ∀ (J : Fin n → Σ v, Fin (d v)) (a b : Fin n),
      (J ∘ Equiv.swap a b) ∘ Equiv.swap a b = J := fun J a b => by
    funext x
    simp
  rw [w0, w1, w1]
  linear_combination (norm := module)
    stayCoeff_braid q (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) (I ⟨i + 1 + 1, h⟩) •
      (1 : Matrix (Fin n → Σ v, Fin (d v)) (Fin n → Σ v, Fin (d v)) B) I J +
    stayCoeff_braid_left q (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) (I ⟨i + 1 + 1, h⟩) •
      (1 : Matrix (Fin n → Σ v, Fin (d v)) (Fin n → Σ v, Fin (d v)) B)
        (I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩) J +
    stayCoeff_braid_right q (I ⟨i, by omega⟩) (I ⟨i + 1, hi⟩) (I ⟨i + 1 + 1, h⟩) •
      (1 : Matrix (Fin n → Σ v, Fin (d v)) (Fin n → Σ v, Fin (d v)) B)
        (I ∘ Equiv.swap ⟨i + 1, hi⟩ ⟨i + 1 + 1, h⟩) J

/-- An operator on the first strand on a family indexed by the basis vectors on the strands. -/
theorem single_mul_apply {ι : Type*} (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)
    (Z : Matrix (Fin (n + 1) → Σ v, Fin (d v)) ι B) (I : Fin (n + 1) → Σ v, Fin (d v)) (J : ι) :
    (SiteMatrix.single (0 : Fin (n + 1)) P * Z) I J =
      ∑ x, P (I 0) x * Z (Function.update I 0 x) J := by
  rw [Matrix.mul_apply]
  refine (Finset.sum_congr rfl fun K _ => ?_).trans
    ((SiteMatrix.sum_agree_eq_sum_update 0 I fun K => P (I 0) (K 0) * Z K J).trans ?_)
  · rw [SiteMatrix.single_apply, ite_mul, zero_mul]
  · simp only [Function.update_self]

/-- An operator on the first strand and a braiding of others commute. -/
theorem commute_single_strandBraid (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) (s : Bool)
    {i : ℕ} (hi : 0 < i) :
    Commute (SiteMatrix.single (0 : Fin (n + 1)) P) (strandBraid q B d (n + 1) s i) := by
  by_cases h : i + 1 < n + 1
  swap
  · rw [strandBraid, dif_neg h]
    exact Commute.one_right _
  suffices e : SiteMatrix.single (0 : Fin (n + 1)) P * (strandBraid q B d (n + 1) s i * 1) =
      strandBraid q B d (n + 1) s i * (SiteMatrix.single (0 : Fin (n + 1)) P * 1) by
    rwa [Matrix.mul_one, Matrix.mul_one] at e
  ext I J
  have hne : ∀ {j : ℕ} (hj : j < n + 1), 0 < j → (0 : Fin (n + 1)) ≠ ⟨j, hj⟩ := fun hj h0 e => by
    simp [Fin.ext_iff] at e
    omega
  have h1 := hne (by omega) hi
  have h2 := hne h (by omega)
  have hu : ∀ x, Function.update I 0 x ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩ =
      Function.update (I ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) 0 x := fun x => by
    rw [Function.update_comp_equiv, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne h1 h2]
  simp only [strandBraid_mul_apply q _ h, single_mul_apply, Function.update_of_ne h1.symm,
    Function.update_of_ne h2.symm, mul_add, mul_smul_comm, Finset.sum_add_distrib,
    ← Finset.smul_sum, Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  exact congrArg (_ • · + _) (Finset.sum_congr rfl fun x _ => by rw [hu x])

omit [Fintype V] in
/-- What holds for two strands holds for the first two of many: the homomorphism. -/
theorem pair_kronecker_one (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) :
    SiteMatrix.pair (0 : Fin (n + 2)) 1 (P ⊗ₖ (1 : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)) =
      SiteMatrix.single 0 P := by
  ext b a
  rw [SiteMatrix.pair_apply, SiteMatrix.single_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : ∀ l, l ≠ 0 → b l = a l
  · rw [if_pos h, if_pos fun l hl _ => h l hl, if_pos (h 1 (by simp)), mul_one]
  · rw [if_neg h]
    split_ifs with h1 h2
    · refine absurd (fun l hl => ?_) h
      rcases eq_or_ne l 1 with rfl | hl1
      exacts [h2, h1 l hl hl1]
    · exact mul_zero _
    · rfl

end Strands

end FurtherProofs.QuiverAzumaya

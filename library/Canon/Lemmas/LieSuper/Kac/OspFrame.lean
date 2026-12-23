/-
Hyperbolic frames of an even supersymmetric form and their Chevalley generators.
-/
import Canon.Lemmas.LieSuper.Kac.OspWedge

/-!
# Hyperbolic frames and Chevalley generators of the orthosymplectic Lie superalgebras

A hyperbolic frame of rank `r` for an even supersymmetric form `ω` is a family of homogeneous
isotropic vectors `P 0, …, P (r - 1)`, `Q 0, …, Q (r - 1)` with `ω(Q i, P j) = δ_ij`.  The
operators `P i ∧ Q (i + 1)` and `P (i + 1) ∧ Q i` are the Chevalley generators of the chain of
simple roots `x_i - x_(i+1)`; the operators `P i ∧ Q i` span a torus for which the operators
`x ∧ y` of the vectors of the frame are weight vectors.
-/

open Matrix

namespace LieSuper

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {ε : ι → ZMod 2} {G : Matrix ι ι K}

/-- A **hyperbolic frame** of rank `r` for the form with Gram matrix `G`: homogeneous vectors
`P l`, `Q l` of degree `par l` with `ω(P i, P j) = ω(Q i, Q j) = 0` and `ω(Q i, P j) = 1` for
`i = j < r` and `0` otherwise. -/
structure HypFrame (ε : ι → ZMod 2) (G : Matrix ι ι K) (r : ℕ) where
  /-- The vectors of positive weight. -/
  P : ℕ → ι → K
  /-- The vectors of negative weight. -/
  Q : ℕ → ι → K
  /-- The degrees. -/
  par : ℕ → ZMod 2
  P_mem : ∀ l, P l ∈ homVec ε (par l)
  Q_mem : ∀ l, Q l ∈ homVec ε (par l)
  formPair_P_P : ∀ i j, formPair G (P i) (P j) = 0
  formPair_Q_Q : ∀ i j, formPair G (Q i) (Q j) = 0
  formPair_Q_P : ∀ i j, formPair G (Q i) (P j) = if i = j ∧ i < r then 1 else 0

namespace HypFrame

variable {r : ℕ} (Fr : HypFrame ε G r)

/-- The vectors of the frame of degree `i`. -/
def vecs (i : ZMod 2) : Set (ι → K) :=
  {x | ∃ l, l < r ∧ Fr.par l = i ∧ (x = Fr.P l ∨ x = Fr.Q l)}

/-- The sign `(-1)^(par l)`. -/
def sg (l : ℕ) : K := exSign K (Fr.par l) (Fr.par l)

/-- The sign `sg l` squares to `1`. -/
@[simp]
theorem sg_mul_self (l : ℕ) : Fr.sg l * Fr.sg l = 1 := exSign_mul_self _ _

/-- The sign `sg l` is not zero. -/
theorem sg_ne_zero (l : ℕ) : Fr.sg l ≠ 0 := exSign_ne_zero _ _

/-- The products of the frame in the other order: `ω(P i, Q j)` is the sign `sg i` for `i = j < r`
and `0` otherwise. -/
theorem formPair_P_Q (hG : IsSuperForm ε G) (i j : ℕ) :
    formPair G (Fr.P i) (Fr.Q j) = if i = j ∧ i < r then Fr.sg i else 0 := by
  rw [hG.formPair_comm (Fr.Q_mem j) (Fr.P_mem i), Fr.formPair_Q_P]
  by_cases h : i = j
  · subst h
    by_cases hi : i < r
    · simp [hi, sg]
    · simp [hi]
  · simp [h, Ne.symm h]

/-- The frame with the two families exchanged. -/
def swap (hG : IsSuperForm ε G) : HypFrame ε G r where
  P := Fr.Q
  Q := fun l => Fr.sg l • Fr.P l
  par := Fr.par
  P_mem := Fr.Q_mem
  Q_mem := fun l => Submodule.smul_mem _ _ (Fr.P_mem l)
  formPair_P_P := Fr.formPair_Q_Q
  formPair_Q_Q := fun i j => by simp [Fr.formPair_P_P]
  formPair_Q_P := fun i j => by
    rw [formPair_smul_left, Fr.formPair_P_Q hG]
    by_cases h : i = j ∧ i < r
    · simp [h]
    · simp [h]

/-- The operator `P l ∧ Q l` of the torus. -/
def D (l : ℕ) : Matrix ι ι K := wedge G (Fr.par l) (Fr.par l) (Fr.P l) (Fr.Q l)

/-- The element of the torus with coordinates `t`. -/
def T (t : ℕ → K) : Matrix ι ι K := ∑ l ∈ Finset.range r, t l • Fr.D l

/-- The raising operator `P l ∧ Q (l + 1)` of the simple root `x_l - x_(l+1)`. -/
def E (l : ℕ) : Matrix ι ι K :=
  wedge G (Fr.par l) (Fr.par (l + 1)) (Fr.P l) (Fr.Q (l + 1))

/-- The lowering operator `P (l + 1) ∧ Q l` of the simple root `x_l - x_(l+1)`. -/
def F (l : ℕ) : Matrix ι ι K :=
  wedge G (Fr.par (l + 1)) (Fr.par l) (Fr.P (l + 1)) (Fr.Q l)

/-- Twice a degree is zero. -/
theorem par_add_self (l : ℕ) : Fr.par l + Fr.par l = 0 := by
  rcases ZMod.two_eq_zero_or_one (Fr.par l) with h | h <;> rw [h] <;> decide

/-- The operators `P l ∧ Q l` of the torus are even. -/
theorem D_mem_parityPart (hG : IsSuperForm ε G) (l : ℕ) : Fr.D l ∈ parityPart ε 0 := by
  have h := hG.wedge_mem_parityPart (Fr.P_mem l) (Fr.Q_mem l)
  rwa [Fr.par_add_self] at h

/-- The elements of the torus are even. -/
theorem T_mem_parityPart (hG : IsSuperForm ε G) (t : ℕ → K) : Fr.T t ∈ parityPart ε 0 :=
  Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Fr.D_mem_parityPart hG l)

/-- The elements of the torus preserve the form: `Tᵀ G + G T = 0`. -/
theorem transpose_T_mul_add (hG : IsSuperForm ε G) (t : ℕ → K) :
    (Fr.T t)ᵀ * G + G * Fr.T t = 0 := by
  simp only [T, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul,
    Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add, D,
    hG.transpose_wedge_mul_add (Fr.P_mem _) (Fr.Q_mem _), smul_zero, Finset.sum_const_zero]

/-- The operator `P l ∧ Q l` fixes `P l`, for `l < r`, and kills the other vectors `P i`. -/
theorem D_mulVec_P (l i : ℕ) :
    Fr.D l *ᵥ Fr.P i = if l = i ∧ l < r then Fr.P i else 0 := by
  rw [D, wedge_mulVec, Fr.formPair_Q_P, Fr.formPair_P_P, mul_zero, zero_smul, sub_zero]
  by_cases h : l = i ∧ l < r
  · rw [if_pos h, if_pos h, one_smul, h.1]
  · rw [if_neg h, if_neg h, zero_smul]

/-- The operator `P l ∧ Q l` sends `Q l` to `-Q l`, for `l < r`, and kills the other vectors
`Q i`. -/
theorem D_mulVec_Q (hG : IsSuperForm ε G) (l i : ℕ) :
    Fr.D l *ᵥ Fr.Q i = if l = i ∧ l < r then -Fr.Q i else 0 := by
  rw [D, wedge_mulVec, Fr.formPair_Q_Q, Fr.formPair_P_Q hG, zero_smul, zero_sub]
  by_cases h : l = i ∧ l < r
  · rw [if_pos h, if_pos h, ← sg, sg_mul_self, one_smul, h.1]
  · rw [if_neg h, if_neg h, mul_zero, zero_smul, neg_zero]

/-- The vector `P i` of the frame is an eigenvector of the torus, of weight `t i`. -/
theorem T_mulVec_P (t : ℕ → K) {i : ℕ} (hi : i < r) : Fr.T t *ᵥ Fr.P i = t i • Fr.P i := by
  rw [T, sum_mulVec, Finset.sum_eq_single i]
  · rw [smul_mulVec, D_mulVec_P, if_pos ⟨rfl, hi⟩]
  · intro l _ hl
    rw [smul_mulVec, D_mulVec_P, if_neg (fun h => hl h.1), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

/-- The vector `Q i` of the frame is an eigenvector of the torus, of weight `-t i`. -/
theorem T_mulVec_Q (hG : IsSuperForm ε G) (t : ℕ → K) {i : ℕ} (hi : i < r) :
    Fr.T t *ᵥ Fr.Q i = (-t i) • Fr.Q i := by
  rw [T, sum_mulVec, Finset.sum_eq_single i]
  · rw [smul_mulVec, Fr.D_mulVec_Q hG, if_pos ⟨rfl, hi⟩, smul_neg, neg_smul]
  · intro l _ hl
    rw [smul_mulVec, Fr.D_mulVec_Q hG, if_neg (fun h => hl h.1), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

/-- A vector orthogonal to the frame is killed by the torus. -/
theorem T_mulVec_of_formPair_eq_zero (t : ℕ → K) {w : ι → K}
    (h1 : ∀ l, formPair G (Fr.P l) w = 0) (h2 : ∀ l, formPair G (Fr.Q l) w = 0) :
    Fr.T t *ᵥ w = (0 : K) • w := by
  rw [T, sum_mulVec, zero_smul]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [smul_mulVec, D, wedge_mulVec, h1, h2, mul_zero, zero_smul, zero_smul, sub_zero, smul_zero]

/-- The element of the torus is additive in its coordinates. -/
theorem T_add (t t' : ℕ → K) : Fr.T (t + t') = Fr.T t + Fr.T t' := by
  simp only [T, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The element of the torus is homogeneous in its coordinates. -/
theorem T_smul (c : K) (t : ℕ → K) : Fr.T (c • t) = c • Fr.T t := by
  simp only [T, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- The element of the torus of a difference of coordinates is the difference. -/
theorem T_sub (t t' : ℕ → K) : Fr.T (t - t') = Fr.T t - Fr.T t' := by
  simp only [T, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The element of the torus with coordinates zero is zero. -/
theorem T_zero : Fr.T (0 : ℕ → K) = 0 := by
  simp only [T, Pi.zero_apply, zero_smul, Finset.sum_const_zero]

/-- The element of the torus of a finite sum of coordinates is the sum. -/
theorem T_sum {α : Type*} (s : Finset α) (t : α → ℕ → K) :
    Fr.T (∑ a ∈ s, t a : ℕ → K) = ∑ a ∈ s, Fr.T (t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, T_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, T_add, ih]

/-- The element of the torus with the one coordinate `c`, at a place `l < r`, is `c` times the
operator `P l ∧ Q l`. -/
theorem T_single {l : ℕ} (hl : l < r) (c : K) : Fr.T (Pi.single l c) = c • Fr.D l := by
  rw [T, Finset.sum_eq_single l]
  · rw [Pi.single_eq_same]
  · intro x _ hx
    rw [Pi.single_eq_of_ne hx, zero_smul]
  · intro h
    exact absurd (Finset.mem_range.2 hl) h

/-- The torus is faithful on the frame. -/
theorem eq_zero_of_T_eq_zero {t : ℕ → K} (h : Fr.T t = 0) {l : ℕ} (hl : l < r) : t l = 0 := by
  have h1 := Fr.T_mulVec_P t hl
  rw [h, zero_mulVec] at h1
  by_contra hne
  have hP : Fr.P l = 0 := by
    have := congrArg (fun w => (t l)⁻¹ • w) h1
    simpa [smul_smul, inv_mul_cancel₀ hne] using this.symm
  have h2 := Fr.formPair_Q_P l l
  rw [hP, formPair_zero_right, if_pos ⟨rfl, hl⟩] at h2
  exact zero_ne_one h2

section Bracket

variable [DecidableEq ι] (hG : IsSuperForm ε G)

include hG

/-- The operators `u ∧ v` of eigenvectors of the torus are eigenvectors of the
supercommutator. -/
theorem superCommutator_T_wedge (t : ℕ → K) {i j : ZMod 2} {u v : ι → K}
    (hu : u ∈ homVec ε i) (hv : v ∈ homVec ε j) {lam mu : K} (h1 : Fr.T t *ᵥ u = lam • u)
    (h2 : Fr.T t *ᵥ v = mu • v) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (wedge G i j u v) =
      (lam + mu) • wedge G i j u v :=
  IsSuperForm.superCommutator_wedge_of_mulVec (Fr.T_mem_parityPart hG t)
    (Fr.transpose_T_mul_add hG t) (hG.wedge_mem_parityPart hu hv) h1 h2

/-- The torus is commutative. -/
theorem superCommutator_T_T (t t' : ℕ → K) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (Fr.T t') = 0 := by
  have h : Fr.T t' = ∑ l ∈ Finset.range r, t' l • Fr.D l := rfl
  rw [h, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hl' := Finset.mem_range.1 hl
  rw [map_smul, D, Fr.superCommutator_T_wedge hG t (Fr.P_mem l) (Fr.Q_mem l)
    (Fr.T_mulVec_P t hl') (Fr.T_mulVec_Q hG t hl'), add_neg_cancel, zero_smul, smul_zero]

/-- The raising operator `E l` of the chain is an eigenvector of the torus, of weight
`t l - t (l + 1)`. -/
theorem superCommutator_T_E (t : ℕ → K) {l : ℕ} (hl : l + 1 < r) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (Fr.E l) = (t l - t (l + 1)) • Fr.E l := by
  rw [E, Fr.superCommutator_T_wedge hG t (Fr.P_mem l) (Fr.Q_mem (l + 1))
    (Fr.T_mulVec_P t (by omega)) (Fr.T_mulVec_Q hG t hl), sub_eq_add_neg]

/-- The lowering operator `F l` of the chain is an eigenvector of the torus, of weight
`-(t l - t (l + 1))`. -/
theorem superCommutator_T_F (t : ℕ → K) {l : ℕ} (hl : l + 1 < r) :
    superCommutator (parityPart (R := K) ε) (Fr.T t) (Fr.F l) =
      (-(t l - t (l + 1))) • Fr.F l := by
  rw [F, Fr.superCommutator_T_wedge hG t (Fr.P_mem (l + 1)) (Fr.Q_mem l)
    (Fr.T_mulVec_P t hl) (Fr.T_mulVec_Q hG t (by omega))]
  congr 1
  ring

/-- The coordinates of `[E l, F l]` in the torus. -/
def tE (l : ℕ) : ℕ → K := Pi.single l 1 - Pi.single (l + 1) (Fr.sg l * Fr.sg (l + 1))

/-- The supercommutator of the raising and the lowering operator of a place of the chain is the
element of the torus with coordinates `tE l`. -/
theorem superCommutator_E_F {l : ℕ} (hl : l + 1 < r) :
    superCommutator (parityPart (R := K) ε) (Fr.E l) (Fr.F l) = Fr.T (Fr.tE l) := by
  rw [E, F, hG.superCommutator_wedge_wedge (Fr.P_mem l) (Fr.Q_mem (l + 1)) (Fr.P_mem (l + 1))
    (Fr.Q_mem l), Fr.formPair_Q_P, Fr.formPair_P_P, Fr.formPair_Q_Q, Fr.formPair_P_Q hG,
    if_pos ⟨rfl, hl⟩, if_pos ⟨rfl, by omega⟩, tE, T_sub, Fr.T_single (by omega),
    Fr.T_single hl, D, D, sg, sg]
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.two_eq_zero_or_one (Fr.par l) with h | h <;>
    rcases ZMod.two_eq_zero_or_one (Fr.par (l + 1)) with h' | h' <;>
    simp [h, h', exSign, ZMod.val_one, h11] <;> module

/-- The raising and the lowering operators of two different places of the chain supercommute. -/
theorem superCommutator_E_F_of_ne {i j : ℕ} (hij : i ≠ j) :
    superCommutator (parityPart (R := K) ε) (Fr.E i) (Fr.F j) = 0 := by
  rw [E, F, hG.superCommutator_wedge_wedge (Fr.P_mem i) (Fr.Q_mem (i + 1)) (Fr.P_mem (j + 1))
    (Fr.Q_mem j), Fr.formPair_Q_P, Fr.formPair_P_P, Fr.formPair_Q_Q, Fr.formPair_P_Q hG,
    if_neg (fun h => hij (by omega)), if_neg (fun h => hij h.1)]
  simp

end Bracket

/-! ### The swapped frame -/

/-- The element of the torus with coordinates `tE l`, in the operators `P l ∧ Q l` and
`P (l + 1) ∧ Q (l + 1)`. -/
theorem T_tE {l : ℕ} (hl : l + 1 < r) :
    Fr.T (Fr.tE l) = Fr.D l - (Fr.sg l * Fr.sg (l + 1)) • Fr.D (l + 1) := by
  rw [tE, T_sub, Fr.T_single (by omega), Fr.T_single hl, one_smul]

/-- The operators `P l ∧ Q l` of the torus, from the last one and the supercommutators of the
raising and lowering operators. -/
theorem D_mem {N : Submodule K (Matrix ι ι K)} (hT : ∀ l, l + 1 < r → Fr.T (Fr.tE l) ∈ N)
    (hlast : Fr.D (r - 1) ∈ N) (k : ℕ) :
    ∀ l, l + k + 1 = r → Fr.D l ∈ N := by
  induction k with
  | zero =>
    intro l hl
    have : r - 1 = l := by omega
    rwa [this] at hlast
  | succ k ih =>
    intro l hl
    have h1 := ih (l + 1) (by omega)
    have h2 := hT l (by omega)
    rw [Fr.T_tE (by omega)] at h2
    have h3 := N.add_mem h2 (N.smul_mem (Fr.sg l * Fr.sg (l + 1)) h1)
    rwa [sub_add_cancel] at h3

/-- The raising operators of the swapped frame are multiples of the lowering operators. -/
theorem swap_E (hG : IsSuperForm ε G) (l : ℕ) :
    (Fr.swap hG).E l =
      (-(Fr.sg (l + 1) * exSign K (Fr.par (l + 1)) (Fr.par l))) • Fr.F l := by
  show wedge G (Fr.par l) (Fr.par (l + 1)) (Fr.Q l) (Fr.sg (l + 1) • Fr.P (l + 1)) = _
  rw [wedge_smul_right, wedge_swap (Fr.par (l + 1)) (Fr.par l), F, smul_neg, smul_smul, neg_smul]

/-! ### Walks along the chain -/

section Walk

variable [DecidableEq ι] (hG : IsSuperForm ε G) {N : Submodule K (Matrix ι ι K)}

include hG

/-- If a submodule is stable under the supercommutators with the raising operators, then the
first vector of an operator `P j ∧ b` can be raised along the chain, as long as `b` is orthogonal
to the vectors that are met. -/
theorem wedge_P_mem_of_add (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    {ib : ZMod 2} {b : ι → K} (hb : b ∈ homVec ε ib) (k : ℕ) :
    ∀ i, i + k < r →
      (∀ l, i ≤ l → l < i + k →
        formPair G (Fr.Q (l + 1)) b = 0 ∧ formPair G (Fr.P l) b = 0) →
      wedge G (Fr.par (i + k)) ib (Fr.P (i + k)) b ∈ N →
      wedge G (Fr.par i) ib (Fr.P i) b ∈ N := by
  induction k with
  | zero => exact fun i _ _ h => h
  | succ k ih =>
    intro i hi hl h
    refine ih i (by omega) (fun l h1 h2 => hl l h1 (by omega)) ?_
    have hl' := hl (i + k) (by omega) (by omega)
    refine hG.wedge_mem_of_superCommutator_mem (Fr.P_mem (i + k)) (Fr.Q_mem (i + k + 1))
      (Fr.P_mem (i + k + 1)) hb (hE (i + k) (by omega) _ h) ?_ (Fr.formPair_P_P _ _) hl'.1 hl'.2
    rw [Fr.formPair_Q_P, if_pos ⟨rfl, by omega⟩]
    exact one_ne_zero

/-- The operators `P i ∧ Q j`, `i < j`, of the positive roots `x_i - x_j`. -/
theorem wedge_P_Q_mem_of_lt (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (hEm : ∀ l, l + 1 < r → Fr.E l ∈ N) {i j : ℕ} (hij : i < j) (hj : j < r) :
    wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.Q j) ∈ N := by
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  refine Fr.wedge_P_mem_of_add hG hE (Fr.Q_mem _) k i (by omega)
    (fun l h1 h2 => ⟨Fr.formPair_Q_Q _ _, ?_⟩) (hEm (i + k) hj)
  rw [Fr.formPair_P_Q hG, if_neg]
  omega

/-- The operators `P i ∧ P j` of the positive roots `x_i + x_j`, from those with `i = r - 1`. -/
theorem wedge_P_P_mem (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (hseed : ∀ j, j < r →
      wedge G (Fr.par (r - 1)) (Fr.par j) (Fr.P (r - 1)) (Fr.P j) ∈ N)
    {i j : ℕ} (hi : i < r) (hj : j < r) :
    wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N := by
  have key : ∀ i j, j ≤ i → i < r →
      wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N := by
    intro i j hji hi
    obtain ⟨k, hk⟩ : ∃ k, r - 1 = i + k := ⟨r - 1 - i, by omega⟩
    have h := hseed j (by omega)
    rw [hk] at h
    refine Fr.wedge_P_mem_of_add hG hE (Fr.P_mem j) k i (by omega)
      (fun l h1 h2 => ⟨?_, Fr.formPair_P_P _ _⟩) h
    rw [Fr.formPair_Q_P, if_neg]
    omega
  rcases le_total j i with h | h
  · exact key i j h hi
  · exact wedge_mem_swap (key j i h hj)

omit [DecidableEq ι] in
/-- A submodule that contains the lowering operators of the chain contains the raising operators of
the swapped frame. -/
theorem swap_E_mem (hFm : ∀ l, l + 1 < r → Fr.F l ∈ N) (l : ℕ) (hl : l + 1 < r) :
    (Fr.swap hG).E l ∈ N := by
  rw [swap_E]
  exact N.smul_mem _ (hFm l hl)

/-- A submodule that is stable under the supercommutators with the lowering operators of the chain
is stable under those with the raising operators of the swapped frame. -/
theorem superCommutator_swap_E_mem (hF : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.F l) X ∈ N) (l : ℕ) (hl : l + 1 < r)
    (X : Matrix ι ι K) (hX : X ∈ N) :
    superCommutator (parityPart (R := K) ε) ((Fr.swap hG).E l) X ∈ N := by
  rw [swap_E, map_smul, LinearMap.smul_apply]
  exact N.smul_mem _ (hF l hl X hX)

/-- **The operators of the vectors of a frame.**  A submodule that contains the raising and the
lowering operators of the chain and is stable under the supercommutators with them contains the
operators `x ∧ y` of all the vectors of the frame, as soon as it contains the last operator of
the torus and the operators `P i ∧ P j` and `Q i ∧ Q j`. -/
theorem wedge_mem_of_mem_vecs (hEm : ∀ l, l + 1 < r → Fr.E l ∈ N)
    (hFm : ∀ l, l + 1 < r → Fr.F l ∈ N)
    (hE : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.E l) X ∈ N)
    (hF : ∀ l, l + 1 < r → ∀ X ∈ N,
      superCommutator (parityPart (R := K) ε) (Fr.F l) X ∈ N)
    (hD : Fr.D (r - 1) ∈ N)
    (hPP : ∀ i j, i < r → j < r → wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.P j) ∈ N)
    (hQQ : ∀ i j, i < r → j < r → wedge G (Fr.par i) (Fr.par j) (Fr.Q i) (Fr.Q j) ∈ N)
    {ix iy : ZMod 2} {x y : ι → K} (hx : x ∈ Fr.vecs ix) (hy : y ∈ Fr.vecs iy) :
    wedge G ix iy x y ∈ N := by
  have hPQ : ∀ i j, i < r → j < r →
      wedge G (Fr.par i) (Fr.par j) (Fr.P i) (Fr.Q j) ∈ N := by
    intro i j hi hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact Fr.wedge_P_Q_mem_of_lt hG hE hEm h hj
    · obtain ⟨k, hk⟩ : ∃ k, i + k + 1 = r := ⟨r - 1 - i, by omega⟩
      refine Fr.D_mem (fun l hl => ?_) hD k i hk
      rw [← Fr.superCommutator_E_F hG hl]
      exact hE l hl _ (hFm l hl)
    · have h1 : wedge G (Fr.par j) (Fr.par i) (Fr.Q j) (Fr.sg i • Fr.P i) ∈ N :=
        (Fr.swap hG).wedge_P_Q_mem_of_lt hG (Fr.superCommutator_swap_E_mem hG hF)
          (Fr.swap_E_mem hG hFm) h hi
      rw [wedge_smul_right] at h1
      exact wedge_mem_swap ((N.smul_mem_iff (Fr.sg_ne_zero i)).1 h1)
  obtain ⟨i, hi, rfl, rfl | rfl⟩ := hx <;> obtain ⟨j, hj, rfl, rfl | rfl⟩ := hy
  · exact hPP i j hi hj
  · exact hPQ i j hi hj
  · exact wedge_mem_swap (hPQ j i hj hi)
  · exact hQQ i j hi hj

end Walk

end HypFrame

end LieSuper

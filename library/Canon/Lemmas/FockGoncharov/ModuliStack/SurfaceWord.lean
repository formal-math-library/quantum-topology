/-
The velocities of the relation between the generators of the group of a punctured surface.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.FramedMatrices
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The differential of the surface relation

Let matrices `a_i, b_i, h_k` and upper triangular matrices `t_k` over a field satisfy
`∏ [a_i, b_i] ∏ h_k t_k h_k⁻¹ = c`. The velocities of this product, when the matrices move, span all
matrices unless there are automorphisms: a matrix `Ξ` orthogonal to them for the trace commutes
with the `a_i`, `b_i` and `h_k t_k h_k⁻¹`, and its conjugates by the `h_k` are strictly upper
triangular, so that `1 + Ξ` is an automorphism.

## Main results

* `FockGoncharov.IsOrthogonal.eq_zero`
-/

open Matrix DualNumber TrivSqZeroExt
open scoped MatrixGroups commutatorElement

noncomputable section

namespace FockGoncharov

section Group

variable {G : Type*} [Group G]

/-- A product of a list with one factor multiplied by `z`. -/
theorem prod_ofFn_update {N : ℕ} (F : Fin N → G) (i : Fin N) (z : G) :
    (List.ofFn (Function.update F i (z * F i))).prod =
      Fin.partialProd F i.castSucc * z * (Fin.partialProd F i.castSucc)⁻¹ * (List.ofFn F).prod := by
  induction N with
  | zero => exact i.elim0
  | succ N ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [mul_assoc]
    · have h1 : (fun k : Fin N => Function.update F j.succ (z * F j.succ) k.succ) =
          Function.update (fun k => F k.succ) j (z * F j.succ) := by
        funext k
        rcases eq_or_ne k j with rfl | h
        · simp
        · rw [Function.update_of_ne h, Function.update_of_ne (by simpa using h)]
      rw [h1, ih (fun k => F k.succ) j, ← Fin.succ_castSucc, Fin.partialProd_succ',
        Function.update_of_ne (Fin.succ_ne_zero j).symm]
      simp only [Fin.tail_def]
      group

end Group

section Ring

variable {A : Type*} [Ring A]

/-- The invertible element `1 + εX` of the dual numbers over a ring. -/
def oneAddEps (X : A) : A[ε]ˣ where
  val := 1 + inr X
  inv := 1 - inr X
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

theorem oneAddEps_mul (X Y : A) : oneAddEps X * oneAddEps Y = oneAddEps (X + Y) := by
  ext <;> simp [oneAddEps, add_comm]

theorem oneAddEps_inv (X : A) : (oneAddEps X)⁻¹ = oneAddEps (-X) := by
  rw [inv_eq_iff_mul_eq_one, oneAddEps_mul, add_neg_cancel]
  ext <;> simp [oneAddEps]

/-- The inclusion of the constants. -/
def constUnit : Aˣ →* A[ε]ˣ := Units.map (inlHom A A).toMonoidHom

theorem conj_oneAddEps (g : Aˣ) (X : A) :
    constUnit g * oneAddEps X * (constUnit g)⁻¹ = oneAddEps (g * X * ↑g⁻¹) := by
  rw [← map_inv]
  ext <;> simp [constUnit, oneAddEps]

/-- Moving `a` in the commutator of `a` and `b`. -/
theorem commutatorElement_left (a b : Aˣ) (X : A) :
    ⁅oneAddEps X * constUnit a, constUnit b⁆ =
      oneAddEps (X - ↑(a * b * a⁻¹) * X * ↑(a * b * a⁻¹)⁻¹) * constUnit ⁅a, b⁆ := by
  rw [sub_eq_add_neg, ← oneAddEps_mul, ← oneAddEps_inv, ← conj_oneAddEps]
  simp only [commutatorElement_def, map_mul, map_inv]
  group

/-- Moving `b` in the commutator of `a` and `b`. -/
theorem commutatorElement_right (a b : Aˣ) (X : A) :
    ⁅constUnit a, oneAddEps X * constUnit b⁆ =
      oneAddEps (↑a * X * ↑a⁻¹ - ↑⁅a, b⁆ * X * ↑⁅a, b⁆⁻¹) * constUnit ⁅a, b⁆ := by
  rw [sub_eq_add_neg, ← oneAddEps_mul, ← oneAddEps_inv, ← conj_oneAddEps, ← conj_oneAddEps]
  simp only [commutatorElement_def, map_mul, map_inv]
  group

/-- Moving `h` in the conjugate of `t` by `h`. -/
theorem conj_left (h t : Aˣ) (X : A) :
    oneAddEps X * constUnit h * constUnit t * (oneAddEps X * constUnit h)⁻¹ =
      oneAddEps (X - ↑(h * t * h⁻¹) * X * ↑(h * t * h⁻¹)⁻¹) * constUnit (h * t * h⁻¹) := by
  rw [sub_eq_add_neg, ← oneAddEps_mul, ← oneAddEps_inv, ← conj_oneAddEps]
  simp only [map_mul, map_inv]
  group

/-- Moving `t` in the conjugate of `t` by `h`. -/
theorem conj_right (h t : Aˣ) (X : A) :
    constUnit h * (oneAddEps X * constUnit t) * (constUnit h)⁻¹ =
      oneAddEps (↑h * X * ↑h⁻¹) * constUnit (h * t * h⁻¹) := by
  rw [← conj_oneAddEps]
  simp only [map_mul, map_inv]
  group

end Ring

section Word

variable {G H : Type*} [Group G] [Group H] {g n : ℕ}

theorem map_prod_ofFn (f : G →* H) (c : Fin n → G) :
    f (List.ofFn c).prod = (List.ofFn fun k => f (c k)).prod := by
  simp [map_list_prod, List.map_ofFn, Function.comp_def]

theorem map_partialProd (f : G →* H) (c : Fin n → G) (i : Fin (n + 1)) :
    f (Fin.partialProd c i) = Fin.partialProd (fun k => f (c k)) i := by
  simp [Fin.partialProd, map_list_prod, List.map_take, List.map_ofFn, Function.comp_def]

/-- The word with one commutator multiplied by `z`. -/
theorem surfaceWord_update_left (a b : Fin g → G) (c : Fin n → G) (i : Fin g) {a' b' z : G}
    (h : ⁅a', b'⁆ = z * ⁅a i, b i⁆) :
    surfaceWord (Function.update a i a') (Function.update b i b') c =
      Fin.partialProd (fun j => ⁅a j, b j⁆) i.castSucc * z *
        (Fin.partialProd (fun j => ⁅a j, b j⁆) i.castSucc)⁻¹ * surfaceWord a b c := by
  have h1 : (fun j => ⁅Function.update a i a' j, Function.update b i b' j⁆) =
      Function.update (fun j => ⁅a j, b j⁆) i (z * ⁅a i, b i⁆) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp [h]
    · simp [hj]
  rw [surfaceWord, h1, prod_ofFn_update (fun j => ⁅a j, b j⁆), surfaceWord,
    mul_assoc _ _ (List.prod _)]

/-- The word with one of the last factors multiplied by `z`. -/
theorem surfaceWord_update_right (a b : Fin g → G) (c : Fin n → G) (k : Fin n) (z : G) :
    surfaceWord a b (Function.update c k (z * c k)) =
      ((List.ofFn fun i => ⁅a i, b i⁆).prod * Fin.partialProd c k.castSucc) * z *
        ((List.ofFn fun i => ⁅a i, b i⁆).prod * Fin.partialProd c k.castSucc)⁻¹ *
          surfaceWord a b c := by
  rw [surfaceWord, prod_ofFn_update, surfaceWord]
  group

end Word

section Trace

variable {K : Type*} [Field K] {m g n : ℕ}

/-- The trace of the product with a conjugate. -/
theorem trace_mul_conj (Ξ X : Matrix (Fin m) (Fin m) K) (p : GL (Fin m) K) :
    (Ξ * (p.1 * X * p⁻¹.1)).trace = (p⁻¹.1 * Ξ * p.1 * X).trace := by
  rw [← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]

/-- A matrix with `tr (Ξ (X - pXp⁻¹)) = 0` for all `X` commutes with `p`. -/
theorem commute_of_trace {Ξ : Matrix (Fin m) (Fin m) K} {p : GL (Fin m) K}
    (h : ∀ X, (Ξ * (X - p.1 * X * p⁻¹.1)).trace = 0) : Commute Ξ p.1 := by
  have h1 : Ξ = p⁻¹.1 * Ξ * p.1 := ext_iff_trace_mul_right.2 fun X => by
    rw [← trace_mul_conj, ← sub_eq_zero, ← trace_sub, ← mul_sub, h]
  have h2 := congrArg (p.1 * ·) h1
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h2
  exact h2.symm

/-- A matrix that commutes with `p` is its own conjugate. -/
theorem conj_eq_of_commute {Ξ : Matrix (Fin m) (Fin m) K} {p : GL (Fin m) K} (h : Commute Ξ p.1) :
    p⁻¹.1 * Ξ * p.1 = Ξ := by
  rw [mul_assoc, h.eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- If `tr (Ξ X)` vanishes on the velocities of the commutator of `p` and `q`, then `Ξ` commutes
with `p` and `q`. -/
theorem commute_of_trace_commutatorElement {Ξ : Matrix (Fin m) (Fin m) K} {p q : GL (Fin m) K}
    (hp : ∀ X, (Ξ * (X - (p * q * p⁻¹).1 * X * (p * q * p⁻¹)⁻¹.1)).trace = 0)
    (hq : ∀ X, (Ξ * (p.1 * X * p⁻¹.1 - ⁅p, q⁆.1 * X * ⁅p, q⁆⁻¹.1)).trace = 0) :
    Commute Ξ p.1 ∧ Commute Ξ q.1 := by
  have h1 := conj_eq_of_commute (commute_of_trace hp)
  have h2 : p⁻¹.1 * Ξ * p.1 = ⁅p, q⁆⁻¹.1 * Ξ * ⁅p, q⁆.1 := ext_iff_trace_mul_right.2 fun X => by
    rw [← trace_mul_conj, ← trace_mul_conj, ← sub_eq_zero, ← trace_sub, ← mul_sub, hq]
  have h3 : ⁅p, q⁆⁻¹.1 * Ξ * ⁅p, q⁆.1 = q.1 * Ξ * q⁻¹.1 := by
    have h4 : ⁅p, q⁆ = p * q * p⁻¹ * q⁻¹ := rfl
    rw [h4, mul_inv_rev (p * q * p⁻¹), inv_inv, Units.val_mul, Units.val_mul]
    conv_rhs => rw [← h1]
    simp only [mul_assoc]
  have h5 : p⁻¹.1 * Ξ * p.1 * q.1 = q.1 * (p⁻¹.1 * Ξ * p.1) := by
    have h6 := congrArg (fun X => p⁻¹.1 * X * p.1) (commute_of_trace hp).eq
    simpa [mul_assoc] using h6
  have h7 : p⁻¹.1 * Ξ * p.1 = Ξ := by
    rw [← q.mul_right_inj, ← h5, h2, h3, mul_assoc, Units.inv_mul, mul_one]
  refine ⟨?_, h7 ▸ h5⟩
  have h8 := congrArg (p.1 * ·) h7
  simp only [← mul_assoc, Units.mul_inv, one_mul] at h8
  exact h8

/-- The matrices of dual numbers with value `a`. -/
def IsLift (a' : (Matrix (Fin m) (Fin m) K)[ε]ˣ) (a : GL (Fin m) K) : Prop :=
  a'.1.fst = a.1

theorem isLift_oneAddEps_mul (X : Matrix (Fin m) (Fin m) K) (a : GL (Fin m) K) :
    IsLift (oneAddEps X * constUnit a) a := by
  simp [IsLift, oneAddEps, constUnit]

theorem isLift_constUnit (a : GL (Fin m) K) : IsLift (constUnit a) a := by
  simp [IsLift, constUnit]

theorem forall_isLift_update {N : ℕ} {a : Fin N → GL (Fin m) K} {i : Fin N}
    {a' : (Matrix (Fin m) (Fin m) K)[ε]ˣ} (h : IsLift a' (a i)) (j : Fin N) :
    IsLift (Function.update (fun j => constUnit (a j)) i a' j) (a j) := by
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simpa [hj] using isLift_constUnit (a j)

/-- The infinitesimal part of a conjugate. -/
theorem snd_conj_oneAddEps (p : GL (Fin m) K) (Z : Matrix (Fin m) (Fin m) K) :
    (constUnit p * oneAddEps Z * (constUnit p)⁻¹).1.snd = p.1 * Z * p⁻¹.1 := by
  rw [conj_oneAddEps]
  simp [oneAddEps]

/-- The infinitesimal part of the product with a scalar. -/
theorem snd_mul_scalar (p : (Matrix (Fin m) (Fin m) K)[ε]ˣ) (c : Kˣ) :
    (p * constUnit (GeneralLinearGroup.scalar (Fin m) c)).1.snd = c.1 • p.1.snd := by
  have h : p.1.snd * (GeneralLinearGroup.scalar (Fin m) c).1 = c.1 • p.1.snd := by
    ext i j
    simp [mul_comm]
  rw [← h]
  simp [constUnit]

theorem trace_mul_smul_eq_zero (Ξ X : Matrix (Fin m) (Fin m) K) (c : Kˣ) :
    (Ξ * (c.1 • X)).trace = 0 ↔ (Ξ * X).trace = 0 := by
  rw [mul_smul_comm, trace_smul, smul_eq_zero, or_iff_right c.ne_zero]

/-- The matrix `Ξ` is **orthogonal to the velocities** of the word `∏ [a_i, b_i] ∏ h_k t_k h_k⁻¹`,
when the `a_i`, `b_i`, `h_k` move among all matrices and the `t_k` among the upper triangular
ones. -/
def IsOrthogonal (a b : Fin g → GL (Fin m) K) (h t : Fin n → GL (Fin m) K)
    (Ξ : Matrix (Fin m) (Fin m) K) : Prop :=
  ∀ (a' b' : Fin g → (Matrix (Fin m) (Fin m) K)[ε]ˣ)
    (h' t' : Fin n → (Matrix (Fin m) (Fin m) K)[ε]ˣ),
    (∀ i, IsLift (a' i) (a i)) → (∀ i, IsLift (b' i) (b i)) → (∀ k, IsLift (h' k) (h k)) →
    (∀ k, IsLift (t' k) (t k)) → (∀ k, (t' k).1.snd.BlockTriangular id) →
    (Ξ * (surfaceWord a' b' fun k => h' k * t' k * (h' k)⁻¹).1.snd).trace = 0

variable {a b : Fin g → GL (Fin m) K} {h t : Fin n → GL (Fin m) K} {Ξ : Matrix (Fin m) (Fin m) K}
  {c : Kˣ}

theorem snd_constUnit (p : GL (Fin m) K) : (constUnit p).1.snd = 0 := by
  simp [constUnit]

namespace IsOrthogonal

/-- Orthogonality to the velocities of one commutator. -/
theorem trace_left (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    {i : Fin g} (hi : Commute Ξ (Fin.partialProd (fun j => ⁅a j, b j⁆) i.castSucc).1)
    {p q : (Matrix (Fin m) (Fin m) K)[ε]ˣ} (hp : IsLift p (a i)) (hq : IsLift q (b i))
    {Z : Matrix (Fin m) (Fin m) K} (hZ : ⁅p, q⁆ = oneAddEps Z * constUnit ⁅a i, b i⁆) :
    (Ξ * Z).trace = 0 := by
  have h1 := hΞ (Function.update (fun j => constUnit (a j)) i p)
    (Function.update (fun j => constUnit (b j)) i q) (fun k => constUnit (h k))
    (fun k => constUnit (t k)) (forall_isLift_update hp) (forall_isLift_update hq)
    (fun k => isLift_constUnit _) (fun k => isLift_constUnit _) (fun k => by
      rw [snd_constUnit]
      exact blockTriangular_zero)
  rw [map_commutatorElement] at hZ
  rw [surfaceWord_update_left (fun j => constUnit (a j)) (fun j => constUnit (b j)) _ i hZ] at h1
  simp only [← map_commutatorElement, ← map_inv, ← map_mul, ← map_partialProd, ← map_surfaceWord,
    hw] at h1
  rw [map_inv, snd_mul_scalar, snd_conj_oneAddEps, trace_mul_smul_eq_zero, trace_mul_conj,
    conj_eq_of_commute hi] at h1
  exact h1

/-- Orthogonality to the velocities of one of the last factors. -/
theorem trace_right (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    {k : Fin n} (hk : Commute Ξ ((List.ofFn fun j => ⁅a j, b j⁆).prod *
      Fin.partialProd (fun k => h k * t k * (h k)⁻¹) k.castSucc).1)
    {p q : (Matrix (Fin m) (Fin m) K)[ε]ˣ} (hp : IsLift p (h k)) (hq : IsLift q (t k))
    (hq' : q.1.snd.BlockTriangular id) {Z : Matrix (Fin m) (Fin m) K}
    (hZ : p * q * p⁻¹ = oneAddEps Z * constUnit (h k * t k * (h k)⁻¹)) : (Ξ * Z).trace = 0 := by
  have h1 := hΞ (fun j => constUnit (a j)) (fun j => constUnit (b j))
    (Function.update (fun k => constUnit (h k)) k p)
    (Function.update (fun k => constUnit (t k)) k q) (fun k => isLift_constUnit _)
    (fun k => isLift_constUnit _) (forall_isLift_update hp) (forall_isLift_update hq) (fun j => by
      rcases eq_or_ne j k with rfl | hj
      · simpa using hq'
      · rw [Function.update_of_ne hj, snd_constUnit]
        exact blockTriangular_zero)
  have h2 : (fun j => Function.update (fun k => constUnit (h k)) k p j *
      Function.update (fun k => constUnit (t k)) k q j *
        (Function.update (fun k => constUnit (h k)) k p j)⁻¹) =
      Function.update (fun k => constUnit (h k * t k * (h k)⁻¹)) k
        (oneAddEps Z * constUnit (h k * t k * (h k)⁻¹)) := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · simpa using hZ
    · simp [hj]
  rw [h2, surfaceWord_update_right _ _ (fun k => constUnit (h k * t k * (h k)⁻¹))] at h1
  simp only [← map_commutatorElement, ← map_partialProd, ← map_prod_ofFn, ← map_surfaceWord,
    hw] at h1
  rw [← map_mul, snd_mul_scalar, snd_conj_oneAddEps, trace_mul_smul_eq_zero, trace_mul_conj,
    conj_eq_of_commute hk] at h1
  exact h1

/-- The letters of a commutator commute with an orthogonal matrix if the preceding part of the word
does. -/
theorem commute_left (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    {i : Fin g} (hi : Commute Ξ (Fin.partialProd (fun j => ⁅a j, b j⁆) i.castSucc).1) :
    Commute Ξ (a i).1 ∧ Commute Ξ (b i).1 :=
  commute_of_trace_commutatorElement
    (fun X => hΞ.trace_left hw hi (isLift_oneAddEps_mul X _) (isLift_constUnit _)
      (commutatorElement_left _ _ _))
    (fun X => hΞ.trace_left hw hi (isLift_constUnit _) (isLift_oneAddEps_mul X _)
      (commutatorElement_right _ _ _))

/-- An orthogonal matrix commutes with the products of the first commutators. -/
theorem commute_partialProd_left (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c) (i : Fin (g + 1)) :
    Commute Ξ (Fin.partialProd (fun j => ⁅a j, b j⁆) i).1 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i hi =>
    obtain ⟨ha, hb⟩ := hΞ.commute_left hw hi
    rw [Fin.partialProd_succ]
    exact hi.mul_right (((ha.mul_right hb).mul_right ha.units_inv_right).mul_right
      hb.units_inv_right)

/-- The last factors commute with an orthogonal matrix if the preceding part of the word does. -/
theorem commute_right (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    {k : Fin n} (hk : Commute Ξ ((List.ofFn fun j => ⁅a j, b j⁆).prod *
      Fin.partialProd (fun k => h k * t k * (h k)⁻¹) k.castSucc).1) :
    Commute Ξ (h k * t k * (h k)⁻¹).1 :=
  commute_of_trace fun X => hΞ.trace_right hw hk (isLift_oneAddEps_mul X _) (isLift_constUnit _)
    (by
      rw [snd_constUnit]
      exact blockTriangular_zero) (conj_left _ _ _)

/-- An orthogonal matrix commutes with the products of the first factors. -/
theorem commute_partialProd_right (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c) (k : Fin (n + 1)) :
    Commute Ξ ((List.ofFn fun j => ⁅a j, b j⁆).prod *
      Fin.partialProd (fun k => h k * t k * (h k)⁻¹) k).1 := by
  induction k using Fin.induction with
  | zero =>
    have h1 := hΞ.commute_partialProd_left hw (Fin.last g)
    rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp)] at h1
    simpa using h1
  | succ k hk =>
    rw [Fin.partialProd_succ, ← mul_assoc]
    exact hk.mul_right (hΞ.commute_right hw hk)

/-- An orthogonal matrix is orthogonal to the conjugates of upper triangular matrices. -/
theorem trace_triangular (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    (ht : ∀ k, (t k).1.BlockTriangular id) (k : Fin n) {τ : Matrix (Fin m) (Fin m) K}
    (hτ : τ.BlockTriangular id) : ((h k)⁻¹.1 * Ξ * (h k).1 * τ).trace = 0 := by
  rw [← trace_mul_conj]
  refine hΞ.trace_right hw (hΞ.commute_partialProd_right hw k.castSucc) (isLift_constUnit _)
    (isLift_oneAddEps_mul τ _) ?_ (conj_right _ _ _)
  have h1 : (oneAddEps τ * constUnit (t k)).1.snd = τ * (t k).1 := by
    simp [oneAddEps, constUnit]
  rw [h1]
  exact hτ.mul (ht k)

/-- The conjugates of an orthogonal matrix by the `h_k` are strictly upper triangular. -/
theorem apply_eq_zero (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    (ht : ∀ k, (t k).1.BlockTriangular id) (k : Fin n) {i j : Fin m} (hij : j ≤ i) :
    ((h k)⁻¹.1 * Ξ * (h k).1) i j = 0 := by
  have h1 := hΞ.trace_triangular hw ht k (τ := single j i 1) fun p q hpq => by
    rw [single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hij (not_le.2 hpq)
  simpa [trace_mul_single] using h1

/-- The conjugates of `1 + Ξ` by the `h_k` are upper triangular with diagonal entries `1`. -/
theorem conj_one_add_apply (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    (ht : ∀ k, (t k).1.BlockTriangular id) (k : Fin n) {i j : Fin m} (hij : j ≤ i) :
    ((h k)⁻¹.1 * (1 + Ξ) * (h k).1) i j = (1 : Matrix (Fin m) (Fin m) K) i j := by
  rw [mul_add, add_mul, mul_one, Units.inv_mul, Matrix.add_apply, hΞ.apply_eq_zero hw ht k hij,
    add_zero]

/-- The sum of `1` and an orthogonal matrix is invertible. -/
theorem isUnit_det (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    (ht : ∀ k, (t k).1.BlockTriangular id) (k : Fin n) : IsUnit (1 + Ξ).det := by
  have h0 : ((h k)⁻¹.1 * (1 + Ξ) * (h k).1).IsUpperTriangular := fun i j hij =>
    (hΞ.conj_one_add_apply hw ht k (le_of_lt hij)).trans (one_apply_ne (ne_of_gt hij))
  have h1 : ((h k)⁻¹.1 * (1 + Ξ) * (h k).1).det = 1 := by
    rw [det_of_isUpperTriangular h0]
    exact Finset.prod_eq_one fun i _ => by
      rw [hΞ.conj_one_add_apply hw ht k le_rfl, one_apply_eq]
  rw [det_mul, det_mul] at h1
  exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left (h1 ▸ isUnit_one))

/-- **No matrix is orthogonal to the velocities of the word where the framed representation has no
automorphisms.** -/
theorem eq_zero (hΞ : IsOrthogonal a b h t Ξ)
    (hw : surfaceWord a b (fun k => h k * t k * (h k)⁻¹) = .scalar (Fin m) c)
    (ht : ∀ k, (t k).1.BlockTriangular id) (k : Fin n)
    (hstab : ∀ x : GL (Fin m) K, (∀ i, Commute x (a i)) → (∀ i, Commute x (b i)) →
      (∀ k, Commute x (h k * t k * (h k)⁻¹)) →
      (∀ k, ((h k)⁻¹ * x * h k).1.BlockTriangular id) → ∃ c : K, x.1 = c • 1) : Ξ = 0 := by
  let x : GL (Fin m) K := GeneralLinearGroup.mk'' (1 + Ξ) (hΞ.isUnit_det hw ht k)
  have hx (p : GL (Fin m) K) (hp : Commute Ξ p.1) : Commute x p :=
    Units.ext ((Commute.one_left _).add_left hp)
  have hleft (i : Fin g) := hΞ.commute_left hw (hΞ.commute_partialProd_left hw i.castSucc)
  obtain ⟨c, hc⟩ := hstab x (fun i => hx _ (hleft i).1) (fun i => hx _ (hleft i).2)
    (fun k => hx _ (hΞ.commute_right hw (hΞ.commute_partialProd_right hw k.castSucc)))
    fun k i j hij => (hΞ.conj_one_add_apply hw ht k (le_of_lt hij)).trans
      (one_apply_ne (ne_of_gt hij))
  have h1 : 1 + Ξ = c • (1 : Matrix (Fin m) (Fin m) K) := hc
  ext i j
  have h2 := hΞ.conj_one_add_apply hw ht k (le_refl i)
  rw [h1, mul_smul_comm, mul_one, smul_mul_assoc, Units.inv_mul, Matrix.smul_apply, one_apply_eq,
    smul_eq_mul, mul_one] at h2
  rw [h2, one_smul, add_eq_left] at h1
  rw [h1]

end IsOrthogonal

end Trace

end FockGoncharov

/-
Existence of sign assignments on a toroidal grid, with signs from the Clifford algebra.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.QuotientGroup.Basic
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.Grid.Juxt

/-!
# Signs from the Clifford algebra and the existence of sign assignments

This file proves that every toroidal grid has a sign assignment
(`Grid.nonempty_signAssignment`), the existence half of Theorem 4.2 of Manolescu, Ozsváth, Szabó
and Thurston. The sign of an empty rectangle only depends on its initial state `x` and on the
ordered pair `(a, b)` of the vertical circles of its left and right sides; it is the sign
`s x a b` of `Grid.exists_spinSign`. These signs are such that the product of the signs along a
two-step word `x → x * swap a b → x * swap a b * swap c d` is

* `-1` when the second step is `(a, b)` again (a vertical annulus),
* `1` when the second step is `(b, a)` (a horizontal annulus),
* opposite to the product along `(c, d)`, `(a, b)` when the two pairs are disjoint,
* opposite for a head-to-tail word (`b = c` or `a = d`) and a same-side word (`a' = c'` or
  `b' = d'`) with the same product of transpositions.

By `Grid.juxt_eq_juxt_cases`, `Grid.cols_of_juxt_eq_vAnnulus` and `Grid.cols_of_juxt_eq_hAnnulus`
these are exactly the cases that occur in the three properties of a sign assignment.

## Construction

In the Clifford algebra over `ℚ` of the negative definite form on `ℚⁿ`, so that the basis vectors
square to `-1`, the vectors `vec a b = e_a - e_b` satisfy `vec a b * vec a b = -2`,
`vec b a = -vec a b`, they anticommute for disjoint pairs, and
`vec b c * vec a b * vec b c = 2 • vec a c`. Hence their classes modulo nonzero scalars satisfy
the relations of the Coxeter presentation of the symmetric group, and
`Equiv.Perm.exists_lift_of_coxeter_relations` gives a homomorphism `φ` from the symmetric group
to the units of the Clifford algebra modulo scalars sending `swap a b` to the class of `vec a b`
(`Grid.SpinSign.exists_hom`). Choose a representative `rep φ x` of every `φ x`. Then
`rep φ (x * swap a b) = q • (rep φ x * vec a b)` for a unique nonzero rational `q`, and
`s x a b` is the sign of `q` (`Grid.SpinSign.stepSign`). The product of the signs along a
two-step word is the sign of the scalar comparing `rep φ` of the end with
`rep φ x * (vec a b * vec c d)`, so two words with the same end are compared through their
products of vectors; the grade reversal of the Clifford algebra determines the scalar between a
head-to-tail product and a same-side product.
-/

namespace Grid

namespace SpinSign

open CliffordAlgebra

variable (n : ℕ)

/-- The negative definite quadratic form `-(x₀² + ⋯ + x_(n-1)²)` on `ℚⁿ`. -/
noncomputable def form : QuadraticForm ℚ (Fin n → ℚ) :=
  QuadraticMap.weightedSumSquares ℚ fun _ : Fin n => (-1 : ℚ)

variable {n}

/-- The difference of two basis vectors. -/
noncomputable def root (a b : Fin n) : Fin n → ℚ := Pi.single a 1 - Pi.single b 1

/-- The value of the form: minus the sum of the squares of the coordinates. -/
theorem form_apply (u : Fin n → ℚ) : form n u = -∑ i, u i * u i := by
  simp [form, QuadraticMap.weightedSumSquares_apply]

/-- The polar form of the form: minus twice the standard scalar product. -/
theorem polar_form (u w : Fin n → ℚ) :
    QuadraticMap.polar (form n) u w = -2 * ∑ i, u i * w i := by
  simp only [QuadraticMap.polar, form_apply, Pi.add_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The standard scalar product of two differences of basis vectors. -/
theorem sum_root_mul_root (a b c d : Fin n) :
    ∑ i, root a b i * root c d i =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) - (if b = c then 1 else 0)
        + (if b = d then 1 else 0) := by
  simp only [root, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero]
  simp [Finset.sum_ite_eq, eq_comm]
  ring

/-- Exchanging the two basis vectors changes the sign of their difference. -/
theorem root_swap (a b : Fin n) : root b a = -root a b := by
  unfold root
  rw [neg_sub]

/-- Differences of basis vectors add up along a chain. -/
theorem root_add_root (a b c : Fin n) : root a b + root b c = root a c := by
  unfold root
  rw [sub_add_sub_cancel]

/-- The form takes the value `-2` on the difference of two different basis vectors. -/
theorem form_root {a b : Fin n} (h : a ≠ b) : form n (root a b) = -2 := by
  rw [form_apply, sum_root_mul_root, if_pos rfl, if_neg h, if_neg (Ne.symm h), if_pos rfl]
  norm_num

/-- The vector `e_a - e_b` in the Clifford algebra. -/
noncomputable def vec (a b : Fin n) : CliffordAlgebra (form n) := ι (form n) (root a b)

/-- Exchanging the two columns changes the sign of the vector. -/
theorem vec_swap (a b : Fin n) : vec b a = -vec a b := by
  unfold vec
  rw [root_swap, map_neg]

/-- The vector of two different columns squares to `-2`. -/
theorem vec_mul_self {a b : Fin n} (h : a ≠ b) : vec a b * vec a b = -2 := by
  unfold vec
  rw [ι_sq_scalar, form_root h, map_neg, map_ofNat]

/-- Vectors of two disjoint pairs of columns anticommute. -/
theorem vec_mul_vec_of_disjoint {a b c d : Fin n} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : vec a b * vec c d = -(vec c d * vec a b) := by
  unfold vec
  have h := ι_mul_ι_add_swap (Q := form n) (root a b) (root c d)
  rw [polar_form, sum_root_mul_root, if_neg hac, if_neg had, if_neg hbc, if_neg hbd] at h
  simp only [sub_self, add_zero, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Conjugating the vector of a pair of columns by the vector of an adjacent pair. -/
theorem vec_mul_vec_mul_vec {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    vec b c * vec a b * vec b c = (2 : ℚ) • vec a c := by
  unfold vec
  rw [ι_mul_ι_mul_ι, polar_form, sum_root_mul_root, form_root hbc, if_neg (Ne.symm hab),
    if_pos rfl, if_neg (Ne.symm hac), if_neg (Ne.symm hbc), ← map_smul]
  congr 1
  rw [← root_add_root a b c]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The scalar `-2` is inverted by `-1/2`. -/
theorem neg_half_smul_neg_two :
    (-(1 / 2) : ℚ) • (-2 : CliffordAlgebra (form n)) = 1 := by
  have h2 : (-2 : CliffordAlgebra (form n)) = algebraMap ℚ _ (-2) := by
    rw [map_neg, map_ofNat]
  rw [h2, Algebra.smul_def, ← map_mul]
  norm_num

/-- The vector of a pair of distinct columns, as a unit of the Clifford algebra. -/
noncomputable def vecUnit (a b : Fin n) (h : a ≠ b) : (CliffordAlgebra (form n))ˣ where
  val := vec a b
  inv := (-(1 / 2) : ℚ) • vec a b
  val_inv := by
    rw [mul_smul_comm, vec_mul_self h, neg_half_smul_neg_two]
  inv_val := by
    rw [smul_mul_assoc, vec_mul_self h, neg_half_smul_neg_two]

/-- The underlying element of `vecUnit a b h` is `vec a b`. -/
theorem coe_vecUnit (a b : Fin n) (h : a ≠ b) :
    ((vecUnit a b h : (CliffordAlgebra (form n))ˣ) : CliffordAlgebra (form n)) = vec a b := rfl

variable (n) in
/-- The nonzero scalars, as a subgroup of the units of the Clifford algebra. -/
noncomputable def scalars : Subgroup (CliffordAlgebra (form n))ˣ :=
  (Units.map (algebraMap ℚ (CliffordAlgebra (form n)) : ℚ →* CliffordAlgebra (form n))).range

/-- The scalars are central, so they form a normal subgroup of the units. -/
instance : (scalars n).Normal := by
  refine ⟨fun u hu g => ?_⟩
  obtain ⟨q, rfl⟩ := hu
  refine ⟨q, ?_⟩
  apply Units.ext
  simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_mul]
  rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

/-- Two units that differ by a nonzero scalar have the same class modulo scalars. -/
theorem mk_eq_mk_of_smul {g h : (CliffordAlgebra (form n))ˣ} {q : ℚ} (hq : q ≠ 0)
    (e : (g : CliffordAlgebra (form n)) = q • (h : CliffordAlgebra (form n))) :
    (QuotientGroup.mk g : (CliffordAlgebra (form n))ˣ ⧸ scalars n) = QuotientGroup.mk h := by
  have e' : g = h * Units.map (algebraMap ℚ (CliffordAlgebra (form n)) :
      ℚ →* CliffordAlgebra (form n)) (Units.mk0 q hq) := by
    apply Units.ext
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0]
    rw [e, ← Algebra.commutes, Algebra.smul_def]
  rw [e']
  exact QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩

/-- Two units with the same class modulo scalars differ by a nonzero scalar. -/
theorem exists_smul_of_mk_eq_mk {g h : (CliffordAlgebra (form n))ˣ}
    (e : (QuotientGroup.mk g : (CliffordAlgebra (form n))ˣ ⧸ scalars n) = QuotientGroup.mk h) :
    ∃ q : ℚ, q ≠ 0 ∧ (g : CliffordAlgebra (form n)) = q • (h : CliffordAlgebra (form n)) := by
  obtain ⟨q, hq⟩ := QuotientGroup.eq.1 e.symm
  refine ⟨q, q.ne_zero, ?_⟩
  have e' : g = h * Units.map (algebraMap ℚ (CliffordAlgebra (form n)) :
      ℚ →* CliffordAlgebra (form n)) q := by
    rw [hq, mul_inv_cancel_left]
  rw [e']
  simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe]
  rw [← Algebra.commutes, Algebra.smul_def]

/-- The mirror image of `vec_mul_vec_mul_vec`. -/
theorem vec_mul_vec_mul_vec' {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    vec a b * vec b c * vec a b = (2 : ℚ) • vec a c := by
  unfold vec
  rw [ι_mul_ι_mul_ι, polar_form, sum_root_mul_root, form_root hab, if_neg hab,
    if_neg hac, if_pos rfl, if_neg hbc, ← map_smul]
  congr 1
  rw [← root_add_root a b c]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- The class modulo scalars of the vector of a pair of distinct columns. -/
noncomputable def cls (a b : Fin n) (h : a ≠ b) : (CliffordAlgebra (form n))ˣ ⧸ scalars n :=
  QuotientGroup.mk (vecUnit a b h)

/-- The class of the vector of a pair of columns does not depend on the proof that they differ. -/
theorem cls_congr {a a' b b' : Fin n} (ha : a = a') (hb : b = b') (h : a ≠ b) (h' : a' ≠ b') :
    cls a b h = cls a' b' h' := by
  subst ha hb
  rfl

/-- The two orders of a pair of columns give the same class modulo scalars. -/
theorem cls_swap {a b : Fin n} (h : a ≠ b) : cls b a (Ne.symm h) = cls a b h := by
  refine mk_eq_mk_of_smul (q := -1) (by norm_num) ?_
  rw [coe_vecUnit, coe_vecUnit, vec_swap, neg_smul, one_smul]

/-- The class of the vector of a pair of columns is an involution. -/
theorem cls_mul_self {a b : Fin n} (h : a ≠ b) : cls a b h * cls a b h = 1 := by
  unfold cls
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_one]
  refine mk_eq_mk_of_smul (q := -2) (by norm_num) ?_
  rw [Units.val_mul, coe_vecUnit, vec_mul_self h, Units.val_one]
  have h2 : (-2 : CliffordAlgebra (form n)) = algebraMap ℚ _ (-2) := by
    rw [map_neg, map_ofNat]
  rw [h2, Algebra.smul_def, mul_one]

/-- The classes of the vectors of two disjoint pairs of columns commute. -/
theorem cls_comm {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) : cls a b hab * cls c d hcd = cls c d hcd * cls a b hab := by
  unfold cls
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine mk_eq_mk_of_smul (q := -1) (by norm_num) ?_
  rw [Units.val_mul, Units.val_mul, coe_vecUnit, coe_vecUnit,
    vec_mul_vec_of_disjoint hac had hbc hbd, neg_smul, one_smul]

/-- Conjugating the class of `(a, b)` by the class of `(b, c)` gives the class of `(a, c)`. -/
theorem cls_conj {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cls b c hbc * cls a b hab * cls b c hbc = cls a c hac := by
  unfold cls
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine mk_eq_mk_of_smul (q := 2) (by norm_num) ?_
  rw [Units.val_mul, Units.val_mul, coe_vecUnit, coe_vecUnit, coe_vecUnit,
    vec_mul_vec_mul_vec hab hbc hac]

/-- Conjugating the class of `(b, c)` by the class of `(a, b)` gives the class of `(a, c)`. -/
theorem cls_conj' {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    cls a b hab * cls b c hbc * cls a b hab = cls a c hac := by
  unfold cls
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  refine mk_eq_mk_of_smul (q := 2) (by norm_num) ?_
  rw [Units.val_mul, Units.val_mul, coe_vecUnit, coe_vecUnit, coe_vecUnit,
    vec_mul_vec_mul_vec' hab hbc hac]

/-- The transpositions are sent to the classes of the vectors, by a homomorphism from the
symmetric group to the units of the Clifford algebra modulo scalars. -/
theorem exists_hom (m : ℕ) :
    ∃ φ : Equiv.Perm (Fin (m + 1)) →* (CliffordAlgebra (form (m + 1)))ˣ ⧸ scalars (m + 1),
      ∀ (a b : Fin (m + 1)) (h : a ≠ b), φ (Equiv.swap a b) = cls a b h := by
  have hne : ∀ i : Fin m, i.castSucc ≠ i.succ := fun i => (Fin.castSucc_lt_succ).ne
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations
    (fun i : Fin m => cls i.castSucc i.succ (hne i))
    (fun i => cls_mul_self (hne i))
    (fun i j hij => by
      refine cls_comm (hne i) (hne j) ?_ ?_ ?_ ?_ <;>
        · intro h
          have := congrArg Fin.val h
          simp at this
          omega)
    (fun i j hij => by
      have hb : j.castSucc = i.succ := Fin.ext (by simp; omega)
      have hbc : i.succ ≠ j.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      have hac : i.castSucc ≠ j.succ := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [cls_congr hb rfl (hne j) hbc, cls_conj' (hne i) hbc hac, cls_conj (hne i) hbc hac])
  refine ⟨φ, ?_⟩
  have base : ∀ (a b : Fin (m + 1)) (h : a ≠ b), (a : ℕ) + 1 = b →
      φ (Equiv.swap a b) = cls a b h := by
    intro a b h hd
    have ha : (a : ℕ) < m := by omega
    have e1 : a = (⟨a, ha⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : b = (⟨a, ha⟩ : Fin m).succ := Fin.ext (by simp; omega)
    rw [cls_congr e1 e2 h (hne _), ← hφ ⟨a, ha⟩]
    congr 1
    rw [← e1, ← e2]
  have key : ∀ (d : ℕ) (a b : Fin (m + 1)) (h : a ≠ b), (a : ℕ) + d + 1 = b →
      φ (Equiv.swap a b) = cls a b h := by
    intro d
    induction d with
    | zero =>
      intro a b h hd
      exact base a b h (by omega)
    | succ d ih =>
      intro a b h hd
      have hc : (b : ℕ) - 1 < m + 1 := by omega
      have hcv : ((⟨(b : ℕ) - 1, hc⟩ : Fin (m + 1)) : ℕ) = (b : ℕ) - 1 := rfl
      have hac : a ≠ ⟨(b : ℕ) - 1, hc⟩ := by
        intro h'
        have := congrArg Fin.val h'
        omega
      have hcb : (⟨(b : ℕ) - 1, hc⟩ : Fin (m + 1)) ≠ b := by
        intro h'
        have := congrArg Fin.val h'
        omega
      have e := Equiv.swap_mul_swap_mul_swap hac h
      rw [Equiv.swap_comm a b, ← e, map_mul, map_mul, ih a _ hac (by omega),
        base _ b hcb (by omega), cls_conj hac hcb h]
  intro a b h
  rcases lt_or_gt_of_ne h with hlt | hlt
  · have hlt' : (a : ℕ) < b := hlt
    exact key ((b : ℕ) - a - 1) a b h (by omega)
  · have hlt' : (b : ℕ) < a := hlt
    rw [Equiv.swap_comm, key ((a : ℕ) - b - 1) b a (Ne.symm h) (by omega), cls_swap h]

/-- The scalars embed into the Clifford algebra. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap ℚ (CliffordAlgebra (form n))) := by
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  exact (algebraMap ℚ (CliffordAlgebra (form n))).injective

/-- A unit of the Clifford algebra determines the scalar it is multiplied by. -/
theorem eq_of_smul_unit_eq (u : (CliffordAlgebra (form n))ˣ) {p q : ℚ}
    (h : p • (u : CliffordAlgebra (form n)) = q • (u : CliffordAlgebra (form n))) : p = q := by
  apply algebraMap_injective (n := n)
  have h' := congrArg (fun w => w * ((u⁻¹ : (CliffordAlgebra (form n))ˣ) :
    CliffordAlgebra (form n))) h
  simpa only [Algebra.smul_def, mul_assoc, Units.mul_inv, mul_one] using h'

/-- The sign of a rational number, as a unit of the integers. -/
def sgn (q : ℚ) : ℤˣ := if 0 < q then 1 else -1

/-- The sign of a positive rational number is `1`. -/
theorem sgn_of_pos {q : ℚ} (h : 0 < q) : sgn q = 1 := if_pos h

/-- The sign of a negative rational number is `-1`. -/
theorem sgn_of_neg {q : ℚ} (h : q < 0) : sgn q = -1 := if_neg (not_lt.2 h.le)

/-- The sign of a product of nonzero rational numbers is the product of the signs. -/
theorem sgn_mul {p q : ℚ} (hp : p ≠ 0) (hq : q ≠ 0) : sgn (p * q) = sgn p * sgn q := by
  rcases lt_or_gt_of_ne hp with hp' | hp' <;> rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [sgn_of_neg hp', sgn_of_neg hq', sgn_of_pos (mul_pos_of_neg_of_neg hp' hq')]
    rfl
  · rw [sgn_of_neg hp', sgn_of_pos hq', sgn_of_neg (mul_neg_of_neg_of_pos hp' hq')]
    rfl
  · rw [sgn_of_pos hp', sgn_of_neg hq', sgn_of_neg (mul_neg_of_pos_of_neg hp' hq')]
    rfl
  · rw [sgn_of_pos hp', sgn_of_pos hq', sgn_of_pos (mul_pos hp' hq')]
    rfl

/-- The sum of a product of two vectors and of the product in the other order. -/
theorem vec_mul_vec_add_swap (a b c d : Fin n) :
    vec a b * vec c d + vec c d * vec a b =
      algebraMap ℚ _ (-2 * ((if a = c then 1 else 0) - (if a = d then 1 else 0)
        - (if b = c then 1 else 0) + (if b = d then 1 else 0))) := by
  unfold vec
  rw [ι_mul_ι_add_swap, polar_form, sum_root_mul_root]

section Lift

variable (φ : Equiv.Perm (Fin n) →* (CliffordAlgebra (form n))ˣ ⧸ scalars n)

/-- A chosen representative of the class of a permutation. -/
noncomputable def rep (x : Equiv.Perm (Fin n)) : (CliffordAlgebra (form n))ˣ :=
  (φ x).out

/-- The class of the chosen representative of `φ x` is `φ x`. -/
theorem mk_rep (x : Equiv.Perm (Fin n)) :
    (QuotientGroup.mk (rep φ x) : (CliffordAlgebra (form n))ˣ ⧸ scalars n) = φ x :=
  QuotientGroup.out_eq' _

open Classical in
/-- The sign of the scalar by which the chosen representative of `x * swap a b` differs from the
product of the chosen representative of `x` and the vector of the columns `a`, `b`. -/
noncomputable def stepSign (x : Equiv.Perm (Fin n)) (a b : Fin n) : ℤˣ :=
  if ∃ q : ℚ, 0 < q ∧ (rep φ (x * Equiv.swap a b) : CliffordAlgebra (form n)) =
    q • ((rep φ x : CliffordAlgebra (form n)) * vec a b) then 1 else -1

variable {φ}

variable (hφ : ∀ (a b : Fin n) (h : a ≠ b), φ (Equiv.swap a b) = cls a b h)

include hφ

/-- The chosen representative of `x * swap a b` is a nonzero scalar multiple of the product of the
chosen representative of `x` and the vector of `(a, b)`, and `stepSign φ x a b` is the sign of
that scalar. -/
theorem exists_rep_eq_smul (x : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    ∃ q : ℚ, q ≠ 0 ∧ (rep φ (x * Equiv.swap a b) : CliffordAlgebra (form n)) =
      q • ((rep φ x : CliffordAlgebra (form n)) * vec a b) ∧ stepSign φ x a b = sgn q := by
  have e : (QuotientGroup.mk (rep φ (x * Equiv.swap a b)) :
      (CliffordAlgebra (form n))ˣ ⧸ scalars n) = QuotientGroup.mk (rep φ x * vecUnit a b h) := by
    rw [mk_rep, map_mul, hφ a b h, QuotientGroup.mk_mul, mk_rep]
    rfl
  obtain ⟨q, hq, e'⟩ := exists_smul_of_mk_eq_mk e
  rw [Units.val_mul, coe_vecUnit] at e'
  refine ⟨q, hq, e', ?_⟩
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · rw [sgn_of_neg hq']
    refine if_neg ?_
    rintro ⟨p, hp, ep⟩
    have hpq : p = q := by
      refine eq_of_smul_unit_eq (rep φ x * vecUnit a b h) ?_
      rw [Units.val_mul, coe_vecUnit, ← ep, ← e']
    rw [hpq] at hp
    exact lt_asymm hp hq'
  · rw [sgn_of_pos hq']
    exact if_pos ⟨q, hq', e'⟩

/-- The chosen representative of the end of a two-step word is a nonzero scalar multiple of the
product of the chosen representative of its start and the two vectors, and the product of the two
signs is the sign of that scalar. -/
theorem exists_rep_eq_smul_two (x : Equiv.Perm (Fin n)) {a b c d : Fin n} (hab : a ≠ b)
    (hcd : c ≠ d) :
    ∃ q : ℚ, q ≠ 0 ∧ (rep φ (x * Equiv.swap a b * Equiv.swap c d) : CliffordAlgebra (form n)) =
      q • ((rep φ x : CliffordAlgebra (form n)) * (vec a b * vec c d)) ∧
      stepSign φ x a b * stepSign φ (x * Equiv.swap a b) c d = sgn q := by
  obtain ⟨p, hp, ep, sp⟩ := exists_rep_eq_smul hφ x hab
  obtain ⟨q, hq, eq, sq⟩ := exists_rep_eq_smul hφ (x * Equiv.swap a b) hcd
  refine ⟨p * q, mul_ne_zero hp hq, ?_, ?_⟩
  · rw [eq, ep, smul_mul_assoc, smul_smul, mul_assoc, mul_comm q p]
  · rw [sp, sq, sgn_mul hp hq]

/-- Two words of two transpositions with the same product, whose products of vectors differ by
the scalar `ε`, have products of signs that differ by the sign of `ε`. -/
theorem stepSign_mul_stepSign_eq (x : Equiv.Perm (Fin n)) {a b c d a' b' c' d' : Fin n}
    (hab : a ≠ b) (hcd : c ≠ d) (hab' : a' ≠ b') (hcd' : c' ≠ d') {ε : ℚ} (hε : ε ≠ 0)
    (hs : Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d')
    (hv : vec a b * vec c d = ε • (vec a' b' * vec c' d')) :
    stepSign φ x a b * stepSign φ (x * Equiv.swap a b) c d =
      sgn ε * (stepSign φ x a' b' * stepSign φ (x * Equiv.swap a' b') c' d') := by
  obtain ⟨p, hp, ep, sp⟩ := exists_rep_eq_smul_two hφ x hab hcd
  obtain ⟨q, hq, eq, sq⟩ := exists_rep_eq_smul_two hφ x hab' hcd'
  rw [mul_assoc, hs, ← mul_assoc, eq, hv, mul_smul_comm, smul_smul] at ep
  have hpq : q = p * ε := by
    refine eq_of_smul_unit_eq (rep φ x * vecUnit a' b' hab' * vecUnit c' d' hcd') ?_
    rw [Units.val_mul, Units.val_mul, coe_vecUnit, coe_vecUnit, mul_assoc]
    exact ep
  rw [sp, sq, hpq, sgn_mul hp hε, mul_left_comm, ← mul_assoc, mul_assoc, Int.units_mul_self,
    mul_one]

/-- Going back by the same ordered pair of columns: the product of the two signs is `-1`. -/
theorem stepSign_mul_stepSign_self (x : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    stepSign φ x a b * stepSign φ (x * Equiv.swap a b) a b = -1 := by
  obtain ⟨p, hp, ep, sp⟩ := exists_rep_eq_smul_two hφ x h h
  rw [mul_assoc, Equiv.swap_mul_self, mul_one, vec_mul_self h] at ep
  have h2 : (-2 : CliffordAlgebra (form n)) = algebraMap ℚ _ (-2) := by
    rw [map_neg, map_ofNat]
  rw [h2, ← Algebra.commutes, ← Algebra.smul_def, smul_smul] at ep
  have hp' : (1 : ℚ) = p * -2 := by
    refine eq_of_smul_unit_eq (rep φ x) ?_
    rw [one_smul]
    exact ep
  rw [sp]
  exact sgn_of_neg (by linarith)

/-- Going back by the reversed pair of columns: the product of the two signs is `1`. -/
theorem stepSign_mul_stepSign_swap (x : Equiv.Perm (Fin n)) {a b : Fin n} (h : a ≠ b) :
    stepSign φ x a b * stepSign φ (x * Equiv.swap a b) b a = 1 := by
  obtain ⟨p, hp, ep, sp⟩ := exists_rep_eq_smul_two hφ x h (Ne.symm h)
  rw [mul_assoc, Equiv.swap_comm b a, Equiv.swap_mul_self, mul_one, vec_swap a b, mul_neg,
    vec_mul_self h, neg_neg] at ep
  have h2 : (2 : CliffordAlgebra (form n)) = algebraMap ℚ _ 2 := by
    rw [map_ofNat]
  rw [h2, ← Algebra.commutes, ← Algebra.smul_def, smul_smul] at ep
  have hp' : (1 : ℚ) = p * 2 := by
    refine eq_of_smul_unit_eq (rep φ x) ?_
    rw [one_smul]
    exact ep
  rw [sp]
  exact sgn_of_pos (by linarith)

/-- The two orders of two disjoint pairs of columns have opposite products of signs. -/
theorem stepSign_mul_stepSign_of_disjoint (x : Equiv.Perm (Fin n)) {a b c d : Fin n} (hab : a ≠ b)
    (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    stepSign φ x a b * stepSign φ (x * Equiv.swap a b) c d =
      -(stepSign φ x c d * stepSign φ (x * Equiv.swap c d) a b) := by
  have hs : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b :=
    (Equiv.Perm.disjoint_swap_swap (by simp [hab, hcd, hac, had, hbc, hbd])).commute
  rw [stepSign_mul_stepSign_eq hφ x hab hcd hcd hab (ε := -1) (by norm_num) hs
    (by rw [vec_mul_vec_of_disjoint hac had hbc hbd, neg_smul, one_smul]),
    sgn_of_neg (by norm_num), neg_one_mul]

/-- A head-to-tail word and a same-side word with the same product have opposite products of
signs. -/
theorem stepSign_mul_stepSign_of_headToTail_of_sameSide (x : Equiv.Perm (Fin n))
    {a b c d a' b' c' d' : Fin n} (hab : a ≠ b) (hcd : c ≠ d) (hab' : a' ≠ b') (hcd' : c' ≠ d')
    (hs : Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d')
    (hht : b = c ∨ a = d) (hss : a' = c' ∨ b' = d') :
    stepSign φ x a b * stepSign φ (x * Equiv.swap a b) c d =
      -(stepSign φ x a' b' * stepSign φ (x * Equiv.swap a' b') c' d') := by
  have e : (QuotientGroup.mk (vecUnit a b hab * vecUnit c d hcd) :
      (CliffordAlgebra (form n))ˣ ⧸ scalars n) =
      QuotientGroup.mk (vecUnit a' b' hab' * vecUnit c' d' hcd') := by
    have h1 := congrArg φ hs
    rw [map_mul, map_mul, hφ a b hab, hφ c d hcd, hφ a' b' hab', hφ c' d' hcd'] at h1
    exact h1
  obtain ⟨ε, hε, e'⟩ := exists_smul_of_mk_eq_mk e
  rw [Units.val_mul, Units.val_mul, coe_vecUnit, coe_vecUnit, coe_vecUnit, coe_vecUnit] at e'
  have e'' := congrArg reverse e'
  rw [map_smul, reverse.map_mul, reverse.map_mul] at e''
  unfold vec at e''
  rw [reverse_ι, reverse_ι, reverse_ι, reverse_ι] at e''
  change vec c d * vec a b = ε • (vec c' d' * vec a' b') at e''
  have h3 := vec_mul_vec_add_swap a b c d
  rw [e', e'', ← smul_add, vec_mul_vec_add_swap, Algebra.smul_def, ← map_mul] at h3
  have h4 := algebraMap_injective h3
  have hneg : ε < 0 := by
    have hac : a = c → False := fun h => by
      rcases hht with h' | h'
      · exact hab (h.trans h'.symm)
      · exact hcd (h.symm.trans h')
    have hbd : b = d → False := fun h => by
      rcases hht with h' | h'
      · exact hcd (h'.symm.trans h)
      · exact hab (h'.trans h.symm)
    have had' : a' = d' → False := fun h => by
      rcases hss with h' | h'
      · exact hcd' (h'.symm.trans h)
      · exact hab' (h.trans h'.symm)
    have hbc' : b' = c' → False := fun h => by
      rcases hss with h' | h'
      · exact hab' (h'.trans h.symm)
      · exact hcd' (h.symm.trans h')
    rw [if_neg hac, if_neg hbd, if_neg had', if_neg hbc'] at h4
    by_contra hε'
    have hε'' : 0 < ε := lt_of_le_of_ne (not_lt.1 hε') (Ne.symm hε)
    rcases hht with h' | h' <;> rcases hss with h'' | h''
    · rw [if_pos h', if_pos h''] at h4
      split_ifs at h4 <;> nlinarith
    · rw [if_pos h', if_pos h''] at h4
      split_ifs at h4 <;> nlinarith
    · rw [if_pos h', if_pos h''] at h4
      split_ifs at h4 <;> nlinarith
    · rw [if_pos h', if_pos h''] at h4
      split_ifs at h4 <;> nlinarith
  rw [stepSign_mul_stepSign_eq hφ x hab hcd hab' hcd' hε hs e', sgn_of_neg hneg, neg_one_mul]

end Lift

end SpinSign

open SpinSign in
/-- A sign for every permutation of the columns and every ordered pair of columns, such that the
products of the signs along two-step words of transpositions behave as in a sign assignment:
going back by the same ordered pair gives `-1`, going back by the reversed pair gives `1`, two
disjoint pairs anticommute, and a head-to-tail word and a same-side word with the same product
have opposite signs. -/
theorem exists_spinSign (n : ℕ) :
    ∃ s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ,
      (∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
        s x a b * s (x * Equiv.swap a b) a b = -1) ∧
      (∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
        s x a b * s (x * Equiv.swap a b) b a = 1) ∧
      (∀ (x : Equiv.Perm (Fin n)) (a b c d : Fin n), a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c →
        b ≠ d → s x a b * s (x * Equiv.swap a b) c d = -(s x c d * s (x * Equiv.swap c d) a b)) ∧
      ∀ (x : Equiv.Perm (Fin n)) (a b c d a' b' c' d' : Fin n), a ≠ b → c ≠ d → a' ≠ b' →
        c' ≠ d' → Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d' →
        b = c ∨ a = d → a' = c' ∨ b' = d' →
        s x a b * s (x * Equiv.swap a b) c d = -(s x a' b' * s (x * Equiv.swap a' b') c' d') := by
  cases n with
  | zero =>
    exact ⟨fun _ _ _ => 1, fun _ a => a.elim0, fun _ a => a.elim0, fun _ a => a.elim0,
      fun _ a => a.elim0⟩
  | succ m =>
    obtain ⟨φ, hφ⟩ := exists_hom m
    exact ⟨stepSign φ, fun x a b h => stepSign_mul_stepSign_self hφ x h,
      fun x a b h => stepSign_mul_stepSign_swap hφ x h,
      fun x a b c d hab hcd hac had hbc hbd =>
        stepSign_mul_stepSign_of_disjoint hφ x hab hcd hac had hbc hbd,
      fun x a b c d a' b' c' d' hab hcd hab' hcd' hs hht hss =>
        stepSign_mul_stepSign_of_headToTail_of_sameSide hφ x hab hcd hab' hcd' hs hht hss⟩

/-- A sign for every grid state and every ordered pair of vertical circles that obeys the four
rules of `Grid.exists_spinSign`, evaluated at the initial state of an empty rectangle and at the
vertical circles of its left and right sides, is a sign assignment. -/
theorem exists_signAssignment_of_spinSign {n : ℕ}
    (s : Equiv.Perm (Fin n) → Fin n → Fin n → ℤˣ)
    (h1 : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
      s x a b * s (x * Equiv.swap a b) a b = -1)
    (h2 : ∀ (x : Equiv.Perm (Fin n)) (a b : Fin n), a ≠ b →
      s x a b * s (x * Equiv.swap a b) b a = 1)
    (h3 : ∀ (x : Equiv.Perm (Fin n)) (a b c d : Fin n), a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → s x a b * s (x * Equiv.swap a b) c d = -(s x c d * s (x * Equiv.swap c d) a b))
    (h4 : ∀ (x : Equiv.Perm (Fin n)) (a b c d a' b' c' d' : Fin n), a ≠ b → c ≠ d → a' ≠ b' →
      c' ≠ d' → Equiv.swap a b * Equiv.swap c d = Equiv.swap a' b' * Equiv.swap c' d' →
      b = c ∨ a = d → a' = c' ∨ b' = d' →
      s x a b * s (x * Equiv.swap a b) c d = -(s x a' b' * s (x * Equiv.swap a' b') c' d')) :
    ∃ T : SignAssignment n, ∀ r : EmptyRectB n, T.sign r = s r.src r.rect.left r.rect.right := by
  refine ⟨{ sign := fun r => s r.src r.rect.left r.rect.right, sq := ?_, vert := ?_, horiz := ?_ },
    fun r => rfl⟩
  · intro r₁ r₂ r₁' r₂' h h' hs ht hj hnd
    have hne : r₁ ≠ r₁' := by
      intro e
      rw [e] at hnd
      simp at hnd
    have e2 : r₂.src = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right := by
      rw [← h, r₁.tgt_eq]
    have e2' : r₂'.src = r₁.src * Equiv.swap r₁'.rect.left r₁'.rect.right := by
      rw [← h', r₁'.tgt_eq, hs]
    have hsw : Equiv.swap r₁.rect.left r₁.rect.right * Equiv.swap r₂.rect.left r₂.rect.right =
        Equiv.swap r₁'.rect.left r₁'.rect.right * Equiv.swap r₂'.rect.left r₂'.rect.right := by
      have h5 := ht
      rw [r₂.tgt_eq, r₂'.tgt_eq, e2, e2', mul_assoc, mul_assoc] at h5
      exact mul_left_cancel h5
    change s r₁.src r₁.rect.left r₁.rect.right * s r₂.src r₂.rect.left r₂.rect.right =
      -(s r₁'.src r₁'.rect.left r₁'.rect.right * s r₂'.src r₂'.rect.left r₂'.rect.right)
    rw [e2, e2', ← hs]
    rcases juxt_eq_juxt_cases h h' hs ht hj hne with
      ⟨d1, d2, d3, d4, c1, c2, c3, c4⟩ | ⟨hss, hht⟩ | ⟨hht, hss⟩
    · rw [c1, c2, c3, c4]
      exact h3 r₁.src _ _ _ _ r₁.rect.left_ne_right r₂.rect.left_ne_right d1 d2 d3 d4
    · rw [h4 r₁.src _ _ _ _ _ _ _ _ r₁'.rect.left_ne_right r₂'.rect.left_ne_right
        r₁.rect.left_ne_right r₂.rect.left_ne_right hsw.symm (hht.imp And.left And.left)
        (hss.imp And.left And.left), neg_neg]
    · exact h4 r₁.src _ _ _ _ _ _ _ _ r₁.rect.left_ne_right r₂.rect.left_ne_right
        r₁'.rect.left_ne_right r₂'.rect.left_ne_right hsw (hht.imp And.left And.left)
        (hss.imp And.left And.left)
  · rintro r₁ r₂ h ⟨a, b, -, hj⟩
    obtain ⟨c1, c2⟩ := cols_of_juxt_eq_vAnnulus h hj
    have e2 : r₂.src = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right := by
      rw [← h, r₁.tgt_eq]
    change s r₁.src r₁.rect.left r₁.rect.right * s r₂.src r₂.rect.left r₂.rect.right = -1
    rw [e2, c1, c2]
    exact h1 r₁.src _ _ r₁.rect.left_ne_right
  · rintro r₁ r₂ h ⟨c, d, -, hj⟩
    obtain ⟨c1, c2⟩ := cols_of_juxt_eq_hAnnulus hj
    have e2 : r₂.src = r₁.src * Equiv.swap r₁.rect.left r₁.rect.right := by
      rw [← h, r₁.tgt_eq]
    change s r₁.src r₁.rect.left r₁.rect.right * s r₂.src r₂.rect.left r₂.rect.right = 1
    rw [e2, c1, c2]
    exact h2 r₁.src _ _ r₁.rect.left_ne_right

/-- **Existence of sign assignments** (first half of Theorem 4.2 of Manolescu, Ozsváth, Szabó and
Thurston): the signs of `Grid.exists_spinSign`, evaluated at the initial state of an empty
rectangle and at the vertical circles of its left and right sides, form a sign assignment. -/
theorem nonempty_signAssignment (n : ℕ) : Nonempty (SignAssignment n) := by
  obtain ⟨s, h1, h2, h3, h4⟩ := exists_spinSign n
  obtain ⟨T, -⟩ := exists_signAssignment_of_spinSign s h1 h2 h3 h4
  exact ⟨T⟩

end Grid

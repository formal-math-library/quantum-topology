/-
Braided fusion theories in which every label is invertible: the phases of the exchanges.
-/
import Canon.FusionTheory.Braiding
import Canon.Lemmas.LatticeConjectures.Pointed.Group

/-!
# Braidings of pointed fusion theories

In a braided fusion theory whose labels form a group, with one splitting of `a * b` into `a b` and
no other splitting, every exchange matrix is the scalar `phase B a b`. The group is commutative,
and the hexagon equations are two equations between these phases and the cocycle of the F-symbols.

## Main results

* `LatticeConjectures.Pointed.R_eq`, `norm_phase`: the exchanges are the phases.
* `LatticeConjectures.Pointed.hexagon_eq`, `hexagon_clockwise_eq`: the hexagon equations.
-/

open Matrix

namespace LatticeConjectures.Pointed

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}

section

variable [Group M]
  (hV : ∀ a b c, Fintype.card (T.V a b c) = if a * b = c then 1 else 0) (B : T.Braiding)

/-- The phase of the exchange of `a` and `b`: the sum of the entries of the exchange matrix on
the splittings of `a * b` into `a b`, which has a single entry in a pointed theory. -/
noncomputable def phase (a b : M) : ℂ :=
  ∑ i, ∑ j, B.R a b (a * b) i j

include hV

include B in
/-- The labels of a braided pointed theory commute. -/
theorem mul_comm (a b : M) : a * b = b * a := by
  obtain ⟨i⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  by_contra hne
  have := isEmpty_V hV (Ne.symm hne)
  have h := congrFun (congrFun (B.R_mul_conjTranspose a b (a * b)) i) i
  simp [Matrix.mul_apply] at h

include B in
/-- The commutative group structure of the labels of a braided pointed theory. -/
@[instance_reducible]
def commGroup : CommGroup M :=
  { ‹Group M› with mul_comm := mul_comm hV B }

/-- Every entry of the exchange of `a` and `b` is their phase. -/
theorem R_eq {a b c : M} (i : T.V a b c) (j : T.V b a c) : B.R a b c i j = phase B a b := by
  obtain rfl := mul_eq_of_V hV i
  rw [phase, sum_V hV i, sum_V hV j]

/-- The phase of an exchange times its complex conjugate is one. -/
theorem phase_mul_star (a b : M) : phase B a b * star (phase B a b) = 1 := by
  obtain ⟨i⟩ := (nonempty_V_iff hV).mpr (rfl : a * b = a * b)
  obtain ⟨j⟩ := (nonempty_V_iff hV).mpr (mul_comm hV B b a)
  have h := congrFun (congrFun (B.R_mul_conjTranspose a b (a * b)) i) i
  rwa [Matrix.mul_apply, sum_V hV j, Matrix.conjTranspose_apply, R_eq hV B,
    Matrix.one_apply_eq] at h

/-- The phase of an exchange has modulus one. -/
theorem norm_phase (a b : M) : ‖phase B a b‖ = 1 := by
  have h := congrArg norm (phase_mul_star hV B a b)
  rw [norm_mul, norm_star, norm_one] at h
  nlinarith [norm_nonneg (phase B a b)]

/-- The phase of an exchange is not zero. -/
theorem phase_ne_zero (a b : M) : phase B a b ≠ 0 :=
  left_ne_zero_of_mul_eq_one (phase_mul_star hV B a b)

/-- The first hexagon equation between the phases and the cocycle. -/
theorem hexagon_eq (x y z : M) :
    phase B x y * cocycle T y x z * phase B x z =
      cocycle T x y z * phase B x (y * z) * cocycle T y z x := by
  obtain ⟨i⟩ := (nonempty_V_iff hV).mpr (rfl : x * y = x * y)
  obtain ⟨i'⟩ := (nonempty_V_iff hV).mpr (mul_comm hV B y x)
  obtain ⟨j⟩ := (nonempty_V_iff hV).mpr (rfl : x * y * z = x * y * z)
  have hk : y * (z * x) = x * y * z := by rw [← _root_.mul_assoc, mul_comm hV B (y * z), mul_assoc]
  obtain ⟨k⟩ := (nonempty_V_iff hV).mpr hk
  obtain ⟨l⟩ := (nonempty_V_iff hV).mpr (rfl : z * x = z * x)
  obtain ⟨m⟩ := (nonempty_V_iff hV).mpr (mul_comm hV B x z)
  obtain ⟨g⟩ := (nonempty_V_iff hV).mpr (mul_assoc x y z).symm
  obtain ⟨h⟩ := (nonempty_V_iff hV).mpr (rfl : y * z = y * z)
  obtain ⟨g'⟩ := (nonempty_V_iff hV).mpr ((mul_assoc y z x).trans hk)
  have H := B.hexagon x y z _ _ _ i j k l
  rw [sum_V hV i', sum_V hV m,
    Fintype.sum_eq_single (y * z) fun r hr => Finset.sum_eq_zero fun _ _ => by
      have := isEmpty_V hV (Ne.symm hr)
      exact Fintype.sum_empty _,
    sum_V hV g, sum_V hV h, sum_V hV g'] at H
  simpa only [R_eq hV B, F_eq hV] using H

/-- The second hexagon equation, of the clockwise exchanges, between the phases and the
cocycle. -/
theorem hexagon_clockwise_eq (x y z : M) :
    phase B (y * z) x * cocycle T y x z =
      cocycle T x y z * cocycle T y z x * (phase B y x * phase B z x) := by
  obtain ⟨i⟩ := (nonempty_V_iff hV).mpr (rfl : x * y = x * y)
  obtain ⟨i'⟩ := (nonempty_V_iff hV).mpr (mul_comm hV B y x)
  obtain ⟨j⟩ := (nonempty_V_iff hV).mpr (rfl : x * y * z = x * y * z)
  have hk : y * (z * x) = x * y * z := by rw [← _root_.mul_assoc, mul_comm hV B (y * z), mul_assoc]
  obtain ⟨k⟩ := (nonempty_V_iff hV).mpr hk
  obtain ⟨l⟩ := (nonempty_V_iff hV).mpr (rfl : z * x = z * x)
  obtain ⟨m⟩ := (nonempty_V_iff hV).mpr (mul_comm hV B x z)
  obtain ⟨g⟩ := (nonempty_V_iff hV).mpr (mul_assoc x y z).symm
  obtain ⟨h⟩ := (nonempty_V_iff hV).mpr (rfl : y * z = y * z)
  obtain ⟨g'⟩ := (nonempty_V_iff hV).mpr ((mul_assoc y z x).trans hk)
  have H := B.hexagon_clockwise x y z _ _ _ i j k l
  rw [sum_V hV i', sum_V hV m,
    Fintype.sum_eq_single (y * z) fun r hr => Finset.sum_eq_zero fun _ _ => by
      have := isEmpty_V hV (Ne.symm hr)
      exact Fintype.sum_empty _,
    sum_V hV g, sum_V hV h, sum_V hV g'] at H
  simp only [Matrix.conjTranspose_apply, R_eq hV B, F_eq hV] at H
  have h1 := phase_mul_star hV B (y * z) x
  have h2 := phase_mul_star hV B y x
  have h3 := phase_mul_star hV B z x
  linear_combination phase B (y * z) x * phase B y x * phase B z x * H
    + cocycle T x y z * cocycle T y z x * phase B y x * phase B z x * h1
    - phase B (y * z) x * cocycle T y x z * phase B z x * star (phase B z x) * h2
    - phase B (y * z) x * cocycle T y x z * h3

end

/-- The labels of a braided theory in which every label is invertible form an abelian group, such
that `c` splits into `a b` in one way when `a * b = c` and in no way otherwise. -/
theorem exists_commGroup (B : T.Braiding)
    (h : ∀ a, ∃ b, ∀ c, Fintype.card (T.V a b c) = (if c = T.one then 1 else 0) ∧
      Fintype.card (T.V b a c) = (if c = T.one then 1 else 0)) :
    ∃ _ : CommGroup M, ∀ a b c : M, Fintype.card (T.V a b c) = if a * b = c then 1 else 0 := by
  obtain ⟨_, hV⟩ := exists_group T h
  exact ⟨commGroup hV B, hV⟩

end LatticeConjectures.Pointed

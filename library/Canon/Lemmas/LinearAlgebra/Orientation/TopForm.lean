/-
Rays of alternating forms of top degree: comparing orientations through one basis.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Orientation

/-!
# Orientations as rays of top-degree forms

Mathlib's `Orientation R V ι` is the type of rays of alternating `ι`-forms on `V`.  When `ι`
indexes a basis of `V`, such forms are multiples of the determinant of the basis, so two rays
can be compared by evaluating representatives on one basis.  The lemmas here make this
explicit, also for the transport of an orientation along a linear equivalence and for the
orientation of a basis.

The file also defines `AlternatingMap.curryRight`, the insertion of a vector in the last slot of
an alternating form, next to Mathlib's `AlternatingMap.curryLeft`, which inserts it in the first
slot; the two differ by the sign `(-1)ⁿ`.
-/

open Module

namespace AlternatingMap

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {V : Type*} [AddCommGroup V] [Module R V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A nonzero alternating form indexed by the index type of a basis does not vanish on that
basis. -/
theorem apply_basis_ne_zero (e : Basis ι R V) (ω : V [⋀^ι]→ₗ[R] R) (hω : ω ≠ 0) : ω e ≠ 0 := by
  intro h0
  apply hω
  rw [ω.eq_smul_basis_det e, h0, zero_smul]

/-- Two nonzero alternating forms of top degree span the same ray exactly when their values on
one basis have a positive product. -/
theorem rayOfNeZero_eq_iff_mul_pos (e : Basis ι R V) (ω ω' : V [⋀^ι]→ₗ[R] R) (hω : ω ≠ 0)
    (hω' : ω' ≠ 0) : rayOfNeZero R ω hω = rayOfNeZero R ω' hω' ↔ 0 < ω e * ω' e := by
  have hne : ω' e ≠ 0 := apply_basis_ne_zero e ω' hω'
  rw [ray_eq_iff]
  constructor
  · intro h
    obtain ⟨r, hr, hrω⟩ := h.exists_pos_left hω hω'
    have h1 : ω' e = r * ω e := by
      rw [← hrω]
      rfl
    rw [h1]
    have h2 : ω e ≠ 0 := apply_basis_ne_zero e ω hω
    have : ω e * (r * ω e) = r * (ω e) ^ 2 := by ring
    rw [this]
    positivity
  · intro h
    have h1 : ω = ω e • e.det := ω.eq_smul_basis_det e
    have h2 : ω' = ω' e • e.det := ω'.eq_smul_basis_det e
    have h3 : ω = (ω e / ω' e) • ω' :=
      calc ω = ω e • e.det := h1
        _ = (ω e / ω' e) • (ω' e • e.det) := by rw [smul_smul, div_mul_cancel₀ _ hne]
        _ = (ω e / ω' e) • ω' := by rw [← h2]
    rw [h3]
    refine SameRay.sameRay_pos_smul_left _ ?_
    have : ω e / ω' e = ω e * ω' e / (ω' e) ^ 2 := by field_simp
    rw [this]
    exact div_pos h (sq_pos_iff.2 hne)

end AlternatingMap

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transport along a linear equivalence `A` carries the ray of a top-degree form `ω` to the
ray of `ω'` exactly when, for one basis `b`, the values of `ω` on `b` and of `ω'` on the image
of `b` under `A` have a positive product. -/
theorem map_rayOfNeZero_eq_iff (A : V ≃ₗ[R] W) (b : Basis ι R V) (ω : V [⋀^ι]→ₗ[R] R)
    (ω' : W [⋀^ι]→ₗ[R] R) (hω : ω ≠ 0) (hω' : ω' ≠ 0) :
    Orientation.map ι A (rayOfNeZero R ω hω) = rayOfNeZero R ω' hω' ↔
      0 < ω b * ω' fun i => A (b i) := by
  rw [Orientation.map_apply, AlternatingMap.rayOfNeZero_eq_iff_mul_pos (b.map A)]
  have h1 : (ω.compLinearMap (A.symm : W →ₗ[R] V)) (b.map A) = ω b := by
    rw [AlternatingMap.compLinearMap_apply]
    congr 1
    funext i
    simp
  have h2 : ω' (b.map A) = ω' fun i => A (b i) := rfl
  rw [h1, h2]

/-- The orientation of a basis is the ray of a nonzero top-degree form exactly when the form
is positive on the basis. -/
theorem _root_.Module.Basis.orientation_eq_rayOfNeZero_iff (b : Basis ι R V)
    (ω : V [⋀^ι]→ₗ[R] R) (hω : ω ≠ 0) : b.orientation = rayOfNeZero R ω hω ↔ 0 < ω b := by
  have hb : b.det ≠ 0 := b.det_ne_zero
  have h : b.orientation = rayOfNeZero R b.det hb := rfl
  rw [h, AlternatingMap.rayOfNeZero_eq_iff_mul_pos b, b.det_self, one_mul]

end Orientation

namespace AlternatingMap

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N] {n : ℕ}

/-- Inserting a vector in the last slot of an alternating form of degree `n + 1`:
`f.curryRight x` is the alternating form `(v₀, …, vₙ₋₁) ↦ f (v₀, …, vₙ₋₁, x)` of degree `n`.  It
is `(-1)ⁿ` times `f.curryLeft x`, which inserts `x` in the first slot. -/
def curryRight (f : M [⋀^Fin n.succ]→ₗ[R] N) : M →ₗ[R] M [⋀^Fin n]→ₗ[R] N :=
  ((-1 : R) ^ n • f).curryLeft

/-- Appending an element to a family is prepending it and rotating the indices. -/
theorem _root_.Fin.snoc_eq_cons_comp_finRotate {α : Type*} (v : Fin n → α) (x : α) :
    (Fin.snoc v x : Fin (n + 1) → α) = (Fin.cons x v : Fin (n + 1) → α) ∘ finRotate (n + 1) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp

/-- The value of `f.curryRight x` on a family is the value of `f` on the family followed by
`x`. -/
theorem curryRight_apply_apply (f : M [⋀^Fin n.succ]→ₗ[R] N) (x : M) (v : Fin n → M) :
    f.curryRight x v = f (Fin.snoc v x) := by
  rw [Fin.snoc_eq_cons_comp_finRotate, AlternatingMap.map_perm, sign_finRotate]
  change ((-1 : R) ^ n • f) (Matrix.vecCons x v) = _
  rw [AlternatingMap.smul_apply]
  rcases Nat.even_or_odd n with h | h
  · simp [h.neg_one_pow, Matrix.vecCons]
  · simp [h.neg_one_pow, Matrix.vecCons]

/-- Inserting a vector in the last slot is `(-1)ⁿ` times inserting it in the first slot. -/
theorem curryRight_eq_smul_curryLeft (f : M [⋀^Fin n.succ]→ₗ[R] N) :
    f.curryRight = (-1 : R) ^ n • f.curryLeft :=
  curryLeft_smul _ _

/-- The determinant of a family of vectors followed by a vector `x` is `(-1)ⁿ` times the
determinant of `x` followed by the family. -/
theorem _root_.Module.Basis.det_snoc_eq (e : Module.Basis (Fin (n + 1)) R M) (w : Fin n → M)
    (x : M) : e.det (Fin.snoc w x) = (-1 : R) ^ n * e.det (Fin.cons x w) := by
  rw [← AlternatingMap.curryRight_apply_apply, AlternatingMap.curryRight_eq_smul_curryLeft]
  rfl

end AlternatingMap

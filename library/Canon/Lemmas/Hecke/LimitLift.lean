import Canon.Hecke.Tower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Algebra maps out of the inductive limit of the Hecke tower

A sequence `f 0, f 1, …` of elements of an algebra that satisfies the Hecke relations gives an
algebra map out of each `HeckeAlgebraB R a b n` and, these being compatible with the tower maps,
out of the inductive limit.  The basic case is a root `r` of `r * r = a * r + b` in the ground
ring, which gives the one-dimensional representation sending every generator to `r`.

## The idempotent of a quadratic element

Let `g` be an element of an algebra over a field `k` with `g * g = (q - 1) • g + q`, that is
`(g - q) * (g + 1) = 0`.  When `1 + q ≠ 0` the element `e = (1 + q)⁻¹ • (q • 1 - g)` is the
idempotent with `g * e = -e`, and two such elements that satisfy the braid relation give
idempotents that satisfy the relation
`e₁ * e₂ * e₁ - (q / (1 + q) ^ 2) • e₁ = e₂ * e₁ * e₂ - (q / (1 + q) ^ 2) • e₂`.
These are statements about arbitrary algebras (section `HeckeAlgebraB.Quadratic`), to be applied
to the generators of Hecke algebras.
-/

namespace HeckeAlgebraB

namespace Quadratic

variable {k A : Type*} [Field k] [Ring A] [Algebra k A] (q : k)

/-- The element `(1 + q)⁻¹ • (q • 1 - g)` attached to `g`. -/
def idemOf (g : A) : A :=
  (1 + q)⁻¹ • (q • (1 : A) - g)

variable {q}

/-- If `g * g = (q - 1) • g + q` then `g * e = -e` for `e = (1 + q)⁻¹ • (q • 1 - g)`. -/
theorem mul_idemOf {g : A} (hg : g * g = (q - 1) • g + algebraMap k A q) :
    g * idemOf q g = -idemOf q g := by
  rw [Algebra.algebraMap_eq_smul_one] at hg
  rw [idemOf, mul_smul_comm, mul_sub, mul_smul_comm, mul_one, hg]
  module

/-- If `g * g = (q - 1) • g + q` and `1 + q ≠ 0` then `(1 + q)⁻¹ • (q • 1 - g)` is
idempotent. -/
theorem idemOf_mul_self (hq : 1 + q ≠ 0) {g : A}
    (hg : g * g = (q - 1) • g + algebraMap k A q) :
    idemOf q g * idemOf q g = idemOf q g := by
  rw [Algebra.algebraMap_eq_smul_one] at hg
  rw [idemOf, smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hg]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  match_scalars <;> field_simp <;> ring

/-- When `1 + q ≠ 0`, the element `g` is recovered from `e = (1 + q)⁻¹ • (q • 1 - g)` as
`q • 1 - (1 + q) • e`. -/
theorem eq_sub_smul_idemOf (hq : 1 + q ≠ 0) (g : A) :
    g = q • (1 : A) - (1 + q) • idemOf q g := by
  rw [idemOf, smul_smul, mul_inv_cancel₀ hq, one_smul]
  abel

/-- The idempotents of two commuting elements commute. -/
theorem idemOf_comm {g h : A} (hc : g * h = h * g) :
    idemOf q g * idemOf q h = idemOf q h * idemOf q g := by
  simp only [idemOf, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hc]
  module

/-- The braid relation for two quadratic elements gives the relation
`e₁ * e₂ * e₁ - (q / (1 + q) ^ 2) • e₁ = e₂ * e₁ * e₂ - (q / (1 + q) ^ 2) • e₂` for their
idempotents. -/
theorem idemOf_braid (hq : 1 + q ≠ 0) {g h : A}
    (hg : g * g = (q - 1) • g + algebraMap k A q) (hh : h * h = (q - 1) • h + algebraMap k A q)
    (hb : g * h * g = h * g * h) :
    idemOf q g * idemOf q h * idemOf q g - (q / (1 + q) ^ 2) • idemOf q g =
      idemOf q h * idemOf q g * idemOf q h - (q / (1 + q) ^ 2) • idemOf q h := by
  rw [Algebra.algebraMap_eq_smul_one] at hg hh
  simp only [idemOf, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hg, hh,
    smul_sub, smul_smul, mul_assoc]
  rw [← mul_assoc g h g, hb, mul_assoc h g h]
  match_scalars <;> field_simp <;> ring

end Quadratic

end HeckeAlgebraB

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

section Family

variable {A : Type*} [Semiring A] [Algebra R A] (f : ℕ → A)
  (hq : ∀ i, f i * f i = a • f i + algebraMap R A b)
  (hb : ∀ i, f i * f (i + 1) * f i = f (i + 1) * f i * f (i + 1))
  (hc : ∀ i j, i + 2 ≤ j → f i * f j = f j * f i)

/-- The algebra map out of the Hecke algebra on `n` strands that sends the generator `T i` to the
`i`-th term of a sequence satisfying the Hecke relations. -/
def familyLift (n : ℕ) : HeckeAlgebraB R a b n →ₐ[R] A :=
  lift a b (fun i : Fin (n - 1) => f i.val) (fun i => hq i.val)
    (fun i j h => by rw [h]; exact hb i.val) (fun i j h => hc i.val j.val h)

/-- The map of a sequence sends `T i` to its `i`-th term. -/
theorem familyLift_T (n : ℕ) (i : Fin (n - 1)) :
    familyLift a b f hq hb hc n (T a b i) = f i.val :=
  lift_T a b _ _ _ _ i

/-- The maps of a sequence are compatible with the tower maps. -/
theorem familyLift_incl {m n : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) :
    familyLift a b f hq hb hc n (incl a b h x) = familyLift a b f hq hb hc m x := by
  have : (familyLift a b f hq hb hc n).comp (incl a b h) = familyLift a b f hq hb hc m :=
    algHom_ext a b fun i => by simp [incl, lift_T, familyLift]
  exact congrArg (fun g => g x) this

/-- The map of a sequence takes its values in every subalgebra that contains the terms of the
sequence with index below `n - 1`. -/
theorem familyLift_mem (S : Subalgebra R A) (n : ℕ) (hS : ∀ i : Fin (n - 1), f i.val ∈ S)
    (x : HeckeAlgebraB R a b n) : familyLift a b f hq hb hc n x ∈ S := by
  let g : HeckeAlgebraB R a b n →ₐ[R] S :=
    lift a b (fun i : Fin (n - 1) => (⟨f i.val, hS i⟩ : S))
      (fun i => Subtype.ext (by simpa using hq i.val))
      (fun i j h => Subtype.ext (by simpa [h] using hb i.val))
      (fun i j h => Subtype.ext (by simpa using hc i.val j.val h))
  have hg : S.val.comp g = familyLift a b f hq hb hc n :=
    algHom_ext a b fun i => by simp [g, lift_T, familyLift]
  rw [← hg]
  exact (g x).2

/-- The algebra map out of the inductive limit of the Hecke tower defined by a sequence
satisfying the Hecke relations. -/
noncomputable def limitLift : Limit R a b →ₐ[R] A :=
  DirectLimit.Algebra.lift _ _ A (familyLift a b f hq hb hc)
    (fun _ _ hij x => familyLift_incl a b f hq hb hc hij x)

/-- On the image of the algebra on `n` strands, the map out of the limit is the map of the
sequence. -/
theorem limitLift_toLimit (n : ℕ) (x : HeckeAlgebraB R a b n) :
    limitLift a b f hq hb hc (toLimit a b n x) = familyLift a b f hq hb hc n x :=
  rfl

/-- The map out of the limit sends the image of `T i` to the `i`-th term of the sequence. -/
theorem limitLift_toLimit_T (n : ℕ) (i : Fin (n - 1)) :
    limitLift a b f hq hb hc (toLimit a b n (T a b i)) = f i.val := by
  rw [limitLift_toLimit, familyLift_T]

end Family

section Character

variable (r : R) (hr : r * r = a * r + b)

/-- The one-dimensional representation of the Hecke algebra on `n` strands attached to a root
`r` of `r * r = a * r + b`: every generator acts by `r`. -/
def character (n : ℕ) : HeckeAlgebraB R a b n →ₐ[R] R :=
  familyLift a b (fun _ => r) (fun _ => by simpa using hr) (fun _ => rfl)
    (fun _ _ _ => mul_comm _ _) n

/-- The character of a root sends every generator to the root. -/
theorem character_T (n : ℕ) (i : Fin (n - 1)) : character a b r hr n (T a b i) = r :=
  familyLift_T a b _ _ _ _ n i

/-- The one-dimensional representation of the inductive limit of the Hecke tower attached to a
root `r` of `r * r = a * r + b`. -/
noncomputable def limitCharacter : Limit R a b →ₐ[R] R :=
  limitLift a b (fun _ => r) (fun _ => by simpa using hr) (fun _ => rfl)
    (fun _ _ _ => mul_comm _ _)

/-- On the image of the algebra on `n` strands, the character of the limit is the character. -/
theorem limitCharacter_toLimit (n : ℕ) (x : HeckeAlgebraB R a b n) :
    limitCharacter a b r hr (toLimit a b n x) = character a b r hr n x :=
  rfl

/-- The character of the limit sends the image of every generator to the root. -/
theorem limitCharacter_toLimit_T (n : ℕ) (i : Fin (n - 1)) :
    limitCharacter a b r hr (toLimit a b n (T a b i)) = r := by
  rw [limitCharacter_toLimit, character_T]

end Character

end HeckeAlgebraB

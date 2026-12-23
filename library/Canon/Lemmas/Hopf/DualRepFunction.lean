/-
The dual of a representation of the Hopf algebra of functions on a finite group.
-/
import Canon.Hopf.Representation
import Canon.Lemmas.Hopf.FunctionGroup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-!
# Duals of representations of the functions on a finite group

Let `G` be a finite group and `R` a commutative ring.  The algebra `G → R` of functions on `G` is
a Hopf algebra (`Hadic.FunctionMonoid.hopfAlgebra`) whose antipode sends `f` to `x ↦ f x⁻¹`.  A
representation `ρ` of this algebra on a module `V` is a grading of `V` by `G`: the indicator
functions `δ_g` act by the projections onto the homogeneous parts.  This file computes the dual
representation `Hopf.dualRep ρ` in these terms.

* `Hopf.dualRep_function_apply`: `(f • φ) v = φ ((x ↦ f x⁻¹) • v)`.
* `Hopf.dualRep_function_single`: the indicator `δ_g` acts on the dual by the transpose of the
  action of `δ_{g⁻¹}`.
* `Hopf.range_dualRep_function_single`: the part of degree `g` of the dual consists of the
  functionals that vanish on the parts of `V` of all degrees other than `g⁻¹`.
* `Hopf.dualRep_function_ne_transpose`: for the group of order three the inverse matters: the dual
  representation is not the plain transpose.
-/

namespace Hopf

open Hadic.FunctionMonoid

variable {R : Type*} [CommRing R] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {V : Type*} [AddCommGroup V] [Module R V]

/-- The dual of a representation `ρ` of the functions on a finite group: a function `f` acts on a
functional `φ` by `(f • φ) v = φ ((x ↦ f x⁻¹) • v)`. -/
theorem dualRep_function_apply (ρ : (G → R) →ₐ[R] Module.End R V) (f : G → R)
    (φ : Module.Dual R V) (v : V) :
    letI := Hadic.FunctionMonoid.hopfAlgebra R G
    dualRep ρ f φ v = φ (ρ (fun x => f x⁻¹) v) :=
  rfl

/-- The indicator function of `g` acts on the dual of a representation of the functions on a
finite group by the transpose of the action of the indicator function of `g⁻¹`. -/
theorem dualRep_function_single (ρ : (G → R) →ₐ[R] Module.End R V) (g : G) :
    letI := Hadic.FunctionMonoid.hopfAlgebra R G
    dualRep ρ (Pi.single g 1) = Module.Dual.transpose (R := R) (ρ (Pi.single g⁻¹ 1)) := by
  let _ := Hadic.FunctionMonoid.hopfAlgebra R G
  have h : (fun x : G => (Pi.single g (1 : R) : G → R) x⁻¹) = Pi.single g⁻¹ 1 := by
    funext x
    by_cases hx : x = g⁻¹
    · subst hx
      simp
    · have hx' : x⁻¹ ≠ g := fun h' => hx (by rw [← h', inv_inv])
      simp [hx, hx']
  ext φ v
  rw [dualRep_function_apply, h]
  rfl

/-- The part of degree `g` of the dual of a `G`-graded module: the image of the action of the
indicator function of `g` on the dual consists of the functionals that vanish on the image of
the indicator function of `h`, for every `h` other than `g⁻¹`. -/
theorem range_dualRep_function_single (ρ : (G → R) →ₐ[R] Module.End R V) (g : G) :
    letI := Hadic.FunctionMonoid.hopfAlgebra R G
    (LinearMap.range (dualRep ρ (Pi.single g 1)) : Set (Module.Dual R V)) =
      {φ | ∀ h : G, h ≠ g⁻¹ → ∀ v : V, φ (ρ (Pi.single h 1) v) = 0} := by
  let _ := Hadic.FunctionMonoid.hopfAlgebra R G
  rw [dualRep_function_single]
  have hmul : ∀ a b : G, ρ (Pi.single a 1) ∘ₗ ρ (Pi.single b 1) =
      if a = b then ρ (Pi.single a 1) else 0 := by
    intro a b
    have : (Pi.single a (1 : R) : G → R) * Pi.single b 1 =
        if a = b then Pi.single a 1 else 0 := by
      funext x
      by_cases hab : a = b
      · subst hab
        by_cases hx : x = a <;> simp [hx]
      · by_cases hx : x = a
        · subst hx
          simp [hab]
        · simp [Pi.single_apply, hx, hab]
    have h2 := congrArg ρ this
    rw [map_mul] at h2
    rw [← Module.End.mul_eq_comp, h2]
    split_ifs <;> simp
  have hsum : ∑ a : G, ρ (Pi.single a 1) = 1 := by
    rw [← map_sum, ← map_one ρ]
    congr 1
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  ext φ
  simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ψ, rfl⟩ h hh v
    rw [Module.Dual.transpose_apply, LinearMap.comp_apply, ← LinearMap.comp_apply (ρ _) (ρ _),
      hmul, if_neg (Ne.symm hh)]
    simp
  · intro hφ
    refine ⟨φ, ?_⟩
    ext v
    rw [Module.Dual.transpose_apply, LinearMap.comp_apply]
    have hv : v = ∑ a : G, ρ (Pi.single a 1) v := by
      rw [← LinearMap.sum_apply, hsum, Module.End.one_apply]
    conv_rhs => rw [hv]
    rw [map_sum, Finset.sum_eq_single g⁻¹]
    · intro b _ hb
      exact hφ b hb v
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- For the cyclic group of order three and the regular representation of its functions on
themselves, the dual representation is not the plain transpose of the action: the indicator
function of the generator acts on the dual by the transpose of the indicator of its inverse,
which is another idempotent. -/
theorem dualRep_function_ne_transpose :
    letI := Hadic.FunctionMonoid.hopfAlgebra ℚ (Multiplicative (ZMod 3))
    dualRep (A := Multiplicative (ZMod 3) → ℚ) (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ))
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) ≠
      Module.Dual.transpose (R := ℚ) (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ)
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) := by
  let _ := Hadic.FunctionMonoid.hopfAlgebra ℚ (Multiplicative (ZMod 3))
  intro h
  have h1 := congrArg (fun T : Module.End ℚ (Module.Dual ℚ (Multiplicative (ZMod 3) → ℚ)) =>
    T (LinearMap.proj (Multiplicative.ofAdd (1 : ZMod 3)))
      (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) h
  have e1 : dualRep (A := Multiplicative (ZMod 3) → ℚ)
      (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ))
      (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)
      (LinearMap.proj (Multiplicative.ofAdd (1 : ZMod 3)))
      (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) = 0 := by
    change (LinearMap.proj (R := ℚ) (Multiplicative.ofAdd (1 : ZMod 3)))
      ((fun x => (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℚ) :
        Multiplicative (ZMod 3) → ℚ) x⁻¹) *
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) = 0
    simp [Pi.single_apply]
    decide
  have e2 : Module.Dual.transpose (R := ℚ) (Algebra.lmul ℚ (Multiplicative (ZMod 3) → ℚ)
      (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1))
      (LinearMap.proj (Multiplicative.ofAdd (1 : ZMod 3)))
      (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1) = 1 := by
    change (LinearMap.proj (R := ℚ) (Multiplicative.ofAdd (1 : ZMod 3)))
      ((Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) (1 : ℚ) : Multiplicative (ZMod 3) → ℚ) *
        (Pi.single (Multiplicative.ofAdd (1 : ZMod 3)) 1)) = 1
    simp
  rw [e1, e2] at h1
  exact zero_ne_one h1

end Hopf

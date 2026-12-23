/-
Finite complexes over Laurent polynomials with the integers as homology.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Algebra
import Mathlib.Algebra.Group.Fin.Tuple
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Complexes over Laurent polynomials with one line

With totally twisted coefficients the complexes of a diagram are square matrices over the Laurent
polynomials in one variable for each periodic domain.  Their homology is the integers, on which the
variables act by signs (Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants:
properties and applications*, Theorem 10.12).

## Main definitions

* `FloerTheory.TwistedInfinity.Laurent s`: Laurent polynomials over the integers in `s` variables.
* `FloerTheory.TwistedInfinity.laurentFace i`: those without the `i`-th variable.
* `FloerTheory.TwistedInfinity.HasOneLine χ D`: the homology of `D` is `ℤ`, the ring acts through `χ`.
* `FloerTheory.TwistedInfinity.IsSplitAlong i r M M'`: only entries of `M` out of the face `r` contain
  the `i`-th variable, and `M` is the cone of two edges that are quasi-isomorphisms at all signs.
-/

open Function Matrix FloerTheory.TorsionNonvanishing

noncomputable section

namespace FloerTheory.TwistedInfinity

/-- The ring of Laurent polynomials over the integers in `s` variables. -/
abbrev Laurent (s : ℕ) : Type := AddMonoidAlgebra ℤ (Fin s → ℤ)

/-- The `i`-th variable, a unit. -/
def laurentUnit {s : ℕ} (i : Fin s) : (Laurent s)ˣ where
  val := AddMonoidAlgebra.single (Pi.single i 1) 1
  inv := AddMonoidAlgebra.single (Pi.single i (-1)) 1
  val_inv := by
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add]
    simp [AddMonoidAlgebra.one_def]
  inv_val := by
    rw [AddMonoidAlgebra.single_mul_single, ← Pi.single_add]
    simp [AddMonoidAlgebra.one_def]

/-- The inverses of the variables, followed by the variables. -/
def laurentTurns (s : ℕ) : Fin (s + s) → Laurent s :=
  Fin.append (fun i => ((laurentUnit i)⁻¹ : (Laurent s)ˣ)) fun i => (laurentUnit i : (Laurent s)ˣ)

/-- The exponent zero put in at the place `i`. -/
def insertZero {s : ℕ} (i : Fin (s + 1)) : (Fin s → ℤ) →+ (Fin (s + 1) → ℤ) where
  toFun g := i.insertNth (α := fun _ => ℤ) 0 g
  map_zero' := by simp
  map_add' g g' := by rw [← Fin.insertNth_add]; simp

/-- The Laurent polynomials in the variables other than the `i`-th one, as Laurent polynomials in
all variables. -/
def laurentFace {s : ℕ} (i : Fin (s + 1)) : Laurent s →+* Laurent (s + 1) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (insertZero i)

/-- The homology of the finite complex `D` is `ℤ`, on which the ring acts through `χ`. -/
def HasOneLine {A : Type*} [CommRing A] (χ : A →+* ℤ) {G : Type*} [Fintype G]
    (D : Matrix G G A) : Prop :=
  ∃ e : ↥(LinearMap.ker D.mulVecLin) →ₛₗ[χ] ℤ, Surjective e ∧
    ∀ v, e v = 0 ↔ ∃ w, D *ᵥ w = v

open scoped Classical in
/-- The complex `M` splits along the `i`-th variable over the generators with the property `r`: only
entries from these to others contain the variable, in the power zero or one, none leads back, and
both edges are quasi-isomorphisms when the other variables are signs; on the generators with `r` the
complex is `M'`. -/
def IsSplitAlong {s : ℕ} {G : Type*} [Fintype G] (i : Fin (s + 1)) (r : G → Prop)
    (M : Matrix G G (Laurent (s + 1))) (M' : Matrix G G (Laurent s)) : Prop :=
  ∃ M₀ M₁ : Matrix G G (Laurent s),
    M = M₀.map (laurentFace i) +
      ((laurentUnit i : (Laurent (s + 1))ˣ) : Laurent (s + 1)) • M₁.map (laurentFace i) ∧
    (∀ y x, r y → ¬r x → M₀ y x = 0) ∧ (∀ y x, M₁ y x ≠ 0 → r x ∧ ¬r y) ∧
    (∀ y x, r y → r x → M₀ y x = M' y x) ∧
    ∀ χ : Laurent s →+* ℤ, IsExact (M₀.map χ) ∧
      IsExact ((Matrix.of fun y x => if r x ∧ ¬r y then M₁ y x else M₀ y x).map χ)

end FloerTheory.TwistedInfinity

end

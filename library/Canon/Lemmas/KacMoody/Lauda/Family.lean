/-
The 2-category of Khovanov and Lauda for `sl₂` and its candidate indecomposable 1-morphisms.
-/
import Canon.KacMoody.DividedPower
import Canon.KacMoody.ShiftedLinear
import Canon.Lemmas.CategoryTheory.KaroubiLinear
import Canon.Lemmas.CategoryTheory.MatShift
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# The candidates `E^(a) F^(b) 1_n {s}` and `F^(b) E^(a) 1_n {s}` for `sl₂`

Names for the objects in Lauda's Corollary 9.12 (`KacMoody.exists_canonicalBasis_indecomposable`):
the 2-category `U` of Khovanov and Lauda for `sl₂` over a commutative ring `k`, with weights `ℤ`,
simple root `2`, simple coroot the identity and bubble parameters `1`, graded by the Cartan matrix
`(2)`.

* `KacMoody.Sl2.Cat k n m`: the category of shifted 1-morphisms from the weight `n` to the weight
  `m`, completed by formal finite direct sums and images of idempotents.
* `KacMoody.Sl2.Idx n m`: the triples `(a, b, s)` with `n + 2 a - 2 b = m`.
* `KacMoody.Sl2.candEF`, `KacMoody.Sl2.candFE`: the 1-morphisms `E^(a) F^(b) 1_n {s}` and
  `F^(b) E^(a) 1_n {s}` as objects of `Cat k n m`.

A file that uses these declares `attribute [local instance] KacMoody.Sl2.grading
KacMoody.Sl2.hasBinaryBiproducts`.
-/

universe w

open CategoryTheory CategoryTheory.Bicategory

noncomputable section

namespace KacMoody.Sl2

variable {k : Type w} [CommRing k]

/-- The Cartan datum of `sl₂`: the Cartan matrix `(2)` with symmetrizer `1`. -/
abbrev cartan : QuantumGroup.CartanDatum (Fin 1) :=
  ⟨fun _ _ => 2, fun _ => 1, fun _ => rfl, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun _ => Nat.one_pos, fun _ _ => rfl⟩

/-- The simple root `2` of `sl₂` in the weight lattice `ℤ`. -/
abbrev root : Fin 1 → ℤ := fun _ => 2

/-- The simple coroot of `sl₂`: the identity of the weight lattice `ℤ`. -/
abbrev coroot : Fin 1 → ℤ →+ ℤ := fun _ => AddMonoidHom.id ℤ

/-- The matrix `Q` of `sl₂`: zero. -/
abbrev qmat : Fin 1 → Fin 1 → MvPolynomial (Fin 2) k := fun _ _ => 0

/-- The bubble parameters: all `1`. -/
abbrev bubble : ℤ → Fin 1 → kˣ := fun _ _ => 1

/-- The simple coroot pairs with the simple root to the Cartan matrix `(2)`. -/
theorem coroot_root (i j : Fin 1) : coroot i (root j) = cartan.cartan i j := rfl

/-- The matrix `Q` vanishes on the diagonal. -/
theorem qmat_self (i : Fin 1) : (qmat i i : MvPolynomial (Fin 2) k) = 0 := rfl

/-- The homogeneity condition on the entries of `Q` off the diagonal: there are none. -/
theorem qmat_homogeneous (i j : Fin 1) (hij : i ≠ j) :
    MvPolynomial.IsWeightedHomogeneous ![cartan.pairing i i, cartan.pairing j j]
      (qmat i j : MvPolynomial (Fin 2) k) (-(2 * cartan.pairing i j)) :=
  absurd (Subsingleton.elim i j) hij

/-- The grading of the 2-category of Khovanov and Lauda for `sl₂`. -/
abbrev grading : Grading (U k root coroot qmat bubble) :=
  U.grading k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous

attribute [local instance] grading

/-- The weight `n` as an object of the 2-category of shifted 1-morphisms. -/
abbrev obj (n : ℤ) : Shifted (U k root coroot qmat bubble) :=
  Shifted.mk (U.obj k root coroot qmat bubble n)

variable (k) in
/-- The category of 1-morphisms from the weight `n` to the weight `m` of the idempotent
completion `U̇` for `sl₂`: shifted 1-morphisms, formal finite direct sums, images of
idempotents. -/
abbrev Cat (n m : ℤ) : Type _ :=
  Idempotents.Karoubi (Mat_ ((obj n : Shifted (U k root coroot qmat bubble)) ⟶ obj m))

/-- Binary biproducts in the categories `Cat k n m`, as in the statement of Corollary 9.12. -/
theorem hasBinaryBiproducts (n m : ℤ) : Limits.HasBinaryBiproducts (Cat k n m) :=
  Limits.hasBinaryBiproducts_of_finite_biproducts _

/-- The categories `Cat k n m` are linear over `k`: a scalar multiplies every entry of a matrix of
2-morphisms. -/
@[instance_reducible]
def homLinear (n m : ℤ) : Linear k (Cat k n m) :=
  letI := Mat_.entrywiseLinear (C := (obj n : Shifted (U k root coroot qmat bubble)) ⟶ obj m) k
  Idempotents.Karoubi.linear k

/-- The target weight of `E^(a) F^(b) 1_n` is `n + 2 a - 2 b`. -/
theorem wtDiv_EF (a b : ℕ) (n : ℤ) :
    n + QuantumGroup.Udot.wtDiv root [(1, 0, a), (-1, 0, b)] = n + 2 * a - 2 * b := by
  simp [QuantumGroup.Udot.wtDiv]; ring

/-- The target weight of `F^(b) E^(a) 1_n` is `n + 2 a - 2 b`. -/
theorem wtDiv_FE (a b : ℕ) (n : ℤ) :
    n + QuantumGroup.Udot.wtDiv root [(-1, 0, b), (1, 0, a)] = n + 2 * a - 2 * b := by
  simp [QuantumGroup.Udot.wtDiv]; ring

/-- The indices of the candidates from the weight `n` to the weight `m`: the triples `(a, b, s)`
of two exponents and a grading shift with `n + 2 a - 2 b = m`. -/
abbrev Idx (n m : ℤ) : Type := {p : ℕ × ℕ × ℤ // n + 2 * (p.1 : ℤ) - 2 * (p.2.1 : ℤ) = m}

/-- The 1-morphism `E^(a) F^(b) 1_n {s}` from `n` to `m = n + 2 a - 2 b`. -/
def candEF (n m : ℤ) (p : Idx n m) : Cat k n m :=
  U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
    [(1, 0, p.1.1), (-1, 0, p.1.2.1)] n m ((wtDiv_EF p.1.1 p.1.2.1 n).trans p.2) p.1.2.2

/-- The 1-morphism `F^(b) E^(a) 1_n {s}` from `n` to `m = n + 2 a - 2 b`. -/
def candFE (n m : ℤ) (p : Idx n m) : Cat k n m :=
  U.divPowObj k root coroot qmat bubble cartan coroot_root qmat_self qmat_homogeneous
    [(-1, 0, p.1.2.1), (1, 0, p.1.1)] n m ((wtDiv_FE p.1.1 p.1.2.1 n).trans p.2) p.1.2.2

end KacMoody.Sl2

end

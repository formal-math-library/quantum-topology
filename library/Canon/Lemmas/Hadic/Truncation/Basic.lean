/-
The truncations `A / hⁿ A` of an algebra over a power series ring, as algebras over the
truncated power series.
-/
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Completion
import Mathlib.Algebra.Algebra.Tower

/-!
# Truncations of an algebra over `k⟦X⟧`

Let `A` be an algebra over the power series ring `k⟦X⟧`, `h = X`.  For every `n` the quotient
`A / hⁿ A` is an algebra over the ring `k⟦X⟧ / (Xⁿ)` of truncated power series.  A separated
algebra embeds in the product of its truncations, so an identity of `A` may be checked in every
truncation (`Hadic.Truncation.eq_of_forall_mk_eq`).  A module in which `hⁿ` acts by `0` is
separated and complete (`Hadic.isAdicComplete_of_pow_smul_eq_zero`).

## Main definitions

* `Hadic.TruncatedSeries k n`: the ring `k⟦X⟧ / (Xⁿ)`.
* `Hadic.Truncation k A n`: the algebra `A / hⁿ A`, over `k⟦X⟧` and over `k⟦X⟧ / (Xⁿ)`.
* `Hadic.Truncation.mk k A n`: the quotient map `A → A / hⁿ A`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k]

/-- The ring `k⟦X⟧ / (Xⁿ)` of power series truncated at order `n`. -/
abbrev TruncatedSeries (n : ℕ) : Type _ := k⟦X⟧ ⧸ Ideal.span {(X : k⟦X⟧) ^ n}

/-- The image of `Xⁿ` in the truncated power series is `0`. -/
theorem algebraMap_truncatedSeries_pow (n : ℕ) :
    algebraMap k⟦X⟧ (TruncatedSeries k n) (X ^ n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

/-- Every truncated power series is the class of a power series. -/
theorem algebraMap_truncatedSeries_surjective (n : ℕ) :
    Function.Surjective (algebraMap k⟦X⟧ (TruncatedSeries k n)) :=
  Ideal.Quotient.mk_surjective

/-- In a module over the truncated power series, `hⁿ` acts by `0`. -/
theorem pow_smul_eq_zero_of_isScalarTower (n : ℕ) {M : Type*} [AddCommGroup M]
    [Module k⟦X⟧ M] [Module (TruncatedSeries k n) M]
    [IsScalarTower k⟦X⟧ (TruncatedSeries k n) M] (m : M) : (X ^ n : k⟦X⟧) • m = 0 := by
  rw [← algebraMap_smul (TruncatedSeries k n) (X ^ n : k⟦X⟧) m, algebraMap_truncatedSeries_pow]
  exact zero_smul (TruncatedSeries k n) m

/-- A module in which `hⁿ` acts by `0` is separated and complete for the `h`-adic topology. -/
theorem isAdicComplete_of_pow_smul_eq_zero {M : Type*} [AddCommGroup M] [Module k⟦X⟧ M] (n : ℕ)
    (h : ∀ m : M, (X ^ n : k⟦X⟧) • m = 0) : IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) M where
  haus' := ((isHausdorff_span_iff (X : k⟦X⟧)).2 fun x hx => by
    obtain ⟨y, rfl⟩ := hx n
    exact h y).haus'
  prec' := ((isPrecomplete_span_iff (X : k⟦X⟧)).2 fun b =>
    ⟨∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • b i, fun m => by
      rcases le_total m n with hmn | hnm
      · exact exists_partialSum_sub (X : k⟦X⟧) b hmn
      · obtain ⟨z, hz⟩ := exists_partialSum_sub (X : k⟦X⟧) b hnm
        refine ⟨0, ?_⟩
        rw [smul_zero, ← neg_sub, hz, h z, neg_zero]⟩).prec'

variable (A : Type*) [Ring A] [Algebra k⟦X⟧ A]

/-- The truncation `A / hⁿ A` of a `k⟦X⟧`-algebra `A` at order `n`. -/
def Truncation (n : ℕ) : Type _ := A ⧸ powIdeal k A n

namespace Truncation

variable (n : ℕ)

/-- The truncation is a ring, the quotient of `A` by the two-sided ideal `hⁿ A`. -/
instance : Ring (Truncation k A n) := inferInstanceAs (Ring (A ⧸ powIdeal k A n))

/-- The truncation is an algebra over `k⟦X⟧`. -/
noncomputable instance : Algebra k⟦X⟧ (Truncation k A n) :=
  inferInstanceAs (Algebra k⟦X⟧ (A ⧸ powIdeal k A n))

/-- The quotient map `A → A / hⁿ A`. -/
noncomputable def mk : A →ₐ[k⟦X⟧] Truncation k A n := Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k A n)

/-- Every element of the truncation is the class of an element of `A`. -/
theorem mk_surjective : Function.Surjective (mk k A n) :=
  Ideal.Quotient.mk_surjective

variable {A n} in
/-- The class of `a` in `A / hⁿ A` vanishes exactly when `a` is a multiple of `hⁿ`. -/
theorem mk_eq_zero_iff {a : A} : mk k A n a = 0 ↔ ∃ y : A, (X ^ n : k⟦X⟧) • y = a :=
  (Ideal.Quotient.eq_zero_iff_mem (I := powIdeal k A n)).trans (mem_powIdeal k A)

/-- In the truncation at order `n`, `hⁿ` acts by `0`. -/
theorem pow_smul (z : Truncation k A n) : (X ^ n : k⟦X⟧) • z = 0 := by
  obtain ⟨a, rfl⟩ := mk_surjective k A n z
  rw [← map_smul]
  exact (mk_eq_zero_iff k).2 ⟨a, rfl⟩

/-- The structure map `k⟦X⟧ / (Xⁿ) → A / hⁿ A`. -/
noncomputable def scalarHom : TruncatedSeries k n →+* Truncation k A n :=
  Ideal.Quotient.lift (Ideal.span {(X : k⟦X⟧) ^ n}) (algebraMap k⟦X⟧ (Truncation k A n))
    fun r hr => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 hr
      rw [map_mul, Algebra.algebraMap_eq_smul_one (X ^ n : k⟦X⟧), pow_smul, mul_zero]

/-- The structure map sends the class of a power series `r` to `r • 1`. -/
theorem scalarHom_algebraMap (r : k⟦X⟧) :
    scalarHom k A n (algebraMap k⟦X⟧ (TruncatedSeries k n) r) =
      algebraMap k⟦X⟧ (Truncation k A n) r :=
  Ideal.Quotient.lift_mk _ _ _

/-- The truncation `A / hⁿ A` is an algebra over the truncated power series. -/
noncomputable instance : Algebra (TruncatedSeries k n) (Truncation k A n) :=
  (scalarHom k A n).toAlgebra' fun c x => by
    obtain ⟨r, rfl⟩ := algebraMap_truncatedSeries_surjective k n c
    rw [scalarHom_algebraMap]
    exact Algebra.commutes r x

/-- The two scalar actions on the truncation are compatible. -/
instance : IsScalarTower k⟦X⟧ (TruncatedSeries k n) (Truncation k A n) :=
  IsScalarTower.of_algebraMap_eq fun r => (scalarHom_algebraMap k A n r).symm

/-- The action of the truncated power series on the truncation is compatible with their
multiplication. -/
instance : IsScalarTower (TruncatedSeries k n) (TruncatedSeries k n) (Truncation k A n) :=
  ⟨fun x y z => mul_smul x y z⟩

variable {A} in
/-- An element of a separated algebra vanishes when its classes in all truncations vanish. -/
theorem eq_zero_of_forall_mk_eq_zero [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] {a : A}
    (h : ∀ n : ℕ, mk k A n a = 0) : a = 0 :=
  (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance a fun n => by
    obtain ⟨y, hy⟩ := (mk_eq_zero_iff k).1 (h n)
    exact ⟨y, hy.symm⟩

variable {A} in
/-- Two elements of a separated algebra are equal when they have the same class in every
truncation. -/
theorem eq_of_forall_mk_eq [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) A] {a b : A}
    (h : ∀ n : ℕ, mk k A n a = mk k A n b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_forall_mk_eq_zero k fun n => by rw [map_sub, h n, sub_self])

end Truncation

end Hadic

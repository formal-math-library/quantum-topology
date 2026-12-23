/-
The parity shift of complexes of graded factorizations, up to equivalence.
-/
import Canon.Lemmas.KhovanovRozansky.Wiring

/-!
# The parity shift of a complex of factorizations, up to equivalence

The shift `⟨1⟩` of a graded factorization exchanges its two halves and changes the sign of the
differential; applied twice it gives the factorization back, the identity map being an
isomorphism `M⟨1⟩⟨1⟩ ≅ M` that is natural in `M`
(`MatrixFactorization.GradedFactorization.shiftShiftIso`).  Hence for complexes of graded
factorizations, up to equivalence:

* `KhovanovRozansky.complexEquiv_shiftIter_two`: two shifts give an equivalent complex;
* `MatrixFactorization.ComplexEquiv.shiftIter`: the shifts of equivalent complexes are
  equivalent;
* `KhovanovRozansky.complexEquiv_shiftIter_of_even`: the iterated shift depends on the parity of
  the number of shifts only.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- A graded factorization shifted twice is the factorization: the identity map is an
isomorphism `M⟨1⟩⟨1⟩ ≅ M`. -/
noncomputable def GradedFactorization.shiftShiftIso (M : GradedFactorization ι n w) :
    M.shift.shift ≅ M :=
  have hp : (fun g => M.parity g + 1 + 1) = M.parity := funext fun g => by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_assoc, h2, add_zero]
  { hom := ⟨LinearMap.id, by
      show IsGradedMap M.basis (fun g => M.parity g + 1 + 1) M.deg M.basis M.parity M.deg
        LinearMap.id 0 0
      rw [hp]
      exact IsGradedMap.id, by
      show LinearMap.id ∘ₗ (-(-M.d)) = M.d ∘ₗ LinearMap.id
      rw [neg_neg, LinearMap.id_comp, LinearMap.comp_id]⟩
    inv := ⟨LinearMap.id, by
      show IsGradedMap M.basis M.parity M.deg M.basis (fun g => M.parity g + 1 + 1) M.deg
        LinearMap.id 0 0
      rw [hp]
      exact IsGradedMap.id, by
      show LinearMap.id ∘ₗ M.d = (-(-M.d)) ∘ₗ LinearMap.id
      rw [neg_neg, LinearMap.id_comp, LinearMap.comp_id]⟩
    hom_inv_id := Subtype.ext (LinearMap.id_comp _)
    inv_hom_id := Subtype.ext (LinearMap.id_comp _) }

end MatrixFactorization

open MatrixFactorization

namespace KhovanovRozansky

variable {κ : Type} {n : ℕ} {w : MvPolynomial κ ℚ}

/-- Shifting the parity no times changes nothing. -/
theorem shiftIter_zero (X : CochainComplex (GradedFactorization κ n w) ℤ) : shiftIter 0 X = X :=
  rfl

/-- One more shift of the parity is the shift of the iterated shift. -/
theorem shiftIter_succ (k : ℕ) (X : CochainComplex (GradedFactorization κ n w) ℤ) :
    shiftIter (k + 1) X =
      ((shiftFunctor κ n w).mapHomologicalComplex (ComplexShape.up ℤ)).obj (shiftIter k X) :=
  Function.iterate_succ_apply' _ _ _

/-- Shifting the parity `j + k` times is shifting it `k` times and then `j` times. -/
theorem shiftIter_add (j k : ℕ) (X : CochainComplex (GradedFactorization κ n w) ℤ) :
    shiftIter (j + k) X = shiftIter j (shiftIter k X) :=
  Function.iterate_add_apply _ _ _ _

/-- Shifting the parity twice gives an equivalent (indeed isomorphic) complex. -/
theorem complexEquiv_shiftIter_two (X : CochainComplex (GradedFactorization κ n w) ℤ) :
    ComplexEquiv (shiftIter 2 X) X :=
  ComplexEquiv.of_iso (X := shiftIter 2 X) (Y := X)
    (HomologicalComplex.Hom.isoOfComponents (fun i => (X.X i).shiftShiftIso)
      fun _ _ _ => Subtype.ext (LinearMap.ext fun _ => rfl))

/-- Shifts of equivalent complexes are equivalent. -/
theorem _root_.MatrixFactorization.ComplexEquiv.shiftIter
    {X Y : CochainComplex (GradedFactorization κ n w) ℤ} (h : ComplexEquiv X Y) (k : ℕ) :
    ComplexEquiv (shiftIter k X) (shiftIter k Y) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [shiftIter_succ, shiftIter_succ]
    exact ih.shift

/-- Two more shifts of the parity, taken any number of times, give an equivalent complex. -/
theorem complexEquiv_shiftIter_add_two_mul (X : CochainComplex (GradedFactorization κ n w) ℤ)
    (j m : ℕ) : ComplexEquiv (shiftIter (j + 2 * m) X) (shiftIter j X) := by
  induction m with
  | zero => exact ComplexEquiv.refl _
  | succ m ih =>
    have e : j + 2 * (m + 1) = 2 + (j + 2 * m) := by ring
    rw [e, shiftIter_add]
    exact (complexEquiv_shiftIter_two _).trans ih

/-- Shifts that agree modulo `2` give equivalent complexes. -/
theorem complexEquiv_shiftIter_of_even (X : CochainComplex (GradedFactorization κ n w) ℤ)
    {j k : ℕ} (h : Even (j + k)) : ComplexEquiv (shiftIter j X) (shiftIter k X) := by
  wlog hjk : j ≤ k generalizing j k
  · exact (this (by rwa [add_comm]) (le_of_not_ge hjk)).symm
  obtain ⟨m, hm⟩ : Even (k - j) := (Nat.even_sub hjk).2 (Nat.even_add.1 h).symm
  have e : k = j + 2 * m := by omega
  rw [e]
  exact (complexEquiv_shiftIter_add_two_mul X j m).symm

end KhovanovRozansky

import Canon.Lemmas.Links.Proofs.Cluster.Root
import Canon.Published.RootSystem.EulerForm
import Mathlib.Data.Prod.Lex

/-!
# The Euler form of a positive definite symmetrized Cartan matrix

The Euler form of a Cartan datum depends on an order of the indices. In
`Published.RootSystem.eulerMatrix` and `Published.RootSystem.eulerForm` this is a linear order. In
`Cluster.PosCartan.eulerMatrix` and `Cluster.PosCartan.euler` it is a map `r` from the indices to
the natural numbers, and the Cartan datum is of finite type.

The two agree when `r` is increasing for the linear order, and a map is increasing for some linear
order exactly when it is injective. Other maps also give an Euler matrix, unless they take one value
at two adjacent indices.

## Main results

* `Published.Links.EulerForm.eulerMatrix_eq`: the two Euler matrices are equal.
* `Published.Links.EulerForm.euler_eq`: the two Euler forms are equal.
* `Published.Links.EulerForm.exists_eulerMatrix_eq_iff`: the maps `r` that give an Euler matrix.
-/

namespace Published.Links.EulerForm

open Cluster QuantumGroup Published.Links.Root

variable {ι : Type*} [Fintype ι] (M : PosCartan ι)

/-- The entries of the Euler matrix of the Cartan datum. -/
theorem eulerMatrix_apply [LinearOrder ι] (i j : ι) :
    RootSystem.eulerMatrix (equivFiniteType M).1 i j =
      if i = j then M.d i else if j < i then M.d i * M.A i j else 0 := by
  have h : ((equivFiniteType M).1.d i : ℤ) = M.d i := Int.toNat_of_nonneg (M.d_pos i).le
  rw [RootSystem.eulerMatrix, Matrix.of_apply, CartanDatum.pairing, h]
  rfl

/-- **The two Euler matrices agree.** If the map `r` is increasing for the linear order of the
indices, then the matrix `Cluster.PosCartan.eulerMatrix` of `r` is the Euler matrix
`Published.RootSystem.eulerMatrix` of the Cartan datum. -/
theorem eulerMatrix_eq [LinearOrder ι] {r : ι → ℕ} (hr : StrictMono r) :
    Matrix.of (M.eulerMatrix r) = RootSystem.eulerMatrix (equivFiniteType M).1 := by
  ext i j
  rw [eulerMatrix_apply, Matrix.of_apply, PosCartan.eulerMatrix]
  simp only [hr.lt_iff_lt]

/-- **The two Euler forms agree.** If the map `r` is increasing for the linear order of the indices,
then the form `Cluster.PosCartan.euler` of `r` is the Euler form `Published.RootSystem.eulerForm` of
the Cartan datum. -/
theorem euler_eq [LinearOrder ι] {r : ι → ℕ} (hr : StrictMono r) (x y : ι → ℤ) :
    M.euler r x y = RootSystem.eulerForm (equivFiniteType M).1 x y := by
  rw [RootSystem.eulerForm, ← eulerMatrix_eq M hr, Matrix.toBilin'_apply]
  rfl

omit [Fintype ι] in
/-- A map `r` to the natural numbers is increasing for some linear order of the indices exactly when
it is injective. -/
theorem exists_strictMono_iff (r : ι → ℕ) :
    (∃ _ : LinearOrder ι, StrictMono r) ↔ r.Injective :=
  ⟨fun ⟨_, h⟩ => h.injective, fun h => ⟨.lift' r h, fun _ _ => id⟩⟩

/-- The matrix `Cluster.PosCartan.eulerMatrix` of a map `r` is the Euler matrix
`Published.RootSystem.eulerMatrix` for some linear order of the indices exactly when `r` takes
different values at any two adjacent indices. -/
theorem exists_eulerMatrix_eq_iff [DecidableEq ι] (r : ι → ℕ) :
    (∃ _ : LinearOrder ι, Matrix.of (M.eulerMatrix r) =
      RootSystem.eulerMatrix (equivFiniteType M).1) ↔
        ∀ i j, i ≠ j → M.A i j ≠ 0 → r i ≠ r j := by
  refine ⟨fun ⟨_, h⟩ i j hij hA hr => ?_, fun h => ?_⟩
  · have key (a b : ι) (hab : a ≠ b) (hA : M.A a b ≠ 0) (hr : r a = r b) : ¬b < a := fun hlt => by
      have := congrFun (congrFun h a) b
      rw [eulerMatrix_apply, Matrix.of_apply, PosCartan.eulerMatrix, if_neg hab, if_neg hab,
        if_pos hlt, if_neg hr.not_gt] at this
      exact mul_ne_zero (M.d_pos a).ne' hA this.symm
    have hA' : M.A j i ≠ 0 := fun h0 => by
      have := M.symm i j
      rw [h0, mul_zero] at this
      exact mul_ne_zero (M.d_pos i).ne' hA this
    exact hij (le_antisymm (not_lt.1 (key i j hij hA hr)) (not_lt.1 (key j i hij.symm hA' hr.symm)))
  · let f (i : ι) : ℕ ×ₗ Fin (Fintype.card ι) := toLex (r i, Fintype.equivFin ι i)
    have hf : f.Injective := fun i j hij =>
      (Fintype.equivFin ι).injective (congrArg (fun p => (ofLex p).2) hij)
    refine ⟨.lift' f hf, ?_⟩
    ext i j
    rw [eulerMatrix_apply, Matrix.of_apply, PosCartan.eulerMatrix]
    rcases eq_or_ne i j with rfl | hij
    · rw [if_pos rfl, if_pos rfl]
    rw [if_neg hij, if_neg hij]
    by_cases hA : M.A i j = 0
    · simp [hA]
    refine if_congr (.trans ?_ Prod.Lex.toLex_lt_toLex.symm) rfl rfl
    simp [(h i j hij hA).symm]

end Published.Links.EulerForm

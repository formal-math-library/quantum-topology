/-
The lattice sums of integral matrices: the notion of the proofs and the official theta series.
-/
import Canon.Lemmas.QuadraticForm.Elkies.GaussianSum
import Canon.Published2.CosetTheta

/-!
# Lattice sums are theta series

The proofs sum `exp (πiτ A[x + m])` over the integer vectors `m`, where `A[v]` is the value of the
integer matrix `A` on the real vector `v`.  This is the official theta series of the coset of `x`
for the lattice of integer vectors and the quadratic form of `A`.

## Main results

* `Published2.Links.CosetTheta.latticeSum_eq_thetaSeries`: the two series are equal.
-/

open QuadraticForm.Elkies

namespace Published2.Links.CosetTheta

variable {n : ℕ}

/-- The integer vectors are the lattice spanned by the standard basis. -/
noncomputable def latticeEquiv :
    (Fin n → ℤ) ≃ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n))) :=
  Equiv.ofBijective
    (fun m => ⟨toReal m, (Module.Basis.mem_span_iff_repr_mem ℤ _ _).2 fun i => ⟨m i, rfl⟩⟩)
    ⟨fun m m' h => funext fun i => Int.cast_injective (congrFun (congrArg Subtype.val h) i),
      fun v => by
        choose m hm using (Module.Basis.mem_span_iff_repr_mem ℤ _ _).1 v.2
        exact ⟨m, Subtype.ext (funext hm)⟩⟩

/-- **The lattice sums of the proofs are official theta series**: for every integer matrix `A`, real
vector `x` and complex number `τ`, the sum of the proofs is the theta series of the coset of `x`,
for the lattice of integer vectors and the quadratic form of `A`. -/
theorem latticeSum_eq_thetaSeries (A : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℝ) (τ : ℂ) :
    latticeSum A x τ = Published2.CosetTheta.thetaSeries
      (A.map (Int.castRingHom ℝ)).toQuadraticForm'
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))) x τ := by
  have h : ∀ m : Fin n → ℤ, (A.map (Int.castRingHom ℝ)).toQuadraticForm' (x + latticeEquiv m) =
      value A (x + toReal m) := fun m =>
    Matrix.toLinearMap₂'_apply' (realMatrix A) (x + toReal m) (x + toReal m)
  rw [Published2.CosetTheta.thetaSeries, ← latticeEquiv.tsum_eq]
  simp only [h, latticeSum]

end Published2.Links.CosetTheta

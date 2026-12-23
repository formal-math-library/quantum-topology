import Canon.Other.Proofs.KnotPolynomial.ElementaryIdeal
import Canon.RingTheory.Ideal.CoherentFitting
import Canon.RingTheory.MatrixElementaryIdeal

/-!
# Elementary ideals of matrices and Fitting ideals of modules

The library has two versions of the elementary ideals of a relation matrix and two versions of the
Fitting ideal of a module. In both cases the two ideals are equal, with no hypothesis on the ring,
the matrix or the module.

## Main results

* `elementaryIdeal_eq`: the two elementary ideals of a matrix are equal.
* `fittingIdeal_eq`: the two Fitting ideals of a module are equal.
-/

namespace Published.Links.ElementaryIdeal

variable {R : Type*} [CommRing R]

/-- `Canon.elementaryIdeal` and `Matrix.elementaryIdeal` are the same ideal, for every index and
every matrix with finitely many columns over a commutative ring. -/
theorem elementaryIdeal_eq {m n : Type*} [Fintype n] (i : ℕ) (A : Matrix m n R) :
    Canon.elementaryIdeal i A = A.elementaryIdeal i := by
  refine congrArg Ideal.span (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨⟨f, g⟩, rfl⟩
    exact ⟨f, g, rfl⟩
  · rintro ⟨f, g, rfl⟩
    exact ⟨(f, g), rfl⟩

variable (R) (M : Type*) [AddCommGroup M] [Module R M]

/-- `Canon.fittingIdeal` and `Module.fittingIdeal` are the same ideal, for every module over a
commutative ring: a square matrix of relations among a finite generating family is a family of
vectors in the kernel of the presentation that the family defines. -/
theorem fittingIdeal_eq : Canon.fittingIdeal R M = Module.fittingIdeal R M := by
  refine le_antisymm (Ideal.span_le.2 ?_)
    (iSup_le fun n => iSup_le fun π => iSup_le fun hπ => Ideal.span_le.2 ?_)
  · rintro _ ⟨n, x, A, hx, hA, rfl⟩
    have hπ : Function.Surjective (Fintype.linearCombination R x) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hx]
    exact Ideal.mem_iSup_of_mem n (Ideal.mem_iSup_of_mem _ (Ideal.mem_iSup_of_mem hπ
      (Ideal.subset_span ⟨A, hA, rfl⟩)))
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, rfl⟩ : ∃ x, Fintype.linearCombination R x = π :=
      ⟨fun j => π (Pi.single j 1), LinearMap.pi_ext' fun j => by ext; simp⟩
    exact Ideal.subset_span ⟨n, x, Matrix.of v,
      by rw [← Fintype.range_linearCombination, LinearMap.range_eq_top.2 hπ], hv, rfl⟩

end Published.Links.ElementaryIdeal

import Canon.Lemmas.LieAlgebra.Classification.ClassicalB
import Canon.Published3.LieAlgebra.TypeB

/-!
# The Cartan subalgebra of the split orthogonal Lie algebra of type `B_n`

The proofs describe the diagonal Cartan subalgebra of `so(2n+1)`, its simple roots and coroots by
vectors of length `n`.  They are the official ones.

## Main results

* `Published3.Links.TypeB.range_diagB`: the Cartan subalgebra.
* `Published3.Links.TypeB.cvec_eq`: the simple coroots.
* `Published3.Links.TypeB.rootB_eq`: the simple roots.
* `Published3.Links.TypeB.hB_eq`: the generators `h_i`.
-/

namespace Published3.Links.TypeB

open Matrix LieAlgebra.Orthogonal LieAlgebra.Orthogonal.TypeB Published3.TypeB

variable {K : Type*} [Field K] {n : ℕ}

/-- The diagonal matrix of a vector is the same in both versions. -/
theorem diagB_eq (d : Fin n → K) : diagB K n d = (ofCoordinates d).1 :=
  rfl

/-- **The diagonal Cartan subalgebra.**  Unless the field has characteristic two, the matrices
`diag(0, d, -d)` are the elements of the official Cartan subalgebra. -/
theorem range_diagB (h2 : (2 : K) ≠ 0) : Set.range (diagB K n) =
    {X | ∃ a ∈ cartanSubalgebra n K, (a : Matrix _ _ K) = X} := by
  ext X
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨_, (ofCoordinates d).2, rfl⟩
  · rintro ⟨⟨X, hX⟩, hd, rfl⟩
    have h := (mem_typeB_iff K X).1 hX
    refine ⟨fun i => X (.inr (.inl i)) (.inr (.inl i)), ?_⟩
    refine Eq.trans ?_ (X.isDiag_iff_diagonal_diag.1 hd)
    refine congrArg diagonal (funext ?_)
    rintro (_ | i | i)
    · have h1 : X (.inl ()) (.inl ()) * 2 = -(2 * X (.inl ()) (.inl ())) := h (.inl ()) (.inl ())
      have h3 : 2 * (2 * X (.inl ()) (.inl ())) = 0 := by linear_combination h1
      exact ((mul_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left h2)).resolve_left h2).symm
    · rfl
    · have h1 : X (.inr (.inl i)) (.inr (.inl i)) * 1 = -(1 * X (.inr (.inr i)) (.inr (.inr i))) :=
        h (.inr (.inl i)) (.inr (.inr i))
      show -X (.inr (.inl i)) (.inr (.inl i)) = X (.inr (.inr i)) (.inr (.inr i))
      linear_combination -h1

/-- **The simple coroots** are the same. -/
theorem cvec_eq (i : Fin n) : cvec K i = simpleCoroot K i := by
  simp only [cvec, simpleCoroot, ← Pi.single_smul, smul_eq_mul, mul_one]

/-- **The simple roots** are the same linear forms in the coordinates. -/
theorem rootB_eq (i : Fin n) (d : Fin n → K) :
    rootB K i d = simpleRoot K i (ofCoordinates d) := by
  have h : ∀ j, coordinate j (ofCoordinates d) = d j := fun j => diagonal_apply_eq _ _
  rw [rootB, simpleRoot]
  split_ifs with hi
  · rw [LinearMap.sub_apply, h, h]
  · rw [h]

/-- **The generators `h_i`** are the same matrices. -/
theorem hB_eq (i : Fin n) : hB K i = (chevalleyH K i).1 := by
  rw [hB, cvec_eq, diagB_eq, chevalleyH]

end Published3.Links.TypeB

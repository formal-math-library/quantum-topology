import Canon.Lemmas.JonesDichotomy.GenericPlat

/-!
# The idempotents of the generic path model

In the generic path model at a loop value `δ ≠ 0` the generators `e_i` of the Temperley–Lieb
algebra satisfy `e_i² = δ e_i`, so the matrices `e_i / δ` are idempotents. This file names them.

* `JonesRep.Generic.proj`: the matrix `e_i / δ`, for an index given as a natural number.
* `JonesRep.Generic.proj_of_lt`: for the index of a generator it is the matrix of the generator
  divided by `δ`.
-/

namespace JonesRep.Generic

variable {K : Type*} [Field K]

/-- The idempotent `e_i / δ` of the generator `e_i` of the generic path model (zero when there
is no such generator). -/
def proj (δ : K) (r n ℓ i : ℕ) : Matrix (Path r n ℓ) (Path r n ℓ) K :=
  δ⁻¹ • tlOrZero δ r n ℓ i

/-- For the index of a generator, `proj` is the matrix of the generator divided by `δ`. -/
theorem proj_of_lt (δ : K) (r n ℓ : ℕ) {i : ℕ} (h : i < n - 1) :
    proj δ r n ℓ i = δ⁻¹ • tl δ r n ℓ ⟨i, h⟩ := by
  rw [proj, tlOrZero_of_lt δ r n ℓ h]

end JonesRep.Generic

/-
Weights of the finite-dimensional representations of an sl₂ triple.
-/
import Canon.Lemmas.Algebra.Lie.Sl2Eigenvector

/-!
# Weights in finite-dimensional representations of an `sl₂` triple

## Main results

* `IsSl2Triple.weight_nonneg`: a vector killed by `e` has no negative integral weight.
-/

open LieModule

namespace IsSl2Triple

variable {K L M : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
  [Module.Finite K M] [LieRingModule L M] [LieModule K L M] {h e f : L}

/-- A vector killed by `e` has no negative weight. -/
theorem weight_nonneg (t : IsSl2Triple h e f) {m : M} {k : ℤ} (hm0 : m ≠ 0)
    (hm : ⁅h, m⁆ = (k : K) • m) (he : ⁅e, m⁆ = 0) : 0 ≤ k := by
  obtain ⟨j, hj⟩ := HasPrimitiveVectorWith.exists_nat
    (⟨hm0, hm, he⟩ : t.HasPrimitiveVectorWith m (k : K))
  have : k = j := by exact_mod_cast hj
  omega

end IsSl2Triple

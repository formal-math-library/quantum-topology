import Canon.Lemmas.Links2.LocalCoefficients.ReversalClass
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Cap

/-!
# The two conventions for the cap product

The official cap product of a cochain and a simplex evaluates the cochain on the back face and keeps
the front face.  The other convention evaluates it on the front face and keeps the back face.  For a
cocycle of degree `k` and a cycle of degree `k + m` the classes of the two products agree up to the
sign `(-1) ^ (k * m)`.

## Main results

* `Published2.Links.LocalCoefficients.relativeCycleClass_frontCap`: the comparison.
-/

universe u v w w'

open Published2.LocalCoefficients

noncomputable section

namespace Published2.Links.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  (L : LocalSystem.{u, v, w} R X) (M : LocalSystem.{u, v, w'} R X) {S T : Set X} {k m n : ℕ}

/-- The cap product that evaluates the cochain on the front face. -/
def frontCap (h : k + m = n) : Cochain L k →ₗ[R] Chain M n →ₗ[R] Chain (tensor L M) m :=
  evaluate L M (simplexMap fun i : Fin (m + 1) => ⟨k + i, by omega⟩)
    (simplexMap fun i : Fin (k + 1) => ⟨i, by omega⟩)

/-- Reversing twice changes nothing. -/
theorem reverse_reverse (n : ℕ) (z : Chain M n) : reverse M n (reverse M n z) = z := by
  change reversalSign n • along M (simplexMap Fin.rev)
    (reversalSign n • along M (simplexMap Fin.rev) z) = z
  rw [map_zsmul, smul_smul, reversalSign_mul_self, one_smul, ← LinearMap.comp_apply, ← along_comp,
    ← simplexMap_comp, Fin.rev_involutive.comp_self, simplexMap_id, along_id, LinearMap.id_apply]

/-- The reversed cap product is the official one of the reversed cochain and chain, up to sign. -/
theorem reverse_frontCap (h : k + m = n) (c : Cochain L k) (z : Chain M n) :
    reverse (tensor L M) m (frontCap L M h c z) = (-1 : ℤ) ^ (k * m) •
      cap L M (show m + k = n by omega) (coreverse L k c) (reverse M n z) := by
  have h1 : reverse (tensor L M) m (frontCap L M h c z) = reversalSign m •
      cap L M (show m + k = n by omega) (coalong L (reversal k) c) (along M (reversal n) z) :=
    congrArg (reversalSign m • ·) (along_reversal_evaluate L M h c z)
  have h2 : cap L M (show m + k = n by omega) (coreverse L k c) (reverse M n z) =
      (reversalSign k * reversalSign n) •
        cap L M (show m + k = n by omega) (coalong L (reversal k) c) (along M (reversal n) z) := by
    change cap L M _ (reversalSign k • coalong L (reversal k) c)
      (reversalSign n • along M (reversal n) z) = _
    rw [map_zsmul, map_zsmul, LinearMap.smul_apply, smul_smul, mul_comm]
  rw [h1, h2, smul_smul]
  congr 1
  subst h
  have h3 : (-1 : ℤ) ^ (k * m) * (-1) ^ (k * m) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [reversalSign_add]
  linear_combination (-(reversalSign k * reversalSign k * reversalSign m)) * h3 -
    reversalSign m * reversalSign_mul_self k

variable {L M}

/-- The cap product of a relative cocycle with a cycle relative to two subspaces is a relative
cycle. -/
theorem frontCap_mem_relativeCycles (h : k + m = n) {c : Cochain L k}
    (hc : c ∈ relativeCocycles L S k) {z : Chain M n} (hz : z ∈ triadCycles M S T n) :
    frontCap L M h c z ∈ relativeCycles (tensor L M) T m := by
  rw [← reverse_reverse (tensor L M) m (frontCap L M h c z), reverse_frontCap]
  exact reverse_mem_relativeCycles (zsmul_mem (cap_mem_relativeCycles _
    (reverse_mem_triadCycles hz) (coreverse_mem_relativeCocycles hc)) _)

/-- **The two conventions agree up to sign.**  For a relative cocycle of degree `k` the class of the
cap product that evaluates it on the front face is its image under the duality map of the chain, up
to the sign `(-1) ^ (k * m)`. -/
theorem relativeCycleClass_frontCap (h : k + m = n) {c : Cochain L k}
    (hc : c ∈ relativeCocycles L S k) {z : Chain M n} (hz : z ∈ triadCycles M S T n) :
    relativeCycleClass (tensor L M) T m ⟨frontCap L M h c z, frontCap_mem_relativeCycles h hc hz⟩ =
      (-1 : ℤ) ^ (k * m) • dualityMap L (show m + k = n by omega) ⟨z, hz⟩
        (relativeCocycleClass L S k ⟨c, hc⟩) := by
  rw [← relativeCycleClass_reverse, ← dualityMap_reverse, ← relativeCocycleClass_coreverse,
    dualityMap_relativeCocycleClass, ← map_zsmul]
  exact congrArg _ (Subtype.ext (reverse_frontCap L M h c z))

end Published2.Links.LocalCoefficients

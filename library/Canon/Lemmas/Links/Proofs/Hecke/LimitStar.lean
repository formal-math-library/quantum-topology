import Canon.Lemmas.Links.Proofs.Hecke.StarStructure
import Canon.Published.Hecke.LimitStar

/-!
# The star operation on the inductive limit of the Hecke algebras

`Published.Hecke.IsLimitStarStructure` says which maps of the inductive limit of the complex Hecke
algebras to itself are its star operation, and `HeckeAlgebraB.limitStarAnti` constructs one for a
parameter `q ≠ -1` that is real or of modulus one. For these parameters the constructed map is the
only star operation, and for the other parameters `q ≠ -1` there is none.

## Main results

* `Published.Links.HeckeStar.isLimitStarStructure_iff`: the star operation is `limitStarAnti`.
* `Published.Links.HeckeStar.exists_isLimitStarStructure_iff`: the parameters with a star operation.
-/

open MulOpposite HeckeAlgebraB
open scoped ComplexConjugate

namespace Published.Links.HeckeStar

variable {q : ℂ}

/-- **`HeckeAlgebraB.limitStarAnti` is the star operation of
`Published.Hecke.IsLimitStarStructure`.** For a parameter `q ≠ -1` that is real or of modulus one, a
map of the inductive limit of the Hecke algebras to itself is a star structure exactly when it is
`limitStarAnti`. -/
theorem isLimitStarStructure_iff (hq : 1 + q ≠ 0) (hβ : conj q = q ∨ q * conj q = 1)
    (s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q) :
    Published.Hecke.IsLimitStarStructure q s ↔ s = limitStarAnti q hq hβ := by
  refine ⟨fun h => funext fun u => ?_, fun h n => ⟨starAnti q hq hβ n,
    (isStarStructure_iff hq hβ _).2 fun _ => rfl, fun x => h ▸ limitStarAnti_toLimit q hq hβ n x⟩⟩
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q u
  obtain ⟨t, ht, hs⟩ := h n
  rw [hs, limitStarAnti_toLimit]
  exact congrArg _ (op_injective ((isStarStructure_iff hq hβ t).1 ht x))

/-- **The parameters with a star operation.** For `q ≠ -1`, the inductive limit of the Hecke
algebras has a star structure exactly when `q` is real or of modulus one. -/
theorem exists_isLimitStarStructure_iff (hq : 1 + q ≠ 0) :
    (∃ s : Limit ℂ (q - 1) q → Limit ℂ (q - 1) q, Published.Hecke.IsLimitStarStructure q s) ↔
      conj q = q ∨ q * conj q = 1 :=
  ⟨fun ⟨_, h⟩ => (exists_isStarStructure_iff hq le_rfl).1 ((h 3).imp fun _ ht => ht.1),
    fun hβ => ⟨_, (isLimitStarStructure_iff hq hβ _).2 rfl⟩⟩

end Published.Links.HeckeStar

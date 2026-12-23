import Canon.Lemmas.BMW.HeckeContent
import Canon.Published2.HeckeSeminormal.ContentVector

/-!
# Jucys–Murphy elements and their joint eigenvectors

The proofs define the Jucys–Murphy elements of a sequence of operators by a recursion. When the
operators are the images of the generators under a representation of the Hecke algebra, these are
the images of the official Jucys–Murphy elements, and the exponents at a joint eigenvector are the
official content vectors.

## Main results

* `Published2.Links.HeckeSeminormal.map_jucysMurphy`: the Jucys–Murphy elements agree.
* `Published2.Links.HeckeSeminormal.hasContent_iff`: the content vectors agree.
-/

namespace Published2.Links.HeckeSeminormal

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ} (g : ℕ → Module.End K V)

/-- The recursion for the Jucys–Murphy elements of operators as a product of two words. -/
private theorem prod_reverse_mul_prod : ∀ i : ℕ,
    ((List.finRange i).map fun j : Fin i => g j).reverse.prod *
      ((List.finRange i).map fun j : Fin i => g j).prod = BMW.jucysMurphy g i
  | 0 => by simp [BMW.jucysMurphy]
  | i + 1 => by
    rw [BMW.jucysMurphy, ← prod_reverse_mul_prod i, List.finRange_succ_last]
    simp [Function.comp_def, mul_assoc]

variable {g}

/-- **The Jucys–Murphy elements agree**: a representation that takes the generators of the Hecke
algebra to the operators `g i` takes the official Jucys–Murphy elements to those of the operators,
for all parameters of the Hecke algebra. -/
theorem map_jucysMurphy {a b : K} {ρ : HeckeAlgebraB K a b n →ₐ[K] Module.End K V}
    (hρ : ∀ i, ρ (HeckeAlgebraB.T a b i) = g i) (i : Fin n) :
    ρ (Published3.heckeJucysMurphy a b i) = BMW.jucysMurphy g i := by
  rw [Published3.heckeJucysMurphy, map_list_prod, List.map_map, List.map_append, List.map_reverse,
    List.prod_append, ← prod_reverse_mul_prod]
  simp only [Function.comp_def, hρ]
  rfl

/-- **The content vectors agree**: the exponents `c` are realised by a joint eigenvector of the
operators exactly if they form a content vector of the representation. -/
theorem hasContent_iff {q : Kˣ} {ρ : HeckeAlgebraB K ((q : K) - ↑q⁻¹) 1 n →ₐ[K] Module.End K V}
    (hρ : ∀ i, ρ (HeckeAlgebraB.T _ _ i) = g i) (c : ℕ → ℤ) :
    BMW.HasContent (q : K) n g c ↔
      Published2.HeckeSeminormal.IsContentVector q ρ fun i => c i := by
  simp only [BMW.HasContent, Published2.HeckeSeminormal.IsContentVector, map_jucysMurphy hρ,
    Fin.forall_iff, Units.smul_def, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, zpow_mul,
    zpow_ofNat]

end Published2.Links.HeckeSeminormal

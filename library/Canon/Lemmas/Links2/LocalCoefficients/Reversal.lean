import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Lemmas.Links2.LocalCoefficients.ReversalPrism
import Canon.Lemmas.Links2.LocalCoefficients.Subspace
import Canon.Published2.LocalCoefficients.RelativeCohomology

/-!
# Reversing the order of the vertices of all simplices

Taking the vertices of all singular simplices in the opposite order, with the sign of this
permutation, is a map of the singular chains with local coefficients that is chain homotopic to the
identity.  The same holds for cochains.

## Main results

* `Published2.LocalCoefficients.boundary_reversalHomotopy`: the homotopy for chains.
* `Published2.LocalCoefficients.coboundary_coreversalHomotopy`: the homotopy for cochains.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

/-- The two descriptions of the inclusion of a face. -/
theorem faceMap_val {n : ℕ} (j : Fin (n + 2)) : faceMap n j = j.succAbove := by
  funext k
  refine Fin.ext ?_
  rw [Fin.succAbove]
  split_ifs with h <;> simp_all [faceMap, Fin.lt_def]

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)

/-- The chain homotopy between the identity and the reversal of simplices. -/
def reversalHomotopy (n : ℕ) : Chain L n →ₗ[R] Chain L (n + 1) :=
  ∑ i ∈ Finset.range (n + 1),
    ((-1) ^ i * reversalSign (n - i)) • along L (simplexMap (foldMap n i))

/-- The homotopy between the identity and the reversal of simplices, for cochains. -/
def coreversalHomotopy (n : ℕ) : Cochain L (n + 1) →ₗ[R] Cochain L n :=
  ∑ i ∈ Finset.range (n + 1),
    ((-1) ^ i * reversalSign (n - i)) • coalong L (simplexMap (foldMap n i))

/-- The boundary as a sum over the faces. -/
theorem boundary_eq_sum (n : ℕ) : boundary L n =
    ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j • along L (simplexMap (faceMap n j)) := by
  rw [Finset.sum_range]
  simp only [faceMap_val]
  rfl

/-- The coboundary as a sum over the faces. -/
theorem coboundary_eq_sum (n : ℕ) : coboundary L n =
    ∑ j ∈ Finset.range (n + 2), (-1 : ℤ) ^ j • coalong L (simplexMap (faceMap n j)) := by
  rw [Finset.sum_range]
  simp only [faceMap_val]
  rfl

/-- **The reversal of simplices is homotopic to the identity**, for chains. -/
theorem boundary_reversalHomotopy (n : ℕ) (c : Chain L (n + 1)) :
    reversalHomotopy L n (boundary L n c) + boundary L (n + 1) (reversalHomotopy L (n + 1) c) =
      reversalSign (n + 1) • along L (simplexMap Fin.rev) c - c := by
  have h := sum_reversal n fun g => along L (simplexMap g) c
  simp only [simplexMap_id, along_id, simplexMap_comp, along_comp, LinearMap.id_apply,
    LinearMap.comp_apply] at h
  rw [← h, boundary_eq_sum, boundary_eq_sum, reversalHomotopy, reversalHomotopy]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring

/-- **The reversal of simplices is homotopic to the identity**, for cochains. -/
theorem coboundary_coreversalHomotopy (n : ℕ) (c : Cochain L (n + 1)) :
    coboundary L n (coreversalHomotopy L n c) +
        coreversalHomotopy L (n + 1) (coboundary L (n + 1) c) =
      reversalSign (n + 1) • coalong L (simplexMap Fin.rev) c - c := by
  have h := sum_reversal n fun g => coalong L (simplexMap g) c
  simp only [simplexMap_id, coalong_id, simplexMap_comp, coalong_comp, LinearMap.id_apply,
    LinearMap.comp_apply] at h
  rw [← h, coboundary_eq_sum, coboundary_eq_sum, coreversalHomotopy, coreversalHomotopy]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul, Finset.smul_sum,
    smul_smul]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    ring

end Published2.LocalCoefficients

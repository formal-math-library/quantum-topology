/-
The genus of the Heegaard splitting given by a Morse function: the number of the proofs and the
official one.
-/
import Canon.Lemmas.Links2.Proofs.Morse.SelfIndexing
import Canon.Lemmas.Links2.Proofs.Morse.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Published2.Morse.HeegaardFlow

/-!
# The genus of the splitting given by a Morse function

The proofs count the critical points of a function on a three-manifold at which the second
derivative is positive on a plane, and those at which it is positive definite. Officially the genus
is read from the numbers of critical points of index zero and one.

## Main result

* `Published2.Links.Morse.splittingGenus_eq`
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {f : M → ℝ}

/-- **The genus of a Morse function is the same in the proofs and officially**, if it has finitely
many critical points of index zero and one, as on every closed three-manifold. -/
theorem splittingGenus_eq (hf : Canon.IsMorseFunction (𝓡 3) f)
    (hfin : {p | Canon.IsLowCritical f p}.Finite) :
    Canon.splittingGenus f = Published2.Morse.splittingGenus f := by
  have h0 {p : M} (hp : Canon.IsCriticalPoint (𝓡 3) f p) :
      (∀ v, v ≠ 0 → 0 < Canon.chartHessian (𝓡 3) f p v v) ↔ Manifold.morseIndexB (𝓡 3) f p = 0 := by
    obtain ⟨i, φ, hi, hφ⟩ := exists_isMorseChart hf.1 (hf.2 p hp)
    rw [hφ.forall_pos_iff, ← hessianIndex_eq_morseIndexB f BoundarylessManifold.isInteriorPoint,
      hφ.hessianIndex_eq hi ((hf.1 p).of_le (by norm_cast))]
  set A : ℕ → Set M := fun i => {p | Manifold.IsCriticalPoint (𝓡 3) f p ∧
    Manifold.morseIndexB (𝓡 3) f p = i} with hA
  have h1 : {p | Canon.IsLowCritical f p} = A 0 ∪ A 1 := by
    ext p
    have h2 : Canon.IsLowCritical f p ↔ Canon.IsCriticalPoint (𝓡 3) f p ∧
        Manifold.morseIndexB (𝓡 3) f p ≤ 1 :=
      ⟨fun h => ⟨h.1, (isLowCritical_iff_of_isMorseFunction hf h.1).1 h⟩,
        fun h => (isLowCritical_iff_of_isMorseFunction hf h.1).2 h.2⟩
    rw [mem_ofPred_eq, h2, Nat.le_one_iff_eq_zero_or_eq_one, and_or_left]
    rfl
  have h2 : {p | Canon.IsCriticalPoint (𝓡 3) f p ∧
      ∀ v, v ≠ 0 → 0 < Canon.chartHessian (𝓡 3) f p v v} = A 0 :=
    Set.ext fun p => and_congr_right fun hp => h0 hp
  rw [h1, finite_union] at hfin
  rw [Canon.splittingGenus, h1, h2, ncard_union_eq _ hfin.1 hfin.2, Published2.Morse.splittingGenus]
  · push_cast
    ring
  · rw [disjoint_left]
    rintro p ⟨-, h3⟩ ⟨-, h4⟩
    omega

end Published2.Links.Morse

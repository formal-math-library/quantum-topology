/-
Joining the local terms with the same support.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.Comparison

/-!
# Joined terms

When each finite set is the support of finitely many terms, their sums form an interaction, with
one term for each set.  It keeps the bounds on the terms through two sites.

* `FurtherTheorems.SpectralFlow.joinTerms`: the sums.
* `FurtherTheorems.SpectralFlow.IsTermFamily.joinTerms`: they are local terms.
* `FurtherTheorems.SpectralFlow.HasPairSums.joinTerms`: their bounds through two sites.
-/

open Finset LatticeDynamics

namespace FurtherTheorems.SpectralFlow

variable {V κ : Type*} {S : κ → Finset V} {M : Type*} [AddCommMonoid M]

/-- The sum of the values at the indices of one support. -/
noncomputable def joinTerms (hS : ∀ Z, {i | S i = Z}.Finite) (g : κ → M) (Z : Finset V) : M :=
  ∑ i ∈ (hS Z).toFinset, g i

variable (hS : ∀ Z, {i | S i = Z}.Finite)

/-- The joined values of finitely many supports sum to the values at all their indices. -/
theorem sum_joinTerms [DecidableEq V] (g : κ → M) {T : Finset (Finset V)} {I : Finset κ}
    (hI : ∀ i, i ∈ I ↔ S i ∈ T) : ∑ Z ∈ T, joinTerms hS g Z = ∑ i ∈ I, g i := by
  rw [← sum_fiberwise_of_maps_to fun i hi => (hI i).1 hi]
  refine sum_congr rfl fun Z hZ => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, hI]
  exact ⟨fun h => ⟨h ▸ hZ, h⟩, And.right⟩

/-- The indices of finitely many supports. -/
noncomputable def indicesOf (T : Finset (Finset V)) : Finset κ :=
  (T.finite_toSet.preimage' fun Z _ => hS Z).toFinset

/-- An index belongs to the supports when its support does. -/
theorem mem_indicesOf {T : Finset (Finset V)} {i : κ} : i ∈ indicesOf hS T ↔ S i ∈ T := by
  simp [indicesOf]

variable {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A} {b : κ → ℝ}
  {f : κ → ℝ → A} {F : V → V → ℝ} {K : ℝ}

/-- Joined local terms are local terms. -/
theorem IsTermFamily.joinTerms (hf : IsTermFamily P S b f) :
    IsTermFamily P id (joinTerms hS b) (joinTerms hS f) where
  mem Z t := by
    rw [SpectralFlow.joinTerms, Finset.sum_apply]
    exact sum_mem fun i hi => ((hS Z).mem_toFinset.1 hi : S i = Z) ▸ hf.mem i t
  isSelfAdjoint Z t := by
    rw [SpectralFlow.joinTerms, Finset.sum_apply]
    exact hf.isSelfAdjoint_sum _ t
  continuous Z := by
    simpa only [SpectralFlow.joinTerms, ← Finset.sum_apply] using hf.continuous_sum _
  norm_le Z t := by
    rw [SpectralFlow.joinTerms, Finset.sum_apply]
    exact norm_sum_le_of_le _ fun i _ => hf.norm_le i t

/-- Joined bounds have the same bounds through two sites. -/
theorem HasPairSums.joinTerms [DecidableEq V] (hK : HasPairSums S b F K) :
    HasPairSums id (joinTerms hS b) F K := fun x y T hT => by
  rw [sum_joinTerms hS b fun i => mem_indicesOf hS]
  exact hK x y _ fun i hi => hT _ ((mem_indicesOf hS).1 hi)

end FurtherTheorems.SpectralFlow

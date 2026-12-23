/-
The weight filtration of a projective variety, computed by compactified hypercoverings, is the
vanishing filtration.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Additivity.Extension
import Canon.Lemmas.FurtherNotions.WeightFiltration.Agreement
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hypercovering.Projective
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Coboundary
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Hypercovering

/-!
# The weight filtration of a projective variety

A compactified hypercovering of a projective variety is a hypercovering by nonsingular projective
varieties.  The classes of weight at most `k` are then those that vanish on the realisation of the
first levels, which is one step of the vanishing filtration whatever the hypercovering.

* `FurtherNotions.weightFiltration_ofPair`: the weight filtration is the vanishing filtration.
-/

open AlgebraicTopology Module Module.Grassmannian Topology Set

noncomputable section

namespace FurtherNotions

open WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {a b r : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)} {hZ : IsZariskiClosedPair Z}

open CompactifiedHypercovering

/-- On every hypercovering the classes of weight at most `k` are a step of the vanishing
filtration. -/
theorem isWeightLE_iff {i : ℕ} (H : CompactifiedHypercovering (ComplexVariety.ofPair hZ) (i + 1))
    (k : ℕ) (c : singularCohomologyB ℚ Z ℚ i) :
    H.IsWeightLE k c ↔ c ∈ vanishingFiltration Z hZ i k := by
  have := hZ.compactSpace
  have h : i - k ≤ i + 2 := by omega
  rw [vanishingFiltration_eq_ker hZ (Nat.lt_succ_self _) H.isHypercovering_toTruncation k h]
  exact H.isWeightLE_iff_map_realisationMap_eq_zero h c

/-- **The weight filtration of a projective variety is the vanishing filtration.** -/
theorem weightFiltration_ofPair (hZ : IsZariskiClosedPair Z) (i : ℕ) :
    weightFiltration Z hZ i = vanishingFiltration Z hZ i := by
  obtain ⟨D, hD⟩ := exists_isHypercovering hZ (i + 2)
  have : Nonempty (CompactifiedHypercovering (ComplexVariety.ofPair hZ) (i + 1)) :=
    ⟨ofIsHypercovering hD⟩
  have key {F G : IncreasingFiltration ℚ (singularCohomologyB ℚ Z ℚ i)} (h : F.toFun = G.toFun) :
      F = G := by
    cases F
    cases G
    cases h
    rfl
  refine key (funext fun k => Submodule.ext fun c => mem_weightFiltration_iff.trans ?_)
  exact (forall_congr' fun H => isWeightLE_iff H k c).trans (forall_const _)

end FurtherNotions

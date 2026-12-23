/-
The pull-backs along regular maps are morphisms of mixed Hodge structures.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Structure
import Canon.Lemmas.FurtherNotions.WeightFiltration.StrictPullback

/-!
# Pull-backs as morphisms of mixed Hodge structures

The pull-back along a regular map of projective varieties respects the Hodge filtrations, and
strictly so: a pull-back that lies in `F^p` is that of a class in `F^p`.

## Main results

* `FurtherNotions.WeightFiltration.map_mem_hodge`
* `FurtherNotions.WeightFiltration.exists_mem_hodge_map_eq`
-/

open AlgebraicTopology Module Module.Grassmannian
open scoped TensorProduct

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
  [Module ℂ V'] [FiniteDimensional ℂ V'] {a b a' b' : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {g : C(Z', Z)}
  (hZ : IsZariskiClosedPair Z) (hZ' : IsZariskiClosedPair Z') (hg : IsRegularPairMap Z' Z g) {i : ℕ}
  [FiniteDimensional ℚ (singularCohomologyB ℚ Z ℚ i)]
  [FiniteDimensional ℚ (singularCohomologyB ℚ Z' ℚ i)] {p : ℤ}

include hg

/-- **The Hodge filtration is functorial.** -/
theorem map_mem_hodge {c : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i}
    (hc : c ∈ (mixedHodgeStructure hZ i).hodge p) :
    (singularCohomologyB.map ℚ ℚ i g).baseChange ℂ c ∈ (mixedHodgeStructure hZ' i).hodge p := by
  obtain ⟨X', X, hX', hX, ⟨f⟩⟩ := exists_isHypercovering_homOver hZ hZ' hg (i + 2)
  have hi := Nat.lt_succ_self (i + 1)
  rw [hodge_mixedHodgeStructure hZ hX hi] at hc
  rw [hodge_mixedHodgeStructure hZ' hX' hi, Submodule.mem_comap, ← f.formMap_complexFormsMap]
  exact HodgeOperators.map_mem_hodgeFiltration (formMap_typeMap f) hc

/-- **Pull-backs are strict** for the Hodge filtration: a pull-back in `F^p` along a regular map is
the pull-back of a class in `F^p`. -/
theorem exists_mem_hodge_map_eq {c : ℂ ⊗[ℚ] singularCohomologyB ℚ Z ℚ i}
    (hc : (singularCohomologyB.map ℚ ℚ i g).baseChange ℂ c ∈ (mixedHodgeStructure hZ' i).hodge p) :
    ∃ b ∈ (mixedHodgeStructure hZ i).hodge p, (singularCohomologyB.map ℚ ℚ i g).baseChange ℂ b =
      (singularCohomologyB.map ℚ ℚ i g).baseChange ℂ c := by
  obtain ⟨X', X, hX', hX, ⟨f⟩⟩ := exists_isHypercovering_homOver hZ hZ' hg (i + 2)
  have hi := Nat.lt_succ_self (i + 1)
  rw [hodge_mixedHodgeStructure hZ' hX' hi, Submodule.mem_comap, ← f.formMap_complexFormsMap] at hc
  obtain ⟨b, hb, hbc⟩ := HodgeOperators.exists_mem_hodgeFiltration (formMap_typeMap f) hc
  obtain ⟨b, rfl⟩ := (complexFormsMap_bijective hZ hX hi).2 b
  rw [f.formMap_complexFormsMap, f.formMap_complexFormsMap] at hbc
  rw [hodge_mixedHodgeStructure hZ hX hi]
  exact ⟨b, hb, (complexFormsMap_bijective hZ' hX' hi).1 hbc⟩

end FurtherNotions.WeightFiltration

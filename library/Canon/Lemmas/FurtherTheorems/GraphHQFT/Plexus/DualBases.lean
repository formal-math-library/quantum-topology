/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.SixJ

/-!
# The states of a rim are dual bases

In a non-degenerate spherical category the vectors and the covectors of two objects are dual bases
for the trace.

## Main results

* `FurtherTheory.GraphHQFT.bijective_tracePairing`: the trace pairings are perfect.
* `FurtherTheory.GraphHQFT.sphericalTrace_vec_covec`, `FurtherTheory.GraphHQFT.sum_trace_vec`,
  `FurtherTheory.GraphHQFT.sum_trace_covec`: the dual bases.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork FurtherTheory.AssociatorBlocks
open StateSum (tracePairing sphericalTrace)

universe w v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (hC : IsNonDegenerate C)

include hC

/-- The trace pairings of a non-degenerate category are perfect. -/
theorem bijective_tracePairing (X Y : C) :
    Function.Bijective (tracePairing (sphericalTrace k) X Y) := by
  have := IsAdditiveSpherical.finite_hom (k := k) (C := C)
  obtain ⟨b, b', hb⟩ := StateSum.exists_isDualPair_tracePairing k
    (IsAdditiveSpherical.algebraMap_bijective (k := k) (C := C)) hC X Y
  rw [StateSum.sphericalTrace_eq_scalarTraceForm]
  refine ⟨fun f g h => ?_, fun φ => ⟨∑ i, φ (b' i) • b i, LinearMap.ext fun y => ?_⟩⟩
  · rw [← hb.1 f, ← hb.1 g]
    simp only [h]
  · conv_rhs => rw [← hb.2 y, map_sum]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The vectors and the covectors of two objects are dual. -/
theorem sphericalTrace_vec_covec (X Y : C) {m n : ℕ} (hm : m < Module.finrank k (X ⟶ Y))
    (hn : n < Module.finrank k (X ⟶ Y)) :
    sphericalTrace k X (vec k X Y m ≫ covec k X Y n) = if m = n then 1 else 0 := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  have h := tracePairing_inverseOrZero (bijective_tracePairing hC Y X)
    ((Module.finBasis k (X ⟶ Y)).coord ⟨n, hn⟩) (Module.finBasis k (X ⟶ Y) ⟨m, hm⟩)
  rw [← covec_fin, ← vec_fin] at h
  refine h.trans ?_
  rw [vec_fin, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  simp

variable (k) in
private theorem isTraceDual (X Y : C) [Module.Finite k (X ⟶ Y)] :
    IsTraceDual (k := k) (Module.finBasis k (X ⟶ Y)) fun n => covec k X Y n := by
  intro i j
  rw [← vec_fin, sphericalTrace_vec_covec hC X Y i.2 j.2]
  simp [Fin.ext_iff]

/-- A morphism in terms of the covectors. -/
theorem sum_trace_vec {X Y : C} (g : Y ⟶ X) :
    ∑ n : Fin (Module.finrank k (X ⟶ Y)), sphericalTrace k X (vec k X Y n ≫ g) • covec k X Y n =
      g := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  simpa [vec_fin] using (isDualPair (isTraceDual k hC X Y) hC).2 g

/-- A morphism in terms of the vectors. -/
theorem sum_trace_covec {X Y : C} (f : X ⟶ Y) :
    ∑ n : Fin (Module.finrank k (X ⟶ Y)), sphericalTrace k X (f ≫ covec k X Y n) • vec k X Y n =
      f := by
  have := IsAdditiveSpherical.finite_hom (k := k) X Y
  simpa [vec_fin] using (isDualPair (isTraceDual k hC X Y) hC).1 f

end FurtherTheory.GraphHQFT

end

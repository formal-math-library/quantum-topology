/-
Projections to a degree and the rank of a transposed map.
-/
import Canon.Lemmas.GridConcordance.Algebra.DualCongr
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Ranks of transposed maps

The rank of a map between spans of finitely many generators is that of its transpose; with the
projection to the generators of one degree it compares the homology of a filtered complex with
that of its dual degree by degree.

## Main results

* `GridConcordance.range_degreeProjection`, `GridConcordance.finrank_range_transposeMap`.
-/

namespace GridConcordance

/-- The projection to the generators of a given degree. -/
noncomputable def degreeProjection {α : Type} (deg : α → ℤ) (e : ℤ) :
    (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x => if deg x = e then Finsupp.single x 1 else 0

/-- The projection on a generator. -/
theorem degreeProjection_single {α : Type} (deg : α → ℤ) (e : ℤ) (x : α) :
    degreeProjection deg e (Finsupp.single x 1) = if deg x = e then Finsupp.single x 1 else 0 := by
  rw [degreeProjection, Finsupp.linearCombination_single, one_smul]

/-- The image of the projection is spanned by the generators of that degree. -/
theorem range_degreeProjection {α : Type} (deg : α → ℤ) (e : ℤ) :
    LinearMap.range (degreeProjection deg e) =
      Finsupp.supported (ZMod 2) (ZMod 2) {x | deg x = e} := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => rw [map_add]; exact add_mem hv hw
    | single x r =>
      rw [← mul_one r, ← smul_eq_mul (a := r), ← Finsupp.smul_single, map_smul,
        degreeProjection_single]
      refine Submodule.smul_mem _ r ?_
      split_ifs with h
      · exact Finsupp.single_mem_supported (R := ZMod 2) 1 h
      · exact zero_mem _
  · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Finsupp.single x 1, by rw [degreeProjection_single, if_pos (show deg x = e from hx)]⟩

/-- A map and its transpose have the same rank. -/
theorem finrank_range_transposeMap {α : Type} [Finite α]
    (f : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)) :
    Module.finrank (ZMod 2) (LinearMap.range (transposeMap f)) =
      Module.finrank (ZMod 2) (LinearMap.range f) := by
  classical
  have := Fact.mk Nat.prime_two
  have := Fintype.ofFinite α
  let b : Module.Basis α (ZMod 2) (α →₀ ZMod 2) := Finsupp.basisSingleOne
  have hT : LinearMap.toMatrix b b (transposeMap f) = (LinearMap.toMatrix b b f).transpose := by
    ext x y
    simp [b, LinearMap.toMatrix_apply, Matrix.transpose_apply, transposeMap_single_apply]
  have hr (g : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2)) :
      (LinearMap.toMatrix b b g).rank = Module.finrank (ZMod 2) (LinearMap.range g) := by
    rw [Matrix.rank_eq_finrank_range_toLin _ b b, Matrix.toLin_toMatrix]
  rw [← hr, ← hr, hT, Matrix.rank_transpose]

end GridConcordance

import Canon.Lemmas.SSet.RealizationComponents

/-!
# Realizations of finite simplicial sets are compact

The lemmas here are about simplicial sets of Mathlib alone.

## Main results

* `compactSpace_toTop_of_finite`: the realization of a finite simplicial set is compact.
* `isEmpty_real_homeomorph_toTop`: the real line is no realization of a finite simplicial set.
-/

universe u

open CategoryTheory Opposite Simplicial

namespace FoundationalLemmas.Straightening

/-- The realization of a finite simplicial set is compact, being covered by the characteristic
maps of its finitely many non-degenerate simplices. -/
theorem compactSpace_toTop_of_finite (K : SSet.{u}) [K.Finite] :
    CompactSpace (SSet.toTop.obj K) := by
  refine Function.Surjective.compactSpace (X := Σ s : K.N, _root_.stdSimplex ℝ (Fin (s.dim + 1)))
    (f := fun p => SSet.toTopSimplexMap (n := ⦋p.1.dim⦌) p.1.simplex p.2)
    (continuous_sigma fun s => (SSet.toTopSimplexMap (n := ⦋s.dim⦌) s.simplex).continuous)
    fun p => ?_
  obtain ⟨n, x, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq p
  induction n using SimplexCategory.rec with | _ n
  obtain ⟨m, f, _, y, rfl⟩ := K.exists_nonDegenerate x
  exact ⟨⟨SSet.N.mk _ y.2, _root_.stdSimplex.map f z⟩,
    (SSet.toTopSimplexMap_map f y.1 z).symm⟩

/-- The real line is homeomorphic to the realization of no finite simplicial set. -/
theorem isEmpty_real_homeomorph_toTop (K : SSet.{0}) [K.Finite] :
    IsEmpty (ℝ ≃ₜ SSet.toTop.obj K) :=
  ⟨fun e => by
    have := compactSpace_toTop_of_finite K
    have := e.symm.compactSpace
    exact not_compactSpace_iff.2 inferInstance this⟩

end FoundationalLemmas.Straightening

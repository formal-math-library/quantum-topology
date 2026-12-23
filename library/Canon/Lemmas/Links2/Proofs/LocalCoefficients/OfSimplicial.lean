import Canon.Lemmas.Links2.Proofs.LocalCoefficients.Cycles

/-!
# Simplicial chains as singular chains with coefficients in a local system

A local system with one module `V` for all points has the same simplicial chains and the same
singular chains as its official system of local coefficients.  The map from the first to the second
that regards the simplices of a triangulation as singular simplices is also the same.
-/

noncomputable section

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X] (ℒ : SpineCalculus.Singular.LocalSystem R V X) (T : TriangulationB X)

/-- **From simplicial to singular chains.**  For every triangulation and every local system with
module `V`, the embedding `SpineCalculus.Singular.ofSimplices` of the simplicial chains in the
singular chains is the official map. -/
theorem singularChainEquiv_ofSimplices (k : ℕ) (c : T.Simplex k →₀ V) :
    singularChainEquiv ℒ k (ofSimplices T R V k c) =
      ofSimplicial (system ℒ) T k (simplicialChainEquiv ℒ T k c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    rw [ofSimplices_single, singularChainEquiv_single, simplicialChainEquiv_single]
    refine Eq.trans (congrArg (DFinsupp.single _) ?_) (ofSimplicial_single (system ℒ) s a).symm
    rw [CategoryTheory.eqToHom_map]
    rfl

end Published2.Links.LocalCoefficients

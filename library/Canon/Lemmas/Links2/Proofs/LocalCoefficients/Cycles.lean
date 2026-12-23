import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Comparison
import Canon.Lemmas.Links2.LocalCoefficients.Simplicial
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularLocalSystem

/-!
# Cycles with coefficients in a local system with one module

A local system with module `V`, as it is used in the proof that the one-loop torsion is invariant,
has the same simplicial chains as its official system of local coefficients, with the same boundary.
So the singular and the simplicial cycles with coefficients in it are the official ones.

## Main results

* `Published2.Links.LocalCoefficients.simplicialChainEquiv_simplexBdry`
* `Published2.Links.LocalCoefficients.cycles_eq_comap`
* `Published2.Links.LocalCoefficients.simplexCycles_eq_comap`
-/

noncomputable section

open SingularSubdivision

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X] (ℒ : SpineCalculus.Singular.LocalSystem R V X) (T : TriangulationB X)

/-- The chains of simplices of a triangulation with coefficients in `V` are the official simplicial
chains with coefficients in the system of `ℒ`. -/
def simplicialChainEquiv (k : ℕ) : (T.Simplex k →₀ V) ≃ₗ[R] SimplicialChain (system ℒ) T k := by
  classical exact finsuppLequivDFinsupp R

open scoped Classical in
/-- The chain of a single simplex with a coefficient. -/
theorem simplicialChainEquiv_single {k : ℕ} (s : T.Simplex k) (a : V) :
    simplicialChainEquiv ℒ T k (Finsupp.single s a) = DFinsupp.single s a :=
  Finsupp.toDFinsupp_single s a

/-- The boundary of chains of simplices with coefficients in a local system with module `V`,
`LocalSystem.simplexBdry`, is the official simplicial boundary. -/
theorem simplicialChainEquiv_simplexBdry (k : ℕ) (c : T.Simplex (k + 1) →₀ V) :
    simplicialChainEquiv ℒ T k (ℒ.simplexBdry T k c) =
      simplicialBoundary (system ℒ) T k (simplicialChainEquiv ℒ T (k + 1) c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    rw [simplicialChainEquiv_single, SpineCalculus.Singular.LocalSystem.simplexBdry_single, map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (simplicialBoundary_single _ s _).symm
    rw [map_zsmul, simplicialChainEquiv_single]
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (congrArg (DFinsupp.single (s.face i)) ?_)
    refine congrArg (fun τ => ℒ.val τ a) (ContinuousMap.ext fun t => ?_)
    refine TriangulatedSpace.toSingular_eq_edgePath s (first_pair_mem_faces s i) rfl
      (s.face_vertex i 0).symm (stdSimplexHomeomorphUnitInterval t) ?_
    have ht : 1 - t.1 1 = t.1 0 := by
      have := t.2.2
      rw [Fin.sum_univ_two] at this
      linarith
    change ∑ j, t.1 j • (![vertices (k + 1) 0, vertices (k + 1) (i.succAbove 0)] j).1 =
      (1 - t.1 1) • _ + t.1 1 • _
    rw [Fin.sum_univ_two, ht]
    rfl

/-- The cycles of the singular chains with coefficients in a local system with module `V`,
`LocalSystem.cycles`, are the official cycles `Published2.LocalCoefficients.cycles`. -/
theorem cycles_eq_comap (k : ℕ) :
    ℒ.cycles k = (cycles (system ℒ) k).comap (singularChainEquiv ℒ k).toLinearMap := by
  cases k with
  | zero => rfl
  | succ k =>
    ext c
    refine Iff.trans ?_ (Iff.of_eq (congrArg (· = 0) (singularChainEquiv_bdry ℒ k c)))
    exact (LinearEquiv.map_eq_zero_iff _).symm

/-- The cycles of the chains of simplices with coefficients in a local system with module `V`,
`LocalSystem.simplexCycles`, are the official simplicial cycles
`Published2.LocalCoefficients.simplicialCycles`. -/
theorem simplexCycles_eq_comap (k : ℕ) :
    ℒ.simplexCycles T k =
      (simplicialCycles (system ℒ) T k).comap (simplicialChainEquiv ℒ T k).toLinearMap := by
  cases k with
  | zero => rfl
  | succ k =>
    ext c
    refine Iff.trans ?_ (Iff.of_eq (congrArg (· = 0) (simplicialChainEquiv_simplexBdry ℒ T k c)))
    exact (LinearEquiv.map_eq_zero_iff _).symm

end Published2.Links.LocalCoefficients

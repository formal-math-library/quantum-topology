import Canon.Lemmas.Links2.LocalCoefficients.Subdivision
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularLocalSystem

/-!
# Barycentric subdivision with coefficients in a local system

In the proof that the one-loop torsion is invariant, barycentric subdivision and its homotopy to the
identity are defined for singular chains with coefficients in a local system with one module for all
points. They are the official operators for the official system of local coefficients.

## Main results

* `Published2.Links.LocalCoefficients.singularChainEquiv_subdiv`: the subdivisions agree.
* `Published2.Links.LocalCoefficients.singularChainEquiv_iterHomotopy`: the homotopies to repeated
  subdivision agree.
-/

noncomputable section

open CategoryTheory SingularSubdivision

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X] (ℒ : SpineCalculus.Singular.LocalSystem R V X) {k m : ℕ}

/-- The operators on singular chains which a linear chain of the standard simplex gives agree. -/
theorem singularChainEquiv_extend (c : LinearChain (stdSimplex ℝ (Fin (k + 1))) m)
    (x : Chains X V k) :
    singularChainEquiv ℒ m (ℒ.extend c x) = alongChain (system ℒ) c (singularChainEquiv ℒ k x) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ a =>
    rw [SpineCalculus.Singular.LocalSystem.extend_single, singularChainEquiv_single]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
    | single w n =>
      rw [← Finsupp.smul_single_one w n, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, map_zsmul, SpineCalculus.Singular.LocalSystem.realize_single,
        singularChainEquiv_single, alongChain_single]
      refine congrArg (n • ·) (Eq.trans ?_ (along_single (system ℒ) _ σ a).symm)
      refine congrArg (DFinsupp.single (σ.comp (affineIn (convex_splx k) w))) ?_
      refine Eq.trans ?_ (transport_system ℒ σ _ _ a).symm
      exact congrArg (fun q => ℒ.segment (convex_splx k) σ _ q a)
        (LinearChain.simplex_vertex _ w 0).symm

/-- **Barycentric subdivision** with coefficients in a local system with one module is the official
one. -/
theorem singularChainEquiv_subdiv (x : Chains X V k) :
    singularChainEquiv ℒ k (ℒ.subdiv k x) =
      subdivision (system ℒ) k (singularChainEquiv ℒ k x) := by
  rw [SpineCalculus.Singular.LocalSystem.subdiv, singularChainEquiv_extend, subdivision,
    LinearChain.subdivision_eq_sd]
  exact congrArg (fun b => alongChain (system ℒ) (TupleComplex.sd b (k + 1) _) _)
    (funext fun _ => funext fun w => (LinearChain.barycentre_eq_bary w).symm)

/-- The homotopy from the identity to barycentric subdivision is the official one. -/
theorem singularChainEquiv_subdivHomotopy (x : Chains X V k) :
    singularChainEquiv ℒ (k + 1) (ℒ.subdivHomotopy k x) =
      subdivisionHomotopy (system ℒ) k (singularChainEquiv ℒ k x) := by
  rw [SpineCalculus.Singular.LocalSystem.subdivHomotopy, singularChainEquiv_extend,
    subdivisionHomotopy, LinearChain.subdivisionHomotopy_eq_hty]
  exact congrArg (fun b => alongChain (system ℒ) (TupleComplex.hty b (k + 1) _) _)
    (funext fun _ => funext fun w => (LinearChain.barycentre_eq_bary w).symm)

/-- Repeated barycentric subdivision is the official one. -/
theorem singularChainEquiv_subdiv_pow (N : ℕ) (x : Chains X V k) :
    singularChainEquiv ℒ k ((ℒ.subdiv k ^ N) x) =
      (subdivision (system ℒ) k ^ N) (singularChainEquiv ℒ k x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      singularChainEquiv_subdiv, ih]

/-- **The homotopy to repeated subdivision** with coefficients in a local system with one module is
the official one. -/
theorem singularChainEquiv_iterHomotopy (N : ℕ) (x : Chains X V k) :
    singularChainEquiv ℒ (k + 1) (ℒ.iterHomotopy k N x) =
      iteratedHomotopy (system ℒ) N k (singularChainEquiv ℒ k x) := by
  rw [SpineCalculus.Singular.LocalSystem.iterHomotopy, iteratedHomotopy, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, singularChainEquiv_subdivHomotopy,
    singularChainEquiv_subdiv_pow]

end Published2.Links.LocalCoefficients

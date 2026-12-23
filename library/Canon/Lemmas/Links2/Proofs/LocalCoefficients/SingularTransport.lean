import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Coefficients
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularLocalSystem
import Canon.Published2.LocalCoefficients.Monodromy

/-!
# Transport, monodromy and changes of coefficients of local systems with one module

A local system with one module `V` and an automorphism of `V` for each singular edge is an official
system of local coefficients. This file compares its operations with the official ones: the
transport along a class of paths, the monodromy, the conjugation by automorphisms at the points, and
the system with trivial transports.
-/

noncomputable section

open CategoryTheory SingularSubdivision

universe u v w

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients SpineCalculus.Singular

variable {R : Type v} [CommRing R] {V : Type w} [AddCommGroup V] [Module R V] {X : Type u}
  [TopologicalSpace X] (ℒ : SpineCalculus.Singular.LocalSystem R V X)

/-- **Transport.**  The transport `LocalSystem.pathVal` along a homotopy class of paths is the
isomorphism which the official system gives for this class. -/
theorem toLinearEquiv_map_system {a b : X} (q : Path.Homotopic.Quotient a b) :
    (asIso ((system ℒ).map (FundamentalGroupoid.fromPath q))).toLinearEquiv = ℒ.pathVal q :=
  LinearEquiv.ext fun _ => rfl

/-- **Monodromy.**  The monodromy `LocalSystem.monodromy` of a class of loops is the official
monodromy representation of the system at this class. -/
theorem monodromy_system (x : X) (γ : FundamentalGroup X x) :
    monodromy (system ℒ) x γ = (ℒ.monodromy γ).toLinearMap :=
  rfl

/-- The singular edge of a path starts where the path does. -/
theorem pathEdge_vertex_zero {a b : X} (p : Path a b) : pathEdge p (vertices 1 0) = a :=
  (congrArg (pathEdge p) Hurewicz.homeo_symm_zero.symm).trans
    ((congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply 0)).trans p.source)

/-- The singular edge of a path ends where the path does. -/
theorem pathEdge_vertex_one {a b : X} (p : Path a b) : pathEdge p (vertices 1 1) = b :=
  (congrArg (pathEdge p) Hurewicz.homeo_symm_one.symm).trans
    ((congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply 1)).trans p.target)

/-- **Conjugation.**  The local system `LocalSystem.conj`, conjugated by automorphisms `g x` at the
points, is the official system whose fibres are replaced along these automorphisms. -/
theorem system_conj (g : X → (V ≃ₗ[R] V)) :
    system (ℒ.conj g) = (system ℒ).copyObj (fun _ => ModuleCat.of R V)
      fun x => (g x.as).toModuleIso := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y q => ?_
  induction q using _root_.Quotient.inductionOn with | _ p => ?_
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  change g (pathEdge p (vertices 1 1)) (ℒ.val (pathEdge p) ((g (pathEdge p (vertices 1 0))).symm v))
    = g y.as (ℒ.val (pathEdge p) ((g x.as).symm v))
  rw [pathEdge_vertex_zero, pathEdge_vertex_one]

/-- **The constant system.**  The local system `LocalSystem.trivial` with trivial transports is the
official constant system. -/
theorem system_trivial :
    system (SpineCalculus.Singular.LocalSystem.trivial X R V) = constant X (ModuleCat.of R V) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y q => ?_
  induction q using _root_.Quotient.inductionOn with | _ p => rfl

end Published2.Links.LocalCoefficients

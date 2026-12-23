/-
The class of a logarithm: the notion of the proofs and the official one.
-/
import Canon.Bridge.Proofs.AlgebraicTopology.RelativeCohomologyOne
import Canon.Lemmas.Links2.Proofs.Winding.LogarithmChange
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ShiftAlong
import Canon.Published2.Winding.LogClass

/-!
# The class of a logarithm

A function without zeros has a class in the first cohomology of its domain relative to a set of base
points, given by the increase of its logarithm along paths.  The class of the proofs is the official
one, also on the complement of the graph of a decorated cobordism, where the proofs use it to change
the class of the cobordism.

## Main results

* `Published2.Links.Winding.equivOther_logClass`: for every space and every totally disconnected set
  of base points.
* `Published2.Links.Winding.windingClass_eq_logClass`: for decorated cobordisms.
-/

open AlgebraicTopology

noncomputable section

namespace Published2.Links.Winding

/-- Every path in a totally disconnected set is constant, as the official class of a logarithm asks
of the set of base points. -/
theorem eq_of_joined {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsTotallyDisconnected S)
    (x y : S) (h : Joined x y) : x = y := by
  have := totallyDisconnectedSpace_subtype_iff.2 hS
  exact isPathConnected_pathComponent.isConnected.isPreconnected.subsingleton
    (mem_pathComponent_self x) h

/-- The class of a logarithm relative to a totally disconnected set is the official one. -/
theorem equivOther_logClass {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {S : Set X}
    (hS : IsTotallyDisconnected S) (F : C(X, {z : ℂ // z ≠ 0})) (χ : ℂ →+ A) :
    relativeCohomology.equivOther S (Published2.Winding.logClass ℤ (eq_of_joined hS) F χ) =
      Canon.RelativeCohomologyOne.mk (Canon.CircleWinding.logCocycle F χ hS) := by
  have key (τ : Canon.SingularSimplex X 1) :
      Published2.Winding.logCochain F χ (SingularSimplex.ofMap τ) =
        χ (Canon.logIncrement F τ 0 1) := by
    rw [LogarithmChange.logIncrement_eq_logChange, Published2.Winding.logCochain]
    refine congrArg (fun γ => χ (Published2.Winding.logChange (F.comp γ))) ?_
    ext t
    exact DFunLike.congr_fun (SingularSimplex.toMap_ofMap τ) _
  exact congrArg Canon.RelativeCohomologyOne.mk (Subtype.ext (funext key))

variable {r : ℕ} [r.AtLeastTwo] {S T : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)

/-- The finite set of base points of a decorated cobordism is totally disconnected. -/
theorem isTotallyDisconnected_basePoints :
    IsTotallyDisconnected (Subtype.val ⁻¹' M.basePoints : Set M.Complement) :=
  have : Finite (Subtype.val ⁻¹' M.basePoints : Set M.Complement) :=
    M.finite_basePoints.preimage Subtype.val_injective.injOn
  totallyDisconnectedSpace_subtype_iff.1 inferInstance

/-- **The class of a function on a decorated cobordism is the official class of its logarithm**, for
every decorated cobordism `M`, every function `F` without zeros on `M` and every homomorphism `χ`:
it is the class of the restriction of `F` to the complement of the graph, relative to the base
points of `M`. -/
theorem windingClass_eq_logClass (F : C(M.Carrier, {z : ℂ // z ≠ 0}))
    (χ : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    M.windingClass F χ = relativeCohomology.equivOther _ (Published2.Winding.logClass ℤ
      (eq_of_joined (isTotallyDisconnected_basePoints M))
        (F.comp ⟨Subtype.val, continuous_subtype_val⟩) χ) :=
  (equivOther_logClass _ _ χ).symm

end Published2.Links.Winding

end

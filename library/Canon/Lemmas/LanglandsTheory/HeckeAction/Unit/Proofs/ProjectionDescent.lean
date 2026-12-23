import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.CurveDescent
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootedDescent
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ModifiedChains

/-!
# Chains over the projection descend

Over the projection no colour acts and there is one cut, so chains with roots on the curve over
reduced algebras come from reduced algebras of finite type, for a reductive group.

## Main results

* `LanglandsTheory.exists_descended_projectionChain`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

noncomputable section

namespace LanglandsTheory

/-- No colour acts along the projection. -/
theorem actingInputs_projectionOperation (n : ℕ) :
    ModuleOperation.actingInputs (projectionOperation.{u} n) = ∅ :=
  actingInputs_eq_empty (projectionOperation_toOperationObj.{u} n) fun i =>
    actingInputs_toForget n (unitSingle.{u + 1} n).longAvoiding.obj.hom i

/-- The projection has one cut. -/
theorem subsingleton_globalCut_projection (n : ℕ) :
    Subsingleton (GlobalCut (projectionOperation.{u} n)) :=
  ⟨fun a b => Subtype.ext (GlobalNode.ext
    ((Set.subset_empty_iff.1 (actingInputs_projectionOperation n ▸ a.1.inputs_subset)).trans
      (Set.subset_empty_iff.1 (actingInputs_projectionOperation n ▸ b.1.inputs_subset)).symm)
    (a.2.trans b.2.symm))⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- **Chains with roots over the projection descend.** -/
theorem exists_descended_projectionChain (hH : HopfAlgebra.IsReductive k H) (n : ℕ)
    (x : (Hecke.rootedCurveFibre L (projectionOperation.{u} n)).obj)
    (hx : IsReduced ((Hecke.rootedCurveFibre L (projectionOperation.{u} n)).p.obj x)) :
    ∃ v : (Hecke.rootedCurveFibre L (projectionOperation.{u} n)).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k ((Hecke.rootedCurveFibre L (projectionOperation.{u} n)).p.obj v) ∧
      IsReduced ((Hecke.rootedCurveFibre L (projectionOperation.{u} n)).p.obj v) :=
  have := subsingleton_globalCut_projection.{u} n
  Hecke.exists_descended_rootedCurveFibre (GlobalCut.start _)
    (fun a ha => Hecke.exists_descended_curveFibre_of_no_acting hH
      (actingInputs_projectionOperation n) a ha) x hx

end LanglandsTheory

end

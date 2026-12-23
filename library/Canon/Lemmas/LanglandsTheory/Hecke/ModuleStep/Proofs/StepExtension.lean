import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepSlice
import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepUnique

/-!
# Transport along node extensions from the existence of chains

For a node extension with the least node of the part over the start, transport of chains on the
curve has universally left adjointable de Rham map, and chains descend along it, as soon as chains
over the part descend and every modification of the bundle of such a chain at its start is the
first modification of a chain over the whole.

## Main results

* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_curveTransport_nodeExtension`
* `LanglandsTheory.Hecke.exists_descended_curveFibre_nodeExtension`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry InfinityCat

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hG : HopfAlgebra.IsReductive k H) {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'}
  (hA : IsNodeExtension o) {N : GlobalNode ρ'} (hN : IsLeastOverStart o N)
  (hdesc : ∀ x : (curveFibre X (hopfGroup k H) ρ').obj, IsReduced x.1.algebra →
    ∃ v : (curveFibre X (hopfGroup k H) ρ').obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra)
  (hsurj : ∀ (v : (curveFibre X (hopfGroup k H) ρ').obj) (A : CommAlgCat.{u} k),
    IsReduced A → ∀ M : Modification A (stepPoints N v) (stepBundle v).torsor,
      ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
        (e : (stepChain y).1.algebra = A),
        Modification.IsPush (eqToHom e).hom
          (stepModification hN.inputs_eq_empty hN.start_le y) M)

include hG hA hdesc hsurj

/-- **Transport along a node extension is universally left adjointable**. -/
theorem isUniversallyLeftAdjointable_curveTransport_nodeExtension :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (curveTransport X (hopfGroup k H) o)) :=
  isUniversallyLeftAdjointable_curveTransport_of_modifications hG hN.inputs_eq_empty hN.start_le
    (fun _ y y' e _ h => existsUnique_hom_of_isPush_stepModification hA _ _ y y' e h) hsurj hdesc

/-- **Chains over the whole descend** along a node extension. -/
theorem exists_descended_curveFibre_nodeExtension (x : (curveFibre X (hopfGroup k H) ρ).obj)
    (hx : IsReduced x.1.algebra) :
    ∃ v : (curveFibre X (hopfGroup k H) ρ).obj, Nonempty (v ⟶ x) ∧
      Algebra.FiniteType k v.1.algebra ∧ IsReduced v.1.algebra :=
  exists_descended_curveFibre_of_modifications hG hN.inputs_eq_empty hN.start_le
    (fun _ y y' e _ h => existsUnique_hom_of_isPush_stepModification hA _ _ y y' e h) hsurj hdesc
    x hx

end LanglandsTheory.Hecke

end

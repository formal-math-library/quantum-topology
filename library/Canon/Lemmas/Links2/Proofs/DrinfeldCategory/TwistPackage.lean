/-
Twist packages of quantised enveloping algebras and the official twist equivalences.
-/
import Canon.Lemmas.DrinfeldCategory.ComponentTwistPackage
import Canon.Lemmas.Quantization.TwistAxioms
import Canon.Published2.DrinfeldCategory.TwistEquivalence

/-!
# Twist packages

`QuantumGroup.UhComp.ofSeries.IsTwistPackage` is about the quantised enveloping algebra with a
parameter for each component of the Dynkin diagram.  It asks that the series which the twist sends
to `1` be an associator of the Lie algebra; the official
`Published2.DrinfeldCategory.IsTwistEquivalence` has this series as an input and asks nothing of it.

## Main results

* `Published2.Links.DrinfeldCategory.isTwistPackage_iff`: a twist package is a twist equivalence
  with Drinfeld's quasi-Hopf algebra of some associator.
-/

open PowerSeries TensorProduct QuantumGroup

namespace Published2.Links.DrinfeldCategory

open Published2.DrinfeldCategory

/-- **Twist packages.**  An isomorphism `ψ` and a series `F` are a twist package for `(g, τ)`
exactly when they are officially a twist equivalence for some associator `Φ` of `(g, τ)`. -/
theorem isTwistPackage_iff {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
    {t : C.Component → k⟦X⟧} {g : Type*} [LieRing g] [LieAlgebra k g] {τ : g ⊗[k] g}
    {R : Hadic.completedTensor k (UhComp.ofSeries k C t) (UhComp.ofSeries k C t)}
    {F : ((⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)⟦X⟧)ˣ}
    {ψ : UhComp.ofSeries k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)} :
    UhComp.ofSeries.IsTwistPackage k C t g τ R F ψ ↔
      ∃ Φ, LieAlgebra.IsAlgAssociator k g τ Φ ∧ IsTwistEquivalence (UhComp.ofSeries.comul k C t)
        (UhComp.ofSeries.counit k C t) R τ Φ ψ F := by
  constructor
  · intro h
    exact ⟨_, h.assoc, h.coeff_zero, h.counit_twist, h.counit, h.comul, h.rMatrix,
      UniversalEnvelopingAlgebra.twistedAssociator_inv_twistAssociator F⟩
  · rintro ⟨Φ, hΦ, h⟩
    refine ⟨h.coeff_zero, h.counit_twist, ?_, h.comul, h.rMatrix, h.counit⟩
    rwa [UniversalEnvelopingAlgebra.twistAssociator_eq_of_twistedAssociator_inv F h.associator]

end Published2.Links.DrinfeldCategory

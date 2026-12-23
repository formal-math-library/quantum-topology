import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Proofs.SliceParams
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ChainBase
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.Forget
import Canon.Lemmas.LanglandsTheory.Translations.StepOperation

/-!
# Chains of steps over a point of their whole

For a chain of the whole of `p + 1` steps, the prestack of chains of the steps with a morphism from
it to their whole: the slice of the transport of chains along the convolution, over the points of
the algebra of the chain.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main definitions

* `LanglandsTheory.Translations.stepSlice p v`: the prestack.
* `LanglandsTheory.Translations.stepSliceParams p v`: its map to the points of the algebra.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  DerivedGeometry InfinityCat
open LanglandsTheory.Hecke

namespace LanglandsTheory.Translations

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (p : ℕ) (v : ChainFibre k H X (outputPart (stepsOperation p)))

/-- **The chains of steps over `v`.** -/
abbrev stepSlice : ClassicalPrestack k :=
  sliceTotal (V := operationFibre (chainBase k H X) chainBase_exists_lift
      chainBase_existsUnique_factor (outputPart (stepsOperation p)))
    (operationTransport (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
      (toOutputPart (stepsOperation p))) v

/-- Their map to the points of the algebra of `v`. -/
abbrev stepSliceParams :
    (stepSlice p v).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor (coyoneda.obj (Opposite.op v.1.algebra))).toBasedCategory :=
  sliceParams (chainBase k H X) chainBase_exists_lift chainBase_existsUnique_factor
    (toOutputPart (stepsOperation p)) v

end LanglandsTheory.Translations

end

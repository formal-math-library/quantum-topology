import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.ModulePushes

/-!
# Sheaves on chains of all outputs and on chains on the curve

Over an operation with the module as output the chains of all outputs are those on the curve with
roots, so pullback to the latter is bijective on maps of sheaves.

## Main results

* `LanglandsTheory.bijective_map_sheafPullback_curveInclusion`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open DerivedGeometry.Prestack (sheafPullback qcohHo)

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)
  (ρ : ModuleOperation.{u + 1})

/-- **Pullback to the chains on the curve is bijective on maps of sheaves.** -/
theorem bijective_map_sheafPullback_curveInclusion
    (M N : qcohHo.obj (op (operationFibre (HeckeChain.toBase χ hχ) hlift hfac
      (ModuleOperation.toOperation.obj ρ)).deRham)) :
    Function.Bijective ((sheafPullback
      (ClassicalPrestack.deRhamMap (Hecke.curveInclusion χ hχ hlift hfac ρ))).map : (M ⟶ N) → _) := by
  have := quasicategory_dgAlgebra k
  have : InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have h : Prestack.IsPointwiseEquivalence
      (ClassicalPrestack.deRhamMap (Hecke.curveInclusion χ hχ hlift hfac ρ)) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => Hecke.isEquivalence_fiber_curveInclusion χ hχ hlift hfac ρ R
  have := h.isEquivalence_qcohHo_map
  exact ⟨fun _ _ e => (qcohHo.map _).toFunctor.map_injective e,
    fun g => (qcohHo.map _).toFunctor.map_surjective g⟩

end LanglandsTheory

end

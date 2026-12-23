import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.SegalLocal.GluedRoots

/-!
# Chains over fields have roots

Over a field the relative determinant of each run is a trivial line.  So the tensor powers of the
trivial line are roots of all runs of a chain, whatever its operation, when composing relative
determinants is symmetric.

## Main results

* `LanglandsTheory.UnitAssociative.exists_rootedChainPoint_of_field`
* `LanglandsTheory.UnitAssociative.exists_rootedChainPoint_of_ordered`: successive steps.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsStatement.FactorisationOperation LanglandsSpectral
open SatakeTheory.Factorisation (IsRootProduct tensorOver mulTensor isRootProduct_mulTensor)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **A chain over a field has roots**, when composing the relative determinants of two runs
does not depend on their order where neither is before the other. -/
theorem exists_rootedChainPoint_of_field (C : ChainPoint.{u, w} X (hopfGroup k H))
    (hC : IsField C.algebra)
    (hswap : ∀ {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
      (h' : RootSet.IsSplit D₂ D₁ D₃) {a₁ a₂ a₃},
      C.IsRunComposite h a₁ a₂ a₃ → C.IsRunComposite h' a₂ a₁ a₃) :
    ∃ B : RootedChainPoint.{u, w} k H X, B.chain = C := by
  let _ : Field C.algebra := hC.toField
  let L : Fin C.operation.src.index.card → Type u := fun _ => C.algebra
  have hinv := invertible_runDet_chainPoint hH C
  have hN : ∀ D : RootSet C.operation,
      Module.Invertible C.algebra (tensorOver C.algebra L D.carrier) :=
    invertible_tensorOver_run L fun _ _ => inferInstanceAs (Module.Invertible C.algebra C.algebra)
  have hs₀ : ∀ D : RootSet C.operation, D.carrier.Subsingleton →
      ∃ s : tensorOver C.algebra L D.carrier ⊗[C.algebra] tensorOver C.algebra L D.carrier
        →ₗ[C.algebra] C.RunDet D, Function.Surjective s := fun D _ => by
    have := hinv D
    have := hN D
    obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
      (inferInstance : Module.Free C.algebra (C.RunDet D))
    obtain ⟨e'⟩ := Module.Invertible.free_iff_linearEquiv.1
      (inferInstance : Module.Free C.algebra (tensorOver C.algebra L D.carrier ⊗[C.algebra]
        tensorOver C.algebra L D.carrier))
    exact ⟨(e'.trans e.symm).toLinearMap, (e'.trans e.symm).surjective⟩
  choose s₀ hs₀ using hs₀
  choose c hcb hc using fun {D₁ D₂ D₃ : RootSet C.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH C h
  have hν : IsRootProduct (M := fun D => C.RunDet D) fun h => c h :=
    ⟨fun h₁₂ h h₂₃ h' x y z => (hc h' _ _ _).1
        (RunMul.isRunComposite_assoc hH C h₁₂ h h₂₃ h' ((hc h₁₂ _ _ _).2 rfl) ((hc h _ _ _).2 rfl)
          ((hc h₂₃ _ _ _).2 rfl)),
      fun h h' x y => ((hc h' _ _ _).1 (hswap h h' ((hc h _ _ _).2 rfl))).symm⟩
  let N : RootSet C.operation → ModuleCat.{u} C.algebra := fun D =>
    ModuleCat.of C.algebra (tensorOver C.algebra L D.carrier)
  let μ : ∀ {D₁ D₂ D₃ : RootSet C.operation}, RootSet.IsSplit D₁ D₂ D₃ →
      N D₁ ⊗[C.algebra] N D₂ →ₗ[C.algebra] N D₃ := fun h =>
    (mulTensor (R := C.algebra) L h.union_eq h.disjoint).toLinearMap
  have hμ : IsRootProduct (M := fun D => N D) @μ := isRootProduct_mulTensor L
  have hμb : ∀ {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃),
      Function.Bijective (μ h) := fun h => (mulTensor L h.union_eq h.disjoint).bijective
  have : ∀ D, Module.Invertible C.algebra (N D) := hN
  obtain ⟨s, -, hsb, hsμ⟩ := exists_runSquares hμ hμb hν (fun h => (hcb h).2) s₀ hs₀
  exact ⟨{ chain := C
           root := N
           invertible := hN
           square := s
           square_bijective := hsb
           mul := fun h => μ h
           mul_bijective := fun h => hμb h
           square_mul := fun h x₁ y₁ x₂ y₂ => (hc h _ _ _).2 (hsμ h x₁ y₁ x₂ y₂)
           mul_mul := fun h₁₂ h h₂₃ h' => hμ.assoc h₁₂ h h₂₃ h'
           mul_swap := fun h h' => hμ.swap h h' }, rfl⟩

include hH in
/-- **A chain of successive steps over a field has roots**: of two inputs one precedes the other,
so no two runs can be taken in either order. -/
theorem exists_rootedChainPoint_of_ordered (C : ChainPoint.{u, w} X (hopfGroup k H))
    (hC : IsField C.algebra)
    (hord : ∀ a b, a ≠ b → Precedes C.operation a b ∨ Precedes C.operation b a) :
    ∃ B : RootedChainPoint.{u, w} k H X, B.chain = C :=
  exists_rootedChainPoint_of_field hH C hC fun {D₁ D₂ _} h h' => by
    obtain ⟨a, ha⟩ := D₁.nonempty
    obtain ⟨b, hb⟩ := D₂.nonempty
    rcases hord a b fun e => Set.disjoint_left.1 h.disjoint ha (e ▸ hb) with hab | hba
    · exact absurd hab (h'.not_precedes hb ha)
    · exact absurd hba (h.not_precedes ha hb)

end LanglandsTheory.UnitAssociative

end

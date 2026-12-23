import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration

/-!
# Transport of representations along an operation

An object of the family of representations over the source of an operator extends to an edge over
the operator all of whose values on the parts are coCartesian for the family of modules: the value
at the output is the tensor product of the restrictions of the inputs, and that edge is
coCartesian over the operators.

## Main results

* `LanglandsTheory.exists_coCartesian_transport`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite InfinityCat DerivedGeometry
  LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

/-- Along every operator each object of the representation family is transported by an edge whose
values send every edge of parts to a coCartesian edge of modules: pullbacks and tensor products. -/
theorem exists_coCartesian_transport (σ : ComposableArrows FactorisationOperad.{u + 1} 1)
    (x : (representationFamily X W) _⦋0⦌) (hx : (representationFamily.proj X W).app _ x =
      σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor) :
    ∃ e : (representationFamily X W) _⦋1⦌,
      (representationFamily.proj X W).app _ e = σ ∧ (representationFamily X W).δ 1 e = x ∧
      IsCoCartesianEdge (representationFamily.proj X W) e ∧
      ∀ z, IsCoCartesianEdge (moduleFamilyProj k) (e.2.1.app (op ⦋1⦌) z) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have hW := leftFibrations_dgPointsOver X W
  have hO := liftsAlongOutputs_representationPoints X W
  have hpart := hasPartitionExtensions_of_isCoCartesianFamily hm
  obtain ⟨σ₀, s₀, hs₀⟩ := x
  obtain rfl : σ.whiskerLeft (SimplexCategory.δ (1 : Fin 2)).toOrderHom.monotone.functor = σ₀ :=
    hx.symm
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hm.1 hpart σ hs₀
  exact ⟨⟨σ, F, hFp, fun z _ => hFM z⟩, rfl, congrArg (Sigma.mk _) (Subtype.ext hF₀),
    isCoCartesianEdge_of_extends hm.1 (extendsFromSpines_of_leftFibration hW hm.1 hpart)
      (extendsFromEdge_of_coCartesian hW hO hm.1 hpart (e := ⟨σ, F, hFp, fun z _ => hFM z⟩) hFM),
    hFM⟩

end LanglandsTheory

end

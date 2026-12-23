/-
The locally finite part in the algebra of quantum differential operators, twice.
-/
import Canon.Lemmas.FurtherTheory.EllipticDouble.MomentMap
import Canon.Lemmas.FurtherNotions.QuantumDModule.CompletionDouble
import Canon.Lemmas.FurtherNotions.QuantumDModule.FusionAlgebra
import Canon.Lemmas.QuantumGroup.QuantumDModule.MomentFusion

/-!
# The copy of `U'` in `D_q(U)` and the quantum moment map

Let Rosso's map be a linear bijection `e` from `O` onto a subalgebra `U'` of `U`.  The images under
`e` of the canonical matrices are a fusion family (`isFusionFamily_rossoMap`), and so every fusion
family over `D_q(U)` is an algebra map `U' → D_q(U)`.  The matrices `B_W` give a copy of `U'`
(`exists_copy`), and the moment matrices a quantum moment map (`exists_isQuantumMomentMap`).
-/

open TensorProduct Coalgebra Hopf Hopf.RibbonCompletion Hopf.RibbonCompletion.EllipticDouble
open FurtherNotions.QuantumDModule

universe u v

noncomputable section

namespace FurtherTheory.EllipticAction

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  (hU : 𝓡.HasEnoughModules) {U' : Subalgebra k U} {e : 𝓡.coefficientSpace ≃ₗ[k] U'}
  (he : 𝓡.IsRossoMap (U'.val.toLinearMap ∘ₗ e.toLinearMap))

include hU he

/-- The matrices `(ρ_W ⊗ id)(R₂₁ R)` are a fusion family over `U'`. -/
theorem isFusionFamily_rossoMap :
    𝓡.IsFusionFamily fun W hW => e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW) := by
  refine isFusionFamily_of_injective (φ := (ofAlgebra 𝓡).comp U'.val)
    ((ofAlgebra_injective 𝓡 hU).comp Subtype.val_injective) ?_
  have h : (fun (W : Hopf.FDRep k U) (hW : 𝓡.category W) =>
      Algebra.TensorProduct.map (AlgHom.id k _) ((ofAlgebra 𝓡).comp U'.val)
        (e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW))) = monodromyMatrix 𝓡 :=
    funext₂ fun W hW => by
      rw [map_id_eq_lTensor, ← ofAlgebra_lTensor W hW he, LinearMap.lTensor_comp_apply,
        AlgHom.comp_toLinearMap, LinearMap.lTensor_comp_apply]
  exact h ▸ isFusionFamily_monodromyMatrix 𝓡

/-- **`D_q(U)` contains a copy of `U'`**, with the entries of the matrices `B_W`. -/
theorem exists_copy : ∃ copy : U' →ₐ[k] 𝓡.EllipticDouble, Function.Injective copy ∧ ∀ W hW,
    (copy.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) = matB 𝓡 W hW := by
  obtain ⟨f, hf⟩ := exists_algHom_of_isFusionFamily e (isFusionFamily_rossoMap hU he)
    (isFusionFamily_matB 𝓡)
  refine ⟨f, (injective_iff_map_eq_zero f).2 fun y hy => ?_, hf⟩
  obtain ⟨c, rfl⟩ := e.surjective y
  exact Subtype.ext (eq_zero_of_matB he hU hf hy)

/-- **The quantum moment map `U' → D_q(U)`** of the moment matrices. -/
theorem exists_isQuantumMomentMap {δ : Bialgebra.ComoduleAlgebra k U U'}
    {ad : Bialgebra.ModuleAlgebra k U U'}
    (hδ : ∀ y : U', U'.val.toLinearMap.lTensor U (δ.coact y) = comul (y : U))
    (had : ∀ (x : U) (y : U'), (ad.act x y : U) = HopfAlgebra.adjointAction (k := k) x (y : U)) :
    ∃ μ : U' →ₐ[k] 𝓡.EllipticDouble, IsQuantumMomentMap δ ad 𝓡.EllipticDouble.2.1 μ ∧
      ∀ f : U' →ₐ[k] 𝓡.EllipticDouble, f = μ ↔ ∀ W hW,
        (f.toLinearMap ∘ₗ e.toLinearMap).lTensor _ (𝓡.canonicalElement W hW) =
          𝓡.momentMatrix W hW (matA 𝓡 W hW) (matB 𝓡 W hW) := by
  obtain ⟨μ, hμ⟩ := exists_algHom_of_isFusionFamily e (isFusionFamily_rossoMap hU he)
    (isFusionFamily_momentMatrix (isFusionFamily_matA 𝓡) (isFusionFamily_matB 𝓡)
      fun V W hV hW => cross_matB_matA 𝓡 V W hV hW)
  refine ⟨μ, isQuantumMomentMap_of_matrix hδ had hU fun y => ?_, fun f =>
    ⟨fun h => h ▸ hμ, fun h => algHom_eq_of_lTensor e fun W hW => (h W hW).trans (hμ W hW).symm⟩⟩
  obtain ⟨c, rfl⟩ := e.surjective y
  obtain ⟨W, hW, ω, rfl⟩ := exists_coefficient c
  refine ⟨W, hW, ω, e.toLinearMap.lTensor _ (𝓡.canonicalElement W hW),
    (lid_rTensor_canonicalElement 𝓡 e.toLinearMap W hW ω).symm, fun V hV => ?_, ?_⟩
  · rw [← LinearMap.lTensor_comp_apply]
    exact he W V hW hV
  · rw [← LinearMap.lTensor_comp_apply]
    exact hμ W hW

end FurtherTheory.EllipticAction

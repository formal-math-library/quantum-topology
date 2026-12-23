import Canon.Lemmas.LanglandsSpectral.LS.BetaClasses
import Canon.Lemmas.LanglandsSpectral.LS.Bridge.ShiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.DeformationSquares
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluedBoundaryClass
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.BoundaryClasses
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Proofs.SuspendedTensors

/-!
# Classes of deformations of a glued point

Let the points of a prestack be glued from two parts over a third, the two parts having connected
deformations over suspended vector spaces.  Then the deformations of a point over `K ⊕ Kᵐ[1]`
have classes in the cokernel of the two maps of deformations over vector spaces of the parts, and
a deformation glued from the one of a class over the third part has that class.

## Main results

* `LanglandsSpectral.exists_shiftClass_of_gluing`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack TensorProduct
open SSet (overFibreMap mapπ₀ leftFibrations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k}
  {Y X U W : Prestack k} {σ : Y.points _⦋0⦌} {σX : X.points _⦋0⦌} {σU : U.points _⦋0⦌}
  {σW : W.points _⦋0⦌} {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj}
  {g : U.obj ⟶ W.obj} {M₁ M₂ M : ModuleCat.{u} K} {σ₁ : M₁ ⟶ M} {σ₂ : M₂ ⟶ M}
  {Q : Type u} [AddCommGroup Q] [Module K Q]

/-- **Classes of the deformations of a glued point**: they lie in the cokernel of the maps of the
parts, and a deformation glued from a class over the third part has that class. -/
theorem exists_shiftClass_of_gluing (h : a ≫ f = c ≫ g)
    (hlift : ∀ s, HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift a c h) s))
    (ha : a.left.app _ σ = σX) (hc : c.left.app _ σ = σU) (hf : f.left.app _ σX = σW)
    (hg : g.left.app _ σU = σW) (hσ : Y.proj.app _ σ = pointVertex K)
    (hX : IsLocalOverModules (deformationsOver K X σX))
    (hU : IsLocalOverModules (deformationsOver K U σU))
    (hW : IsLocalOverModules (deformationsOver K W σW))
    (hX₁ : ∀ V, Subsingleton
      (π₀ (objectFibre (deformationsOver K X σX) ((suspendedModules K).obj V))))
    (hU₁ : ∀ V, Subsingleton
      (π₀ (objectFibre (deformationsOver K U σU) ((suspendedModules K).obj V))))
    {φ₁ : ∀ V : ModuleCat.{u} K,
      M₁ ⊗[K] V ≃ π₀ (objectFibre (deformationsOver K X σX) ((constModules K).obj V))}
    {φ₂ : ∀ V : ModuleCat.{u} K,
      M₂ ⊗[K] V ≃ π₀ (objectFibre (deformationsOver K U σU) ((constModules K).obj V))}
    {φ : ∀ V : ModuleCat.{u} K,
      M ⊗[K] V ≃ π₀ (objectFibre (deformationsOver K W σW) ((constModules K).obj V))}
    (hφ : IsTensorComponents (constModules K) M φ)
    (hσ₁ : IsTensorComponentsMap (deformationsMap f hf) σ₁ φ₁ φ)
    (hσ₂ : IsTensorComponentsMap (deformationsMap g hg) σ₂ φ₂ φ)
    (eQ : (M ⧸ LinearMap.range (σ₁.hom.coprod σ₂.hom)) ≃ₗ[K] Q) :
    ∃ cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → Q ⊗[K] (Fin m → K), IsShiftClass cls ∧
      ∀ (m : ℕ) (d : ShiftDeformation K (Fin m → K) σ)
        {x : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
          ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin m → K)))))).obj
            overlapCorner).obj (op apexShape))}
        {z : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
          ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin m → K)))))).obj
            gluedCorner).obj (op endShape))}
        (_ : IsGluedFrom (deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
          ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin m → K)))))) x z)
        {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
        (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
          ((constModules K).obj (ModuleCat.of K (Fin m → K))))).app _ va =
            objectVertex ((constModules K).obj (ModuleCat.of K (Fin m → K))))
        (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
          ((constModules K).obj (ModuleCat.of K (Fin m → K))))).app _ ve =
            objectVertex ((deloopingFunctor K).obj
              ((constModules K).obj (ModuleCat.of K (Fin m → K)))))
        (t : M ⊗[K] ↥(ModuleCat.of K (Fin m → K))),
        (componentsFunctor (leftFibrations_deformationsOver hσ)).map
            ((deloopedConstIso K).hom.app (ModuleCat.of K (Fin m → K)))
            (mapπ₀ (mapOver.evalTo (deformationsOver K Y σ).hom hve) z) = bridgeComponent hσ d →
        mapπ₀ (mapOver.evalTo (deformationsOver K W σW).hom hva) x =
            φ (ModuleCat.of K (Fin m → K)) t →
        cls m d = (eQ.toLinearMap ∘ₗ
          (LinearMap.range (σ₁.hom.coprod σ₂.hom)).mkQ).rTensor (Fin m → K) t := by
  obtain ⟨s⟩ := exists_deformationsSection hσ
  have hD := leftFibrations_deformationsOver hσ
  have hsq (V : ModuleCat.{u} K) := isHomotopyPullback_overFibreMap_deformationsMap h hlift ha hc
    hf hg hσ ((suspendedModules K).obj V)
  have hs := section_comp_deformationsMap h ha hc hf hg s
  obtain ⟨e, he, hkey⟩ := exists_tensorComponents_of_connected
    (deformationsMap_square h ha hc hf hg) hsq hD hX.leftFibration hU.leftFibration
    hW.leftFibration (s := s) rfl rfl rfl hs hX₁ hU₁
    (φ := suspendedLoopComponents hW φ _) (φ₁ := suspendedLoopComponents hX φ₁ _)
    (φ₂ := suspendedLoopComponents hU φ₂ _)
    (isTensorComponents_suspendedLoopComponents hW φ hφ _)
    (isTensorComponentsMap_suspendedLoopComponents hX φ₁ hW _ hσ₁ _ _ rfl)
    (isTensorComponentsMap_suspendedLoopComponents hU φ₂ hW _ hσ₂ _ _ hs)
  let e' (V : ModuleCat.{u} K) : Q ⊗[K] V ≃
      π₀ (objectFibre (deformationsOver K Y σ) ((suspendedModules K).obj V)) :=
    (eQ.symm.rTensor V).toEquiv.trans (e V)
  have he' : IsTensorComponents (suspendedModules K) (ModuleCat.of K Q) e' :=
    fun V V' r t x x' hx hxx' => (he V V' r _ x x' hx hxx').trans (congrArg (e V')
      (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ eQ.symm.toLinearMap r.hom).trans
        (LinearMap.rTensor_comp_lTensor _ eQ.symm.toLinearMap r.hom).symm) t))
  refine ⟨fun m d => (e' _).symm (bridgeComponent hσ d),
    isShiftClass_componentClasses (Q := ModuleCat.of K Q) hD he'
      (br := fun m d => bridgeComponent hσ d) (fun hr => (bridgeComponent_eq_iff hσ).2 hr)
      (fun {_ _} ψ {_ _} hp => componentsFunctor_map_bridgeComponent hσ hD ψ hp)
      (surjective_bridgeComponent hσ) (fun hdd => (bridgeComponent_eq_iff hσ).1 hdd), ?_⟩
  intro m d x z hz va ve hva hve t hd ht
  let V := ModuleCat.of K (Fin m → K)
  refine (e' _).symm_apply_eq.2 ?_
  have hin := (isWeakEquivalence_lift_of_gluing (hsq V) hX.leftFibration hU.leftFibration
    hW.leftFibration (deformationsMap_square h ha hc hf hg)).bijective_mapπ₀.1
  have he'' : e' V ((eQ.toLinearMap ∘ₗ
      (LinearMap.range (σ₁.hom.coprod σ₂.hom)).mkQ).rTensor V t) =
        e V ((LinearMap.range (σ₁.hom.coprod σ₂.hom)).mkQ.rTensor V t) :=
    congrArg (e V) ((LinearMap.rTensor_comp_apply (R := K) V _ _ t).symm.trans (by
      rw [← LinearMap.comp_assoc, eQ.symm_comp, LinearMap.id_comp]))
  refine (hd.symm.trans (hin ?_)).trans he''.symm
  refine (lift_eq_gluingBoundary_of_isGluedFrom (deformationsMap_square h ha hc hf hg) hD hX hU hW
    rfl hs V hz hva hve).trans (((hkey V t).trans ?_).symm)
  exact congrArg (mapπ₀ _) (congrArg ((suspensionComponentsIso hW _).hom.app V) ht.symm)

end LanglandsSpectral

end

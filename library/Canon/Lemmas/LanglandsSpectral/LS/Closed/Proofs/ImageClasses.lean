import Canon.Lemmas.LanglandsSpectral.LS.BetaPairing
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.GluingOverAlgebra
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.ImageTransport

/-!
# Classes of images of glued deformations

Let two glued prestacks over a field have classes of deformations that are those of the forms
they are glued from, and let the classes on the overlaps be joined, along a path between the
points, by squares over a map `jR` that is `j` on classes.  Then the class of an image along the
path is the image by `j` of the class.

## Main results

* `LanglandsSpectral.cls_eq_rTensor_of_isImage`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open SSet (edgeClass mapπ₀ overFibreMap)
open scoped TensorProduct

noncomputable section

namespace LanglandsSpectral

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [Field k] [CharZero k] {K : CommAlgCat.{u} k}
  {Y X U W Y' X' U' W' : Prestack k} {σY : Y.points _⦋0⦌} {σX : X.points _⦋0⦌}
  {σU : U.points _⦋0⦌} {σW : W.points _⦋0⦌} {σY' : Y'.points _⦋0⦌} {σX' : X'.points _⦋0⦌}
  {σU' : U'.points _⦋0⦌} {σW' : W'.points _⦋0⦌}
  {a : Y.obj ⟶ X.obj} {c : Y.obj ⟶ U.obj} {f : X.obj ⟶ W.obj} {g : U.obj ⟶ W.obj}
  {a' : Y'.obj ⟶ X'.obj} {c' : Y'.obj ⟶ U'.obj} {f' : X'.obj ⟶ W'.obj} {g' : U'.obj ⟶ W'.obj}
  {F : Y' ⟶ Y} {φX : X'.obj ⟶ X.obj} {φU : U'.obj ⟶ U.obj} {φW : W'.obj ⟶ W.obj}
  {Q Q' M M' Ω Ω' : Type u} [AddCommGroup Q] [Module K Q] [AddCommGroup Q'] [Module K Q']
  [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] [AddCommGroup Ω] [Module K Ω]
  [AddCommGroup Ω'] [Module K Ω']

/-- **The class of an image along a path is the image of the class.** -/
theorem cls_eq_rTensor_of_isImage (h : a ≫ f = c ≫ g) (ha : a.left.app _ σY = σX)
    (hc : c.left.app _ σY = σU) (hf : f.left.app _ σX = σW) (hg : g.left.app _ σU = σW)
    (hσ : Y.proj.app _ σY = constantVertex K) (h' : a' ≫ f' = c' ≫ g')
    (hlift' : ∀ s, HigherCat.IsWeakEquivalence
      (overFibreMap (pathFibreProduct.lift a' c' h') s))
    (ha' : a'.left.app _ σY' = σX') (hc' : c'.left.app _ σY' = σU') (hf' : f'.left.app _ σX' = σW')
    (hg' : g'.left.app _ σU' = σW') (hσ' : Y'.proj.app _ σY' = constantVertex K)
    (hl : a' ≫ φX = F.hom ≫ a) (hr : c' ≫ φU = F.hom ≫ c) (hl' : f' ≫ φW = φX ≫ f)
    (hr' : g' ≫ φW = φU ≫ g) (ε : Edge ((Hom.points F).app _ σY') σY)
    (hε : Y.proj.app _ ε.edge = (animatedAlgebras k).σ 0 (pointVertex K))
    {cls : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σY → Q ⊗[K] (Fin m → K)}
    {cls' : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σY' → Q' ⊗[K] (Fin m → K)}
    (hcls' : IsShiftClass cls') {q : Ω →ₗ[K] Q} {q' : Ω' →ₗ[K] Q'} (hq' : Function.Surjective q')
    {p : Ω →ₗ[K] M} {p' : Ω' →ₗ[K] M'}
    {φ : M ⊗[K] (Fin 1 → K) → π₀ (objectFibre (deformationsOver K W σW)
      ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))}
    {φ' : M' ⊗[K] (Fin 1 → K) → π₀ (objectFibre (deformationsOver K W' σW')
      ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))}
    (hspec : ∀ (d : ShiftDeformation K (Fin 1 → K) σY)
      {y : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))).obj
          overlapCorner).obj (op apexShape))}
      {z : π₀ (((deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))).obj
          gluedCorner).obj (op endShape))}
      (_ : IsGluedFrom (deformationsSquare K h ha hc hf hg ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))) y z)
      {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
      (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
        ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))).app _ va =
          objectVertex ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))
      (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
        ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))).app _ ve =
          objectVertex ((deloopingFunctor K).obj
            ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))
      (x : Ω) (v : Fin 1 → K),
      (componentsFunctor (leftFibrations_deformationsOver hσ)).map
          ((deloopedConstIso K).hom.app (ModuleCat.of K (Fin 1 → K)))
          (mapπ₀ (mapOver.evalTo (deformationsOver K Y σY).hom hve) z) = bridgeComponent hσ d →
      mapπ₀ (mapOver.evalTo (deformationsOver K W σW).hom hva) y = φ (p x ⊗ₜ v) →
      cls 1 d = q x ⊗ₜ v)
    (hspec' : ∀ (d : ShiftDeformation K (Fin 1 → K) σY')
      {y : π₀ (((deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))).obj
          overlapCorner).obj (op apexShape))}
      {z : π₀ (((deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))).obj
          gluedCorner).obj (op endShape))}
      (_ : IsGluedFrom (deformationsSquare K h' ha' hc' hf' hg' ⋙ squareSpaces (moduleDiagram
        ((moduleSquares K).flip.obj ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))) y z)
      {va ve : (Δ[0] : SSet.{u + 1}) _⦋0⦌}
      (hva : (apexShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
        ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))).app _ va =
          objectVertex ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))
      (hve : (endShape.{u}.hom ≫ moduleDiagram ((moduleSquares K).flip.obj
        ((constModules K).obj (ModuleCat.of K (Fin 1 → K))))).app _ ve =
          objectVertex ((deloopingFunctor K).obj
            ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))))
      (x : Ω') (v : Fin 1 → K),
      (componentsFunctor (leftFibrations_deformationsOver hσ')).map
          ((deloopedConstIso K).hom.app (ModuleCat.of K (Fin 1 → K)))
          (mapπ₀ (mapOver.evalTo (deformationsOver K Y' σY').hom hve) z) = bridgeComponent hσ' d →
      mapπ₀ (mapOver.evalTo (deformationsOver K W' σW').hom hva) y = φ' (p' x ⊗ₜ v) →
      cls' 1 d = q' x ⊗ₜ v)
    {j : Q' →ₗ[K] Q} {jR : M' →ₗ[K] M} (hj : ∀ x', ∃ x, j (q' x') = q x ∧ jR (p' x') = p x)
    (hsq : ∀ c₀ : M' ⊗[K] (Fin 1 → K),
      ∃ (w' : (moduleFibre (deformationsOver K W' σW')
          ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))) _⦋0⦌)
        (w : (moduleFibre (deformationsOver K W σW)
          ((constModules K).obj (ModuleCat.of K (Fin 1 → K)))) _⦋0⦌)
        (H : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ W.points),
        φ' c₀ = π₀.mk w' ∧ φ (jR.rTensor (Fin 1 → K) c₀) = π₀.mk w ∧
          H ≫ W.proj =
            fst _ _ ≫ augmentationPath ((constModules K).obj (ModuleCat.of K (Fin 1 → K))) ∧
          ι₀ ≫ H = deformationPath w' ≫ φW.left ∧ ι₁ ≫ H = deformationPath w ∧
          lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 Δ[1]) ≫ H =
            SSet.yonedaEquiv.symm ε.edge ≫ (a ≫ f).left)
    {d' : ShiftDeformation K (Fin 1 → K) σY'} {d : ShiftDeformation K (Fin 1 → K) σY}
    (hd : d'.IsImage F (edgeClass ε) d) :
    cls 1 d = j.rTensor (Fin 1 → K) (cls' 1 d') := by
  let e₁ : Fin 1 → K := fun _ => 1
  have hrank : ∀ t : Q' ⊗[K] (Fin 1 → K), ∃ x', t = q' x' ⊗ₜ[K] e₁ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, TensorProduct.zero_tmul]⟩
    | tmul t v =>
      obtain ⟨x', rfl⟩ := hq' t
      refine ⟨v 0 • x', ?_⟩
      rw [map_smul, TensorProduct.smul_tmul]
      exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; simp [e₁])
    | add t t' ht ht' =>
      obtain ⟨x, rfl⟩ := ht
      obtain ⟨x', rfl⟩ := ht'
      exact ⟨x + x', by rw [map_add, TensorProduct.add_tmul]⟩
  let vt : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hva := shapeVertex_moduleDiagram (j := WithInitial.star) rfl
    (constantSquare K (Fin 1 → K)) vt
  have hve := shapeVertex_moduleDiagram (j := WithInitial.of WalkingCospan.one)
    (ComposableArrows.ext₀ rfl : cospanShape.{u}.app (op ⦋0⦌)
      (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) = _)
    (constantSquare K (Fin 1 → K)) vt
  obtain ⟨x', hx'⟩ := hrank (cls' 1 d')
  obtain ⟨x, hjx, hRx⟩ := hj x'
  obtain ⟨w', w, H, hw', hw, hH, h₀, h₁, hend⟩ := hsq (p' x' ⊗ₜ[K] e₁)
  obtain ⟨y', hy'⟩ := (bijective_evalTo_vertex (Y := W') (σ := σW') hva).2 (π₀.mk w')
  obtain ⟨z', hz'⟩ := exists_isGluedFrom_deformationsSquare h' hlift' ha' hc' hf' hg' hσ'
    ((constModules K).obj (ModuleCat.of K (Fin 1 → K))) y'
  obtain ⟨d₀, hd₀⟩ := surjective_bridgeComponent hσ'
    ((componentsFunctor (leftFibrations_deformationsOver hσ')).map
      ((deloopedConstIso K).hom.app (ModuleCat.of K (Fin 1 → K)))
      (mapπ₀ (mapOver.evalTo (deformationsOver K Y' σY').hom hve) z'))
  have hrel : d₀.Rel d' := hcls'.rel_of_apply_eq
    ((hspec' d₀ hz' hva hve x' e₁ hd₀.symm (hy'.trans hw'.symm)).trans hx'.symm)
  have hd' := hd₀.symm.trans ((bridgeComponent_eq_iff hσ').2 hrel)
  obtain ⟨y, z, hglued, hy, hz⟩ := exists_isGluedFrom_isImage h ha hc hf hg hσ h' ha' hc' hf' hg'
    hσ' hl hr hl' hr' ε hε hd hz' hva hve hd' hy' H hH h₀ h₁ hend
  rw [hx', LinearMap.rTensor_tmul, hjx]
  refine hspec d hglued hva hve x e₁ hz (hy.trans (hw.symm.trans (congrArg φ ?_)))
  rw [LinearMap.rTensor_tmul, hRx]

end LanglandsSpectral

end

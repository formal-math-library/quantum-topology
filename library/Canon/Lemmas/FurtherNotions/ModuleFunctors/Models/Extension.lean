import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.LinearTransform.Evaluation
import Canon.Lemmas.FurtherNotions.ModuleFunctors.ArrowStarts
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Absorbed
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Descent

/-!
# Functors of modules from functors of their restrictions

Let `N` and `T` be modules over a symmetric monoidal infinity-category.  A family of functors from
the restriction of `N` along the cut functor to `T` that lies over the marked sets and over the
algebra and keeps coCartesian edges extends to such a family on `N`, and the extension is unique up
to equivalence.

## Main results

* `FurtherNotions.exists_moduleExtension`
* `FurtherNotions.areNaturallyEquivalentOver_of_restriction`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory
open CobordismGeneral.FirstVertex MonoidalClosed Limits

noncomputable section

namespace FurtherNotions

section Pairs

variable (N X : SSet.{u})

/-- A chain of simplices of a product, as a chain of simplices of the first factor and a simplex of
the second one. -/
def elementsPair : nerve (N ⊗ X : SSet.{u}).Elements ⟶ nerve N.Elements ⊗ X :=
  lift (elementsMap (fst N X)) (firstVertex (N ⊗ X) ≫ snd N X)

/-- The first vertices of a chain of simplices of a product. -/
theorem elementsPair_firstVertex :
    elementsPair N X ≫ firstVertex N ▷ X = firstVertex (N ⊗ X) := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, elementsPair, lift_fst_assoc, firstVertex_naturality]
  · rw [Category.assoc, whiskerRight_snd, elementsPair, lift_snd]

variable {N}

/-- Chains of simplices of products and maps of the first factor. -/
theorem elementsMap_elementsPair {M : SSet.{u}} (f : M ⟶ N) :
    elementsMap (f ▷ X) ≫ elementsPair N X = elementsPair M X ≫ elementsMap f ▷ X := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, elementsPair, elementsPair, lift_fst,
      lift_fst_assoc, ← elementsMap_comp, ← elementsMap_comp, whiskerRight_fst]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd, elementsPair, elementsPair, lift_snd,
      lift_snd, ← Category.assoc, firstVertex_naturality, Category.assoc, whiskerRight_snd]

end Pairs

/-- Every simplex is formed by the first vertices of a chain of simplices. -/
theorem exists_firstVertex_eq {Y : SSet.{u}} {m : ℕ} (z : Y _⦋m⦌) :
    ∃ e, (firstVertex Y).app _ e = z := by
  refine ⟨SSet.yonedaEquiv (sectionMap m ≫ elementsMap (SSet.yonedaEquiv.symm z)), ?_⟩
  rw [← SSet.yonedaEquiv_comp, Category.assoc, firstVertex_naturality,
    reassoc_of% sectionMap_firstVertex, Equiv.apply_symm_apply]

section Extension

variable {V N T X : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V} (hN : IsCommutativeModule q sN rN)
  (hT : IsCommutativeModule q sT rT) {H : nerve N.Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj N}
  (hH : H ≫ (ihom (Δ[1] : SSet.{u})).map sN = elementsMap sN ≫ absorptionArrows)
  (h₀ : H ≫ arrowEnd N 0 = firstVertex N) (hc : ∀ x, IsCoCartesianEdge sN (ihomEdge (H.app _ x)))
  {G : commutativeModuleRestriction sN ⊗ X ⟶ T}
  (hGs : G ≫ sT = fst _ _ ≫ pullback.fst sN NMarked.cut ≫ sN)
  (hGr : G ≫ rT = fst _ _ ≫ pullback.fst sN NMarked.cut ≫ rN)

include hN hT hc hGs hGr in
/-- The arrows of a module with the values of a family on what absorption goes to as ends. -/
theorem exists_extensionArrows :
    ∃ σ : nerve (N ⊗ X : SSet.{u}).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj T,
      σ ≫ (ihom (Δ[1] : SSet.{u})).map sT = elementsMap (fst N X ≫ sN) ≫ absorptionArrows ∧
      σ ≫ (ihom (Δ[1] : SSet.{u})).map rT =
        elementsMap (fst N X) ≫ H ≫ (ihom (Δ[1] : SSet.{u})).map rN ∧
      σ ≫ arrowEnd T 1 = elementsPair N X ≫ absorbed hH ▷ X ≫ G ∧
      ∀ x, IsCoCartesianEdge sT (ihomEdge (σ.app _ x)) := by
  have hw : (elementsPair N X ≫ absorbed hH ▷ X) ≫ fst _ _ ≫ pullback.fst sN NMarked.cut =
      elementsMap (fst N X) ≫ H ≫ arrowEnd N 1 := by
    rw [Category.assoc, whiskerRight_fst_assoc, elementsPair, lift_fst_assoc, absorbed_fst]
  obtain ⟨σ, -, hs, hr, hm, hc⟩ := hT.exists_arrows ne_marked_of_absorptionArrows
    (⊥ : (nerve (N ⊗ X : SSet.{u}).Elements).Subcomplex).ι (elementsMap (fst N X ≫ sN))
    (elementsMap (fst N X) ≫ H ≫ (ihom (Δ[1] : SSet.{u})).map rN)
    (elementsPair N X ≫ absorbed hH ▷ X ≫ G) (Subcomplex.isInitialBot.to _)
    (by rw [Category.assoc, Category.assoc, ← Functor.map_comp, hN.comp_eq, Functor.map_comp,
      reassoc_of% hH, elementsMap_comp, Category.assoc])
    (fun x => by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hN.isCoCartesianEdge_map _ (hc _))
    (by rw [Category.assoc, Category.assoc, hGs, reassoc_of% hw, ← map_arrowEnd,
      reassoc_of% hH, elementsMap_comp, Category.assoc])
    (by rw [Category.assoc, Category.assoc, hGr, reassoc_of% hw, ← map_arrowEnd,
      Category.assoc, Category.assoc])
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) fun x => x.2.elim
  exact ⟨σ, hs, hr, hm, hc⟩

variable {σ : nerve (N ⊗ X : SSet.{u}).Elements ⟶ (ihom (Δ[1] : SSet.{u})).obj T}
  (hσs : σ ≫ (ihom (Δ[1] : SSet.{u})).map sT = elementsMap (fst N X ≫ sN) ≫ absorptionArrows)
  (hσr : σ ≫ (ihom (Δ[1] : SSet.{u})).map rT =
    elementsMap (fst N X) ≫ H ≫ (ihom (Δ[1] : SSet.{u})).map rN)
  (hσm : σ ≫ arrowEnd T 1 = elementsPair N X ≫ absorbed hH ▷ X ≫ G)
  (hσc : ∀ x, IsCoCartesianEdge sT (ihomEdge (σ.app _ x)))
  (hGc : ∀ (x : X _⦋0⦌) (e : (commutativeModuleRestriction sN) _⦋1⦌),
    IsCoCartesianEdge (pullback.snd sN NMarked.cut) e →
      IsCoCartesianEdge sT ((lift (𝟙 _) (SSet.const x) ≫ G).app _ e))

include h₀ hσr in
/-- The images in the algebra of the starts of the arrows. -/
theorem extensionStart_algebra : σ ≫ arrowEnd T 0 ≫ rT = firstVertex (N ⊗ X) ≫ fst N X ≫ rN := by
  rw [← map_arrowEnd, reassoc_of% hσr, map_arrowEnd, reassoc_of% h₀,
    reassoc_of% firstVertex_naturality (fst N X)]

include hσs in
/-- The marked sets of the starts of the arrows. -/
theorem extensionStart_base : σ ≫ arrowEnd T 0 ≫ sT = firstVertex (N ⊗ X) ≫ fst N X ≫ sN := by
  rw [← map_arrowEnd, reassoc_of% hσs, absorptionArrows_start, firstVertex_naturality]

include hN hT h₀ hc hσs hσr hσm hσc hGc in
/-- The starts of the arrows keep coCartesian edges in the first variable. -/
theorem isCoCartesianEdge_extensionStart {e : (nerve (N ⊗ X : SSet.{u}).Elements) _⦋1⦌} {x : X _⦋0⦌}
    (he : IsCoCartesianEdge sN ((firstVertex (N ⊗ X)).app _ e).1)
    (hx : ((firstVertex (N ⊗ X)).app _ e).2 = X.σ 0 x) :
    IsCoCartesianEdge sT ((σ ≫ arrowEnd T 0).app _ e) := by
  have key : ∀ {Z : SSet.{u}} (f : nerve (N ⊗ X : SSet.{u}).Elements ⟶ Z),
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ f) = f.app _ e := fun f => by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := hT.isCoCartesianEdge_start ne_marked_of_absorptionArrows
    (SSet.yonedaEquiv.symm e ≫ elementsMap (fst N X ≫ sN)) (SSet.yonedaEquiv.symm e ≫ σ)
    (by rw [Category.assoc, hσs, Category.assoc]) (fun x => hσc _)
    (by
      rw [Category.assoc, extensionStart_algebra h₀ hσr, key]
      exact hN.isCoCartesianEdge_map _ he)
    (by
      have hG := hGc x _ (isCoCartesianEdge_absorbed hH hN.isCoCartesianFibration h₀ hc
        (e := (elementsMap (fst N X)).app _ e) (by
          rw [← NatTrans.comp_app_apply, firstVertex_naturality]
          exact he))
      have hx' : (lift (𝟙 _) (SSet.const x)).app _
          ((absorbed hH).app _ ((elementsMap (fst N X)).app _ e)) =
            (elementsPair N X ≫ absorbed hH ▷ X).app _ e :=
        Prod.ext rfl ((congrArg (fun s : ⦋1⦌ ⟶ ⦋0⦌ => X.map s.op x) (Subsingleton.elim _ _)).trans
          hx.symm)
      rw [NatTrans.comp_app_apply, hx'] at hG
      rw [Category.assoc, hσm, key, ← Category.assoc]
      exact hG)
  rwa [Category.assoc, key] at h

include hT h₀ hc hσs hσr hσm hσc hGs hGr hGc in
/-- Over the restriction the starts of the arrows are the values of the given family. -/
theorem areNaturallyEquivalentOver_extensionStart :
    AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
      (elementsMap (pullback.fst sN NMarked.cut ▷ X) ≫ σ ≫ arrowEnd T 0) (firstVertex _ ≫ G) := by
  have := hT.isIsofibration.2.2.1
  let σ' := elementsPair _ X ≫ valueFamily G (restrictedArrows hH)
  have hs : ∀ {Z : SSet.{u}} {t : T ⟶ Z} {n : N ⟶ Z},
      G ≫ t = fst _ _ ≫ pullback.fst sN NMarked.cut ≫ n →
        σ' ≫ (ihom (Δ[1] : SSet.{u})).map t = elementsMap (pullback.fst sN NMarked.cut ▷ X) ≫
          elementsMap (fst N X) ≫ H ≫ (ihom (Δ[1] : SSet.{u})).map n := fun h => by
    rw [Category.assoc, valueFamily.map _ _ h, elementsPair, lift_fst_assoc, Functor.map_comp,
      reassoc_of% restrictedArrows_fst hH, ← Category.assoc, ← elementsMap_comp, ← whiskerRight_fst,
      elementsMap_comp, Category.assoc]
  have hend : ∀ j, σ' ≫ arrowEnd T j =
      elementsPair _ X ≫ (restrictedArrows hH ≫ arrowEnd _ j) ▷ X ≫ G := fun j => by
    rw [Category.assoc, valueFamily.arrowEnd]
  have h := areNaturallyEquivalentOver_start hT ne_marked_of_absorptionArrows
    (elementsMap (pullback.fst sN NMarked.cut ▷ X) ≫ elementsMap (fst N X ≫ sN))
    (σ₁ := elementsMap (pullback.fst sN NMarked.cut ▷ X) ≫ σ) (σ₂ := σ')
    (by rw [Category.assoc, hσs, Category.assoc])
    (by rw [hs hGs, hH, elementsMap_comp, Category.assoc, Category.assoc])
    (by rw [Category.assoc, hσr, hs hGr]) (fun x => hσc _) (fun x => by
      rw [NatTrans.comp_app_apply]
      refine (congrArg (IsCoCartesianEdge sT)
        (valueFamily.ihomEdge_app G (restrictedArrows hH) _ _)).mpr
          (hGc _ _ (isCoCartesianEdge_restrictedArrows hH hc _)))
    (by
      rw [hend, restrictedArrows_finish, Category.assoc, hσm, comp_whiskerRight_assoc,
        reassoc_of% elementsMap_elementsPair]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _)
  rwa [hend, restrictedArrows_start hH h₀, ← Category.assoc (elementsPair _ _),
    elementsPair_firstVertex, Category.assoc] at h

include hN hT hGs hGr hGc in
/-- **Extension.**  A family of functors from the restriction of a module to another module that
lies over the marked sets and over the algebra and keeps coCartesian edges extends to the module. -/
theorem exists_moduleExtension :
    ∃ F : N ⊗ X ⟶ T,
      F ≫ pullback.lift rT sT hT.comp_eq = fst N X ≫ pullback.lift rN sN hN.comp_eq ∧
      (∀ (x : X _⦋0⦌) (e : N _⦋1⦌), IsCoCartesianEdge sN e →
        IsCoCartesianEdge sT ((lift (𝟙 N) (SSet.const x) ≫ F).app _ e)) ∧
      AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
        (pullback.fst sN NMarked.cut ▷ X ≫ F) G := by
  obtain ⟨H, hH, h₀, hc⟩ := exists_absorbing hN.isCoCartesianFibration
  obtain ⟨σ, hσs, hσr, hσm, hσc⟩ := exists_extensionArrows hN hT hH hc hGs hGr
  have hkey := fun e x => isCoCartesianEdge_extensionStart hN hT hH h₀ hc hσs hσr hσm hσc hGc
    (e := e) (x := x)
  have := hT.isIsofibration.1
  have := hT.isIsofibration.2.1
  have hsT := hT.isCoCartesianFibration.1
  obtain ⟨F, hF, hFσ⟩ := exists_descent hT.isIsofibration (fst N X ≫ pullback.lift rN sN hN.comp_eq)
    (σ ≫ arrowEnd T 0) (fun e he => by
      obtain ⟨z, hz⟩ := firstVertex_app_of_fixesFirst he
      refine IsCoCartesianEdge.invStruct_of_degenerate (hkey e z.2 ?_ (by rw [hz]; rfl))
        (s := (fst N X ≫ sN).app _ z) ?_
      · rw [hz]
        exact isCoCartesianEdge_σ_zero hN.isCoCartesianFibration.1 z.1
      · rw [← NatTrans.comp_app_apply, Category.assoc, extensionStart_base hσs,
          NatTrans.comp_app_apply, hz, SSet.σ_naturality_apply])
    (pullback.hom_ext
      (by simpa only [Category.assoc, pullback.lift_fst] using extensionStart_algebra h₀ hσr)
      (by simpa only [Category.assoc, pullback.lift_snd] using extensionStart_base hσs))
  refine ⟨F, hF, fun x e he => ?_, ?_⟩
  · obtain ⟨ε, hε⟩ := exists_firstVertex_eq ((lift (𝟙 N) (SSet.const x)).app _ e)
    have h := (hFσ.comp_of_comm (𝟙 _) (pullback.snd _ _)
      (by rw [Category.id_comp, pullback.lift_snd])).isCoCartesianEdge_app_iff
        hT.isCoCartesianFibration ε
    rw [Category.comp_id, Category.comp_id, NatTrans.comp_app_apply, hε] at h
    refine h.2 (hkey ε x (by rw [hε]; exact he) ?_)
    rw [hε]
    exact congrArg (fun s : ⦋1⦌ ⟶ ⦋0⦌ => X.map s.op x) (Subsingleton.elim _ _)
  · refine areNaturallyEquivalentOver_of_firstVertex ?_ ?_
    · rw [Category.assoc, hF, whiskerRight_fst_assoc]
      exact pullback.hom_ext (by simp only [Category.assoc, pullback.lift_fst, hGr])
        (by simp only [Category.assoc, pullback.lift_snd, hGs])
    · have h := CatTransfer.areNaturallyEquivalentOver_comp_left
        (elementsMap (pullback.fst sN NMarked.cut ▷ X)) hFσ
      rw [← Category.assoc, firstVertex_naturality, Category.assoc] at h
      exact LanglandsSpectral.areNaturallyEquivalentOver_trans h
        (areNaturallyEquivalentOver_extensionStart hT hH h₀ hc hGs hGr hσs hσr hσm hσc hGc)

end Extension

section Uniqueness

variable {V N T X : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- **Uniqueness.**  Families of functors of modules that are equivalent on the restriction along
the cut functor are equivalent. -/
theorem areNaturallyEquivalentOver_of_restriction (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) {F : Fin 2 → (N ⊗ X ⟶ T)}
    (hF : ∀ i, F i ≫ pullback.lift rT sT hT.comp_eq = fst N X ≫ pullback.lift rN sN hN.comp_eq)
    (hFc : ∀ (i) (x : X _⦋0⦌) (e : N _⦋1⦌), IsCoCartesianEdge sN e →
      IsCoCartesianEdge sT ((lift (𝟙 N) (SSet.const x) ≫ F i).app _ e))
    (h : AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
      (pullback.fst sN NMarked.cut ▷ X ≫ F 0) (pullback.fst sN NMarked.cut ▷ X ≫ F 1)) :
    AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq) (F 0) (F 1) := by
  obtain ⟨H, hH, h₀, hc⟩ := exists_absorbing hN.isCoCartesianFibration
  have := hT.isIsofibration.1
  have := hT.isIsofibration.2.1
  have hs : ∀ i, F i ≫ sT = fst N X ≫ sN := fun i => by
    simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) (hF i)
  have hr : ∀ i, F i ≫ rT = fst N X ≫ rN := fun i => by
    simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) (hF i)
  have hend : ∀ i j, (elementsPair N X ≫ valueFamily (F i) H) ≫ arrowEnd T j =
      elementsPair N X ≫ (H ≫ arrowEnd N j) ▷ X ≫ F i := fun i j => by
    rw [Category.assoc, valueFamily.arrowEnd]
  have hm := CatTransfer.areNaturallyEquivalentOver_comp_left (elementsPair N X ≫ absorbed hH ▷ X) h
  simp only [Category.assoc] at hm
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, absorbed_fst, ← hend, ← hend] at hm
  have hbase : ∀ i, (elementsPair N X ≫ valueFamily (F i) H) ≫ (ihom (Δ[1] : SSet.{u})).map sT =
      (elementsMap (fst N X) ≫ elementsMap sN) ≫ absorptionArrows := fun i => by
    rw [Category.assoc, valueFamily.map _ _ (hs i), elementsPair, lift_fst_assoc, hH,
      Category.assoc]
  have hcc : ∀ i x,
      IsCoCartesianEdge sT (ihomEdge ((elementsPair N X ≫ valueFamily (F i) H).app _ x)) :=
    fun i x => (congrArg (IsCoCartesianEdge sT) (valueFamily.ihomEdge_app (F i) H _ _)).mpr
      (hFc i _ _ (hc _))
  have key := areNaturallyEquivalentOver_start hT ne_marked_of_absorptionArrows
    (elementsMap (fst N X) ≫ elementsMap sN) (hbase 0) (hbase 1) (by
      rw [Category.assoc, Category.assoc, valueFamily.map _ _ (hr 0), valueFamily.map _ _ (hr 1)])
    (hcc 0) (hcc 1) hm
  refine areNaturallyEquivalentOver_of_firstVertex ((hF 0).trans (hF 1).symm) ?_
  rw [hend, hend, h₀, ← Category.assoc, ← Category.assoc, elementsPair_firstVertex] at key
  exact key

end Uniqueness

end FurtherNotions

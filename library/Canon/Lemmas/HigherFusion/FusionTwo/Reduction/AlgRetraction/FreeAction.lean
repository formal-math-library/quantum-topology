/-
An augmented object is acted on freely through its tensor product with the free augmented object.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Receive

/-!
# The free action on a tensor product with the free augmented object

Let `A` be a commutative monad on the unit split through `z`. For an object `Y` the 1-morphism
`(𝟙 Y ⊗ G) ≫ r_Y` out of `Y ⊗ z` has, after `- ⊗ I`, a left factor `F` that identifies the
composite with `𝟙 Y ⊗ A` and the action of the free augmented object with the multiplication.

* `HigherFusion.Reduction.isFree_of_iso`, `HigherFusion.Reduction.isFree_precomp`: free actions
  along natural isomorphisms and compatible equivalences.
* `HigherFusion.Reduction.exists_free_action`: the free action.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Bicat

variable {D : Type u} [Bicategory.{w, v} D] {Z X W : D} {tZ : Z ⟶ Z} {tX : X ⟶ X}
  {tW : W ⟶ W} {εZ : tZ ⟶ 𝟙 Z} {εX : tX ⟶ 𝟙 X} {μW : tW ≫ tW ⟶ tW}

/-- A natural 2-morphism commutes with the actions through the source. -/
theorem IsNatural.leftAct {G G' : Z ⟶ W} {σ : G ≫ tW ≅ tZ ≫ G} {σ' : G' ≫ tW ≅ tZ ≫ G'}
    {i : G ⟶ G'} (h : IsNatural σ σ' i) (εZ : tZ ⟶ 𝟙 Z) :
    Reduction.leftAct σ εZ ≫ i = i ▷ tW ≫ Reduction.leftAct σ' εZ := by
  unfold Reduction.leftAct
  rw [← Category.assoc (i ▷ tW), h]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- The action through the source is unchanged by moving the source. -/
theorem leftAct_conjSquare {tZ' : Z ⟶ Z} (φ : tZ ≅ tZ') {G : Z ⟶ W}
    (σ : G ≫ tW ≅ tZ ≫ G) :
    leftAct (conjSquare φ (Iso.refl tW) σ) (φ.inv ≫ εZ) = leftAct σ εZ := by
  simp [leftAct, conjSquare]

/-- A free action passes to a naturally isomorphic 1-morphism. -/
theorem isFree_of_iso {G G' : Z ⟶ W} {σ : G ≫ tW ≅ tZ ≫ G} {σ' : G' ≫ tW ≅ tZ ≫ G'}
    (i : G ≅ G') (h : IsNatural σ σ' i.hom) {F : W ⟶ Z} (e : F ≫ G' ≅ tW)
    (he : (α_ F G' tW).hom ≫ F ◁ leftAct σ' εZ ≫ e.hom = e.hom ▷ tW ≫ μW) :
    (α_ F G tW).hom ≫ F ◁ leftAct σ εZ ≫ (whiskerLeftIso F i ≪≫ e).hom =
      (whiskerLeftIso F i ≪≫ e).hom ▷ tW ≫ μW := by
  simp only [Iso.trans_hom, whiskerLeftIso_hom, comp_whiskerRight, Category.assoc]
  rw [← he, ← Bicategory.whiskerLeft_comp_assoc, h.leftAct εZ,
    Bicategory.whiskerLeft_comp_assoc]
  simp

/-- A free action passes through a compatible equivalence. -/
theorem isFree_precomp {a : Z ⟶ X} {a' : X ⟶ Z} (κ : a' ≫ a ≅ 𝟙 X) {σ : a ≫ tX ≅ tZ ≫ a}
    (h : Compat εZ εX σ) {G : X ⟶ W} {τ : G ≫ tW ≅ tX ≫ G} {F : W ⟶ X} (e : F ≫ G ≅ tW)
    (he : (α_ F G tW).hom ≫ F ◁ leftAct τ εX ≫ e.hom = e.hom ▷ tW ≫ μW) :
    let e' : (F ≫ a') ≫ a ≫ G ≅ tW := α_ _ _ _ ≪≫
      whiskerLeftIso F ((α_ _ _ _).symm ≪≫ whiskerRightIso κ G ≪≫ λ_ G) ≪≫ e
    (α_ (F ≫ a') (a ≫ G) tW).hom ≫ (F ≫ a') ◁ leftAct (pasteSquare σ τ) εZ ≫ e'.hom =
      e'.hom ▷ tW ≫ μW := by
  intro e'
  simp only [e', Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  rw [leftAct_pasteSquare τ h]
  calc _ = 𝟙 _ ⊗≫ F ◁ ((a' ≫ a) ◁ leftAct τ εX ≫ κ.hom ▷ G) ⊗≫ e.hom := by bicategory
    _ = 𝟙 _ ⊗≫ F ◁ κ.hom ▷ (G ≫ tW) ⊗≫
        ((α_ F G tW).hom ≫ F ◁ leftAct τ εX ≫ e.hom) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
    _ = _ := by rw [he]; bicategory

/-- Left whiskering with a retract factor of an identity is injective. -/
theorem eq_of_whiskerLeft_retract {F : Z ⟶ X} {G : X ⟶ Z} {s : 𝟙 X ⟶ G ≫ F}
    {r : G ≫ F ⟶ 𝟙 X} (h : s ≫ r = 𝟙 _) {p q : X ⟶ W} {x y : p ⟶ q}
    (hxy : F ◁ x = F ◁ y) : x = y := by
  have key : ∀ u : p ⟶ q,
      u = 𝟙 _ ⊗≫ s ▷ p ⊗≫ G ◁ (F ◁ u) ⊗≫ r ▷ q ⊗≫ 𝟙 _ := fun u => by
    calc u = 𝟙 _ ⊗≫ (𝟙 X) ◁ u ⊗≫ (s ≫ r) ▷ q ⊗≫ 𝟙 _ := by rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 X ◁ u ≫ s ▷ q) ⊗≫ r ▷ q ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [key x, key y, hxy]

/-- Left whiskering with a composite is injective when it is with both factors. -/
theorem eq_of_whiskerLeft_comp {F : Z ⟶ X} {H : X ⟶ W}
    (hF : ∀ {Y : D} {p q : X ⟶ Y} {x y : p ⟶ q}, F ◁ x = F ◁ y → x = y)
    (hH : ∀ {Y : D} {p q : W ⟶ Y} {x y : p ⟶ q}, H ◁ x = H ◁ y → x = y) {Y : D}
    {p q : W ⟶ Y} {x y : p ⟶ q} (h : (F ≫ H) ◁ x = (F ≫ H) ◁ y) : x = y := by
  rw [comp_whiskerLeft, comp_whiskerLeft, cancel_epi, cancel_mono] at h
  exact hH (hF h)

end Bicat

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)
  {A : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (μ : A ≫ A ⟶ A)
  (η : 𝟙 MC.tensorUnit.unit ⟶ A) {z : M} (Sp : Splitting μ η z)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (hcomm : (MC.tensorUnit.endSwap θ A A).hom ≫ μ = μ)

/-- The action of `Y ⊗ z` through the free augmentation is free over `𝟙 Y ⊗ A`, along a
1-morphism `F` with injective left whiskering. -/
theorem exists_free_action (Y : M) :
    let P := partialObj MC.tensor MC.tensorUnit.unit
    let T := endMonad MC.toTensorAssociator μ η
    let f₀ : MC.tensorObj Y z ⟶ Y := MC.tensorHom (𝟙 Y) Sp.G ≫ MC.tensorUnit.rApp Y
    ∃ (F : P.obj Y ⟶ P.obj (MC.tensorObj Y z)) (e : F ≫ P.map f₀ ≅ T.t.app Y),
      (α_ F _ _).hom ≫
          F ◁ leftAct (T.t.naturality f₀) (tensorAlg MC.toTensorAssociator μ η Y
            (freeAlg MC.tensorUnit μ η Sp θ hcomm)).aug ≫ e.hom =
        e.hom ▷ T.t.app Y ≫ T.mul Y ∧
      ∀ {W : M} {p q : P.obj (MC.tensorObj Y z) ⟶ W} {x y : p ⟶ q}, F ◁ x = F ◁ y → x = y := by
  intro P T f₀
  let f₁ := MC.tensorHom (𝟙 Y) Sp.G
  let J := freeAlg MC.tensorUnit μ η Sp θ hcomm
  obtain ⟨F, ι, hF, G, s, r, hsr⟩ := leftTensor_free MC μ η Sp θ hcomm Y
  obtain ⟨i, hi⟩ := exists_natural_iso_tensor MC μ η Y Sp.G
  let E := assocEquiv MC.toTensorAssociator Y z MC.tensorUnit.unit
  have h₁ := isFree_of_iso (εZ := leftAug MC.toTensorAssociator μ η Y J) i hi _
    (isFree_precomp E.counit (compat_assocSquare MC.toTensorAssociator μ η Y J) ι hF)
  have h₂ := (congrArg (fun x => (α_ _ _ _).hom ≫ _ ◁ x ≫ _)
    (leftAct_conjSquare (εZ := leftAug MC.toTensorAssociator μ η Y J)
      (leftTripleIso MC.toTensorAssociator A Y z)
      (pasteSquare (mapSquare (tensorLeftAssoc MC.tensor) (tripleSquare A (𝟙 Y) Sp.G))
        (rAppSquare MC A Y)))).trans h₁
  have hσ : pasteSquare (T.t.naturality f₁) (T.t.naturality (MC.tensorUnit.rApp Y)) =
      conjSquare (leftTripleIso MC.toTensorAssociator A Y z) (Iso.refl _)
        (pasteSquare (mapSquare (tensorLeftAssoc MC.tensor) (tripleSquare A (𝟙 Y) Sp.G))
          (rAppSquare MC A Y)) := by
    rw [naturality_rApp MC μ η Y,
      show T.t.naturality f₁ = _ from
        naturality_tensorHom MC.toTensorAssociator A μ η (𝟙 Y) Sp.G]
    exact pasteSquare_conjSquare _ _ _ _
  refine ⟨_, _, isFree_of_iso (P.mapComp f₁ (MC.tensorUnit.rApp Y))
    (T.isNatural_mapComp f₁ (MC.tensorUnit.rApp Y)) _
    ((congrArg (fun σ => (α_ _ _ _).hom ≫ _ ◁ leftAct σ _ ≫ _) hσ).trans h₂), fun h => ?_⟩
  exact eq_of_whiskerLeft_comp (fun h' => eq_of_whiskerLeft_retract hsr h')
    (fun h' => eq_of_whiskerLeft_retract E.unit.hom_inv_id h') h

end HigherFusion.Reduction

/-
Every augmented object receives a nonzero 1-morphism from a tensor with the free one.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Action
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.TensorSquares

/-!
# 1-morphisms out of free augmented objects

Let `A` be a commutative separable monad on the unit, split through `z`. For an augmented object
`Y` the projection of the 1-morphism `Y ⊗ z ⟶ Y` is nonzero, and so is its image, a 1-morphism of
augmented objects out of `Y ▷ z`.

* `HigherFusion.Reduction.isEquivalence_partialObj_mapFunctor`: `Y ↦ Y ⊗ I` is locally an
  equivalence.
* `HigherFusion.Reduction.leftTensor_free`: `Y ⊗ -` carries the free action to a free one, along
  a 1-morphism that is a retract factor of an identity.
* `HigherFusion.Reduction.exists_nonzero_from_free`: the 1-morphism.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

/-- The action of a splitting is free. -/
theorem Splitting.free {D : Type u} [Bicategory.{w, v} D] {X Z : D} {tX : X ⟶ X}
    {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} (S : Splitting μX ηX Z) :
    (α_ S.F S.G tX).hom ≫ S.F ◁ S.act ≫ S.e.hom = S.e.hom ▷ tX ≫ μX := by
  calc _ = (S.F ≫ S.G) ◁ S.e.inv ≫
        (𝟙 ((S.F ≫ S.G) ≫ S.F ≫ S.G) ⊗≫ S.F ◁ S.r ▷ S.G ⊗≫ 𝟙 (S.F ≫ S.G)) ≫ S.e.hom := by
        simp only [← Category.assoc]
        refine congrArg (· ≫ S.e.hom) ?_
        unfold Splitting.act
        bicategory
    _ = _ := by
        rw [S.mul_e, Category.assoc, whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc,
          Iso.inv_hom_id]
        simp

section Retract

variable {D : Type u} [Bicategory.{w, v} D] {X X' Z : D}

/-- Retract factors of identities compose with equivalences. -/
theorem exists_retract_comp {F : X ⟶ Z} {G : Z ⟶ X} (s : 𝟙 Z ⟶ G ≫ F) (r : G ≫ F ⟶ 𝟙 Z)
    (h : s ≫ r = 𝟙 _) {R : X ⟶ X'} {R' : X' ⟶ X} (u : 𝟙 X ≅ R ≫ R') :
    ∃ (G' : Z ⟶ X') (s' : 𝟙 Z ⟶ G' ≫ R' ≫ F) (r' : G' ≫ R' ≫ F ⟶ 𝟙 Z), s' ≫ r' = 𝟙 _ := by
  refine ⟨G ≫ R, s ⊗≫ G ◁ u.hom ▷ F ⊗≫ 𝟙 ((G ≫ R) ≫ R' ≫ F),
    𝟙 ((G ≫ R) ≫ R' ≫ F) ⊗≫ G ◁ u.inv ▷ F ⊗≫ r, ?_⟩
  calc _ = s ⊗≫ G ◁ (u.hom ≫ u.inv) ▷ F ⊗≫ r := by bicategory
    _ = s ≫ r := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := h

/-- Pseudofunctors keep retract factors of identities. -/
theorem exists_retract_map {B : Type*} [Bicategory B] (P : B ⥤ᵖ D) {U W : B} {F : U ⟶ W}
    {G : W ⟶ U} (s : 𝟙 W ⟶ G ≫ F) (r : G ≫ F ⟶ 𝟙 W) (h : s ≫ r = 𝟙 _) :
    ∃ (G' : P.obj W ⟶ P.obj U) (s' : 𝟙 _ ⟶ G' ≫ P.map F) (r' : G' ≫ P.map F ⟶ 𝟙 _),
      s' ≫ r' = 𝟙 _ :=
  ⟨P.map G, (P.mapId W).inv ≫ P.map₂ s ≫ (P.mapComp G F).hom,
    (P.mapComp G F).inv ≫ P.map₂ r ≫ (P.mapId W).hom, by simp [← P.map₂_comp_assoc, h]⟩

end Retract

variable {M : Type u} [Bicategory.{w, v} M] (MC : MonoidalBicategory M)

/-- Whiskering a zero 2-morphism gives zero. -/
theorem whiskerLeft_zero' (k : Type w₀) [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M] {a b c : M} (f : a ⟶ b) {g h : b ⟶ c} :
    f ◁ (0 : g ⟶ h) = 0 :=
  have := precomp_additive k c f
  (precomp c f).map_zero g h

/-- Tensoring with the unit on the right is locally an equivalence. -/
theorem isEquivalence_partialObj_mapFunctor (X Y : M) :
    ((partialObj MC.tensor MC.tensorUnit.unit).mapFunctor X Y).IsEquivalence :=
  Pseudofunctor.StrongTrans.IsPseudonaturalEquivalence.isEquivalence_mapFunctor
    (θ := MC.tensorUnit.rightUnitor.hom) (fun Z => ⟨rEquiv MC.tensorUnit Z, rfl⟩) X Y

variable {A : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (μ : A ≫ A ⟶ A)
  (η : 𝟙 MC.tensorUnit.unit ⟶ A) {z : M} (Sp : Splitting μ η z)
  (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (hcomm : (MC.tensorUnit.endSwap θ A A).hom ≫ μ = μ)

/-- The image under `Y ⊗ -` of an augmentation is the augmentation bracketed on the right. -/
theorem rightAug_eq (Y : M) (m : (endMonad MC.toTensorAssociator μ η).Alg) :
    rightAug MC.toTensorAssociator μ η Y m =
      (leftTensor MC Y).map₂ m.aug ≫
        ((leftTensor MC Y).mapId (MC.tensorObj m.obj MC.tensorUnit.unit)).hom :=
  congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MC.tensor.map₂_id _)).trans (Category.id_comp _)).symm

/-- The action of the free augmented object is free. -/
theorem free_act :
    let S' := unitSplitting MC.tensorUnit μ η Sp θ
    (α_ S'.F S'.G _).hom ≫
        S'.F ◁ leftAct ((endMonad MC.toTensorAssociator μ η).t.naturality Sp.G)
            (freeAlg MC.tensorUnit μ η Sp θ hcomm).aug ≫ S'.e.hom =
      S'.e.hom ▷ _ ≫ (endMonad MC.toTensorAssociator μ η).mul MC.tensorUnit.unit := by
  intro S'
  exact (congrArg (fun x => (α_ S'.F S'.G _).hom ≫ S'.F ◁ x ≫ S'.e.hom)
    (freeAlg_leftAct MC.tensorUnit μ η Sp θ hcomm)).trans S'.free

/-- `Y ⊗ -` carries the free action to a free action over `𝟙 Y ⊗ A`, along a 1-morphism `F`
such that the identity of its target is a retract of some `G ≫ F`. -/
theorem leftTensor_free (Y : M) :
    ∃ (F : MC.tensorObj Y MC.tensorUnit.unit ⟶
        (leftTensor MC Y).obj ((partialObj MC.tensor MC.tensorUnit.unit).obj z))
      (ι : F ≫ (leftTensor MC Y).map ((partialObj MC.tensor MC.tensorUnit.unit).map Sp.G ≫
          MC.tensorUnit.lApp MC.tensorUnit.unit) ≅ MC.tensorHom (𝟙 Y) A),
      (α_ F _ _).hom ≫ F ◁ leftAct (mapSquare (leftTensor MC Y)
          (pasteSquare ((endMonad MC.toTensorAssociator μ η).t.naturality Sp.G)
            (transSquare MC.tensorUnit.leftUnitor.hom A)))
          (rightAug MC.toTensorAssociator μ η Y (freeAlg MC.tensorUnit μ η Sp θ hcomm)) ≫ ι.hom =
        ι.hom ▷ MC.tensorHom (𝟙 Y) A ≫ (endMonad MC.toTensorAssociator μ η).mul Y ∧
      ∃ (G : (leftTensor MC Y).obj ((partialObj MC.tensor MC.tensorUnit.unit).obj z) ⟶
          MC.tensorObj Y MC.tensorUnit.unit) (s : 𝟙 _ ⟶ G ≫ F) (r : G ≫ F ⟶ 𝟙 _),
        s ≫ r = 𝟙 _ := by
  let S' := unitSplitting MC.tensorUnit μ η Sp θ
  have hτ : IsMonadNatural ((endMonad MC.toTensorAssociator μ η).mul MC.tensorUnit.unit)
      ((endMonad MC.toTensorAssociator μ η).one MC.tensorUnit.unit) μ η
      (transSquare MC.tensorUnit.leftUnitor.hom A) :=
    (isMonadNatural_naturality MC.tensorUnit.leftUnitor.hom μ η).congr
      (leftTensor_monad MC.toTensorAssociator A μ η _).1
      (leftTensor_monad MC.toTensorAssociator A μ η _).2
      (Category.id_comp μ) (Category.id_comp η)
  have h₁ := isFree_comp (modAppIso MC.tensorUnit.leftUnitor.counit MC.tensorUnit.unit) hτ S'.e
    (free_act MC μ η Sp θ hcomm)
  have h₂ := isFree_map (leftTensor MC Y) _ h₁
  obtain ⟨G, s, r, hsr⟩ := exists_retract_comp S'.s S'.r S'.s_r
    (modAppIso MC.tensorUnit.leftUnitor.unit MC.tensorUnit.unit)
  obtain ⟨G', s', r', hsr'⟩ := exists_retract_map (leftTensor MC Y) s r hsr
  exact ⟨_, _, (congrArg (fun ε => (α_ _ _ _).hom ≫ _ ◁ leftAct _ ε ≫ _)
    (rightAug_eq MC μ η Y (freeAlg MC.tensorUnit μ η Sp θ hcomm))).trans
      (h₂.trans (congrArg (_ ≫ ·) (leftTensor_monad MC.toTensorAssociator A μ η Y).1)),
    G', s', r', hsr'⟩

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include hcomm in
/-- An augmented object that is not zero receives a nonzero 1-morphism from a tensor with the free
augmented object. -/
theorem exists_nonzero_from_free (hC : IsFiniteSemisimpleTwoCategory M k) (hlin : MC.IsLinear k)
    {c₀ : 𝟙 MC.tensorUnit.unit ⟶ A ≫ A} (hc₀ : IsCasimir μ η c₀)
    (m : (endMonad MC.toTensorAssociator μ η).Alg)
    (hm : ¬ IsZero (𝟙 m.obj)) :
    ∃ f : tensorAlg MC.toTensorAssociator μ η m.obj (freeAlg MC.tensorUnit μ η Sp θ hcomm) ⟶ m,
      ¬ IsZero f := by
  let Y := m.obj
  let P := partialObj MC.tensor MC.tensorUnit.unit
  have hP : ∀ X X' : M, (P.mapFunctor X X').Additive := fun X X' =>
    additive_partialObj MC k hlin MC.tensorUnit.unit X X'
  have hE : ∀ X X' : M, (P.mapFunctor X X').IsEquivalence :=
    isEquivalence_partialObj_mapFunctor MC
  let Ja := tensorAlg MC.toTensorAssociator μ η Y (freeAlg MC.tensorUnit μ η Sp θ hcomm)
  let f₁ := MC.tensorHom (𝟙 Y) Sp.G
  let f₀ : Ja.obj ⟶ Y := f₁ ≫ MC.tensorUnit.rApp Y
  obtain ⟨cY, hcY⟩ : ∃ c, IsCasimir ((endMonad MC.toTensorAssociator μ η).mul Y)
      ((endMonad MC.toTensorAssociator μ η).one Y) c := ⟨_, by
    rw [← (leftTensor_monad MC.toTensorAssociator A μ η Y).1,
      ← (leftTensor_monad MC.toTensorAssociator A μ η Y).2]
    exact hc₀.map (leftTensor MC Y)⟩
  let π := projection ((endMonad MC.toTensorAssociator μ η).t.naturality f₀) Ja.aug m.aug cY
  have hidem : π ≫ π = π :=
    projection_idem _ Ja.isAlgebra m.isAlgebra ((endMonad MC.toTensorAssociator μ η).natural f₀) hcY
  have hne : π ≠ 0 := by
    intro h0
    have hi₁ := ((endMonad MC.toTensorAssociator μ η).isNatural_mapComp f₁
        (MC.tensorUnit.rApp Y)).projection
      (εZ := Ja.aug) (εW := m.aug) cY
    have h1 : projection (pasteSquare ((endMonad MC.toTensorAssociator μ η).t.naturality f₁)
        ((endMonad MC.toTensorAssociator μ η).t.naturality (MC.tensorUnit.rApp Y)))
        Ja.aug m.aug cY = 0 := by
      refine (cancel_epi (P.mapComp f₁ (MC.tensorUnit.rApp Y)).hom).1 ?_
      exact (hi₁.symm.trans ((congrArg (· ≫ _) h0).trans zero_comp)).trans comp_zero.symm
    rw [naturality_rApp MC μ η Y,
      show (endMonad MC.toTensorAssociator μ η).t.naturality f₁ = _ from
        naturality_tensorHom MC.toTensorAssociator A μ η (𝟙 Y) Sp.G]
      at h1
    have h2 := (congrArg (fun σ => projection σ Ja.aug m.aug cY)
      (pasteSquare_conjSquare (leftTripleIso MC.toTensorAssociator A Y z)
        (leftTripleIso MC.toTensorAssociator A Y MC.tensorUnit.unit)
        (mapSquare (tensorLeftAssoc MC.tensor) (tripleSquare A (𝟙 Y) Sp.G))
        (rAppSquare MC A Y))).symm.trans h1
    have h3 := (projection_conjSquare _ _ _).symm.trans h2
    obtain ⟨i, hi⟩ := exists_natural_iso_tensor MC μ η Y Sp.G
    have hi' := hi.projection (εZ := leftAug MC.toTensorAssociator μ η Y
        (freeAlg MC.tensorUnit μ η Sp θ hcomm)) (εW := m.aug) cY
    have h4 := (cancel_epi i.hom).1 ((hi'.symm.trans ((congrArg (· ≫ _) h3).trans zero_comp)).trans
      comp_zero.symm)
    have h4' := (projection_pasteSquare (σ := assocSquare MC.toTensorAssociator A Y z) _
      (compat_assocSquare MC.toTensorAssociator μ η Y (freeAlg MC.tensorUnit μ η Sp θ hcomm))
          cY).symm.trans h4
    have h5 := ((assocEquiv MC.toTensorAssociator Y z MC.tensorUnit.unit).precompEquivalence
      _).functor.map_injective (h4'.trans (whiskerLeft_zero' k _).symm)
    obtain ⟨F, ι, hF, -⟩ := leftTensor_free MC μ η Sp θ hcomm Y
    have hd := projection_detected _ m.isAlgebra hcY ι hF
    have h6 : (𝟙 (𝟙 (P.obj Y)) : 𝟙 (P.obj Y) ⟶ 𝟙 (P.obj Y)) = 0 := by
      refine hd.symm.trans (((congrArg (fun x => _ ≫ ι.inv ≫ F ◁ x ≫ ι.hom ≫ m.aug) h5).trans
        (congrArg (fun x => _ ≫ ι.inv ≫ x ≫ ι.hom ≫ m.aug) (whiskerLeft_zero' k F))).trans ?_)
      exact ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) zero_comp).trans comp_zero)).trans comp_zero)
    refine hm ((IsZero.iff_id_eq_zero _).2 ((P.mapFunctor Y Y).map_injective ?_))
    refine Eq.trans ?_ ((P.mapFunctor Y Y).map_zero _ _).symm
    refine (P.map₂_id _).trans ((P.mapId Y).hom_inv_id.symm.trans ?_)
    rw [← Category.comp_id (P.mapId Y).hom, h6]
    simp
    rfl
  obtain ⟨p₀, hp₀⟩ := (P.mapFunctor _ _).map_surjective π
  have hp : p₀ ≫ p₀ = p₀ := (P.mapFunctor _ _).map_injective (by
    rw [Functor.map_comp, hp₀]; exact hidem)
  have := (hC.isFiniteSemisimple Ja.obj Y).1
  obtain ⟨H, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split f₀ p₀ hp
  refine ⟨⟨H, Compat.of_image _ Ja.isAlgebra m.isAlgebra
      ((endMonad MC.toTensorAssociator μ η).natural f₀) hcY (P.map₂ i)
    (P.map₂ p) ?_ ?_ ((endMonad MC.toTensorAssociator μ η).isNatural_map₂ i)⟩, fun hH => hne ?_⟩
  · rw [← P.map₂_comp, hip, P.map₂_id]
  · rw [← P.map₂_comp, hpi]
    exact hp₀
  · have hH' : IsZero H := (TransMonad.homVal Ja m).map_isZero hH
    refine hp₀.symm.trans ?_
    rw [← hpi, hH'.eq_of_tgt p 0, zero_comp]
    exact (P.mapFunctor _ _).map_zero _ _

end HigherFusion.Reduction

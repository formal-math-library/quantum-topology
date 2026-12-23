/-
The composite half-braiding of a tensor product is a pseudonatural equivalence.
-/
import Canon.Lemmas.Bicategory.MonoidalTransformationTransport
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.TensorCell

/-!
# The composite half-braiding

For half-braided objects `a` and `b` of a monoidal bicategory the family `tensorFamily`, in which
first `b` and then `a` passes an object, is pseudonatural, and its components are equivalences.

## Main results

* `FurtherProofs.EmergentFermions.legsComm_sqVPaste_tensorSquare`: squares of composite
  half-braidings, pasted along a common end.
* `FurtherProofs.EmergentFermions.tensorBraid`: the transformation.
* `FurtherProofs.EmergentFermions.isPseudonaturalEquivalence_tensorBraid`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open HigherFusion FarTopology.Fusion

/-- The 2-morphisms `F f ≫ F g ⟶ F k` that come from 2-morphisms `f ≫ g ⟶ k` are natural. -/
theorem map₂_whisker_mapComp_inv {B D : Type*} [Bicategory B] [Bicategory D] (F : B ⥤ᵖ D)
    {x y z : B} {f f' : x ⟶ y} {g g' : y ⟶ z} {k k' : x ⟶ z} {η : f ⟶ f'} {θ : g ⟶ g'}
    {κ : k ⟶ k'} {s : f ≫ g ⟶ k} {s' : f' ≫ g' ⟶ k'} (h : (η ▷ g ≫ f' ◁ θ) ≫ s' = s ≫ κ) :
    (F.map₂ η ▷ F.map g ≫ F.map f' ◁ F.map₂ θ) ≫ (F.mapComp f' g').inv ≫ F.map₂ s' =
      ((F.mapComp f g).inv ≫ F.map₂ s) ≫ F.map₂ κ := by
  rw [Category.assoc (F.mapComp f g).inv, ← PrelaxFunctor.map₂_comp, ← h]
  simp

section Composites

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M}
  {a a' a'' b b' b'' x x' x'' : M} {hx : S.tensorObj a x ⟶ S.tensorObj x a}
  {hx' : S.tensorObj a' x' ⟶ S.tensorObj x' a'} {hx'' : S.tensorObj a'' x'' ⟶ S.tensorObj x'' a''}
  {kx : S.tensorObj b x ⟶ S.tensorObj x b} {kx' : S.tensorObj b' x' ⟶ S.tensorObj x' b'}
  {kx'' : S.tensorObj b'' x'' ⟶ S.tensorObj x'' b''} {p : a ⟶ a'} {p' : a' ⟶ a''} {p₂ : a ⟶ a''}
  {q : b ⟶ b'} {q' : b' ⟶ b''} {q₂ : b ⟶ b''} {g : x ⟶ x'} {g' : x' ⟶ x''} {g₂ : x ⟶ x''}

/-- Two squares of composite half-braidings, pasted along a common end, are the square of the
pasted squares of the factors. -/
theorem legsComm_sqVPaste_tensorSquare (s : p ≫ p' ⟶ p₂) (t : q ≫ q' ⟶ q₂) (r : g ≫ g' ⟶ g₂)
    {σ : S.tensorHom p g ≫ hx' ≅ hx ≫ S.tensorHom g p}
    {σ' : S.tensorHom p' g' ≫ hx'' ≅ hx' ≫ S.tensorHom g' p'}
    {σ₂ : S.tensorHom p₂ g₂ ≫ hx'' ≅ hx ≫ S.tensorHom g₂ p₂}
    {τ : S.tensorHom q g ≫ kx' ≅ kx ≫ S.tensorHom g q}
    {τ' : S.tensorHom q' g' ≫ kx'' ≅ kx' ≫ S.tensorHom g' q'}
    {τ₂ : S.tensorHom q₂ g₂ ≫ kx'' ≅ kx ≫ S.tensorHom g₂ q₂}
    (hσ : LegsComm (sqVPaste σ σ') σ₂
      ((tensorator S.tensor p p' g g').hom ≫ S.tensor.map₂ (s ×ₘ r))
      ((tensorator S.tensor g g' p p').hom ≫ S.tensor.map₂ (r ×ₘ s)))
    (hτ : LegsComm (sqVPaste τ τ') τ₂
      ((tensorator S.tensor q q' g g').hom ≫ S.tensor.map₂ (t ×ₘ r))
      ((tensorator S.tensor g g' q q').hom ≫ S.tensor.map₂ (r ×ₘ t))) :
    LegsComm (sqVPaste (tensorSquare σ τ) (tensorSquare σ' τ')) (tensorSquare σ₂ τ₂)
      ((tensorator S.tensor (S.tensorHom p q) (S.tensorHom p' q') g g').hom ≫
        S.tensor.map₂ (((tensorator S.tensor p p' q q').hom ≫ S.tensor.map₂ (s ×ₘ t)) ×ₘ r))
      ((tensorator S.tensor g g' (S.tensorHom p q) (S.tensorHom p' q')).hom ≫
        S.tensor.map₂ (r ×ₘ ((tensorator S.tensor p p' q q').hom ≫ S.tensor.map₂ (s ×ₘ t)))) := by
  have hi : ∀ {y y' y'' : M} {k : y ⟶ y'} {k' : y' ⟶ y''} {k₂ : y ⟶ y''} (i : k ≫ k' ⟶ k₂),
      LegsComm (sqVPaste (idNat k) (idNat k')) (idNat k₂) i i := fun i => by
    simpa using (legsComm_sqVPaste_idNat _ _).comp (LegsComm.idNat i)
  have h := (legsComm_assocNat_comp s t r).pasteNat <|
    (LegsComm.comp (S.tensorNat_sqVPaste (idNat p) (idNat p') τ τ')
      (S.tensorNat_legs (hi s) hτ)).pasteNat <|
    (legsComm_assocInvNat_comp s r t).pasteNat <|
    (LegsComm.comp (S.tensorNat_sqVPaste σ σ' (idNat q) (idNat q'))
      (S.tensorNat_legs hσ (hi t))).pasteNat <| legsComm_assocNat_comp r s t
  simp only [pasteNat_sqVPaste] at h
  exact h

end Composites

variable {C : Type u} [Bicategory.{w, v} C] {MC : MonoidalBicategory C} {a b : C}

/-- The naturality squares of a half-braiding respect 2-morphisms. -/
theorem legsComm_squares (h : TwoHalfBraiding MC a) {x x' : C} {g g' : x ⟶ x'} (θ : g ⟶ g') :
    LegsComm (h.squares g) (h.squares g') (MC.tensor.map₂ (𝟙 (𝟙 a) ×ₘ θ))
      (MC.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 a))) :=
  h.braid.naturality_naturality θ

/-- The naturality square of a half-braiding at an identity is the cell over an identity. -/
theorem squares_id (h : TwoHalfBraiding MC a) (x : C) : h.squares (𝟙 x) = idCell h.app x := by
  have h₁ := legsComm_naturality_id h.braid x
  rw [tensorLeftBy_mapId, tensorRightBy_mapId] at h₁
  exact LegsComm.unique (MC.tensorIdIso a x).symm (MC.tensorIdIso x a).symm (LegsComm.inv _ _ h₁)
    (LegsComm.inv _ _ (legsComm_idCell h.app x))

/-- The naturality squares of a half-braiding at composites. -/
theorem legsComm_squares_comp (h : TwoHalfBraiding MC a) {x x' x'' : C} (g : x ⟶ x')
    (g' : x' ⟶ x'') :
    LegsComm (sqVPaste (h.squares g) (h.squares g')) (h.squares (g ≫ g'))
      ((tensorator MC.tensor (𝟙 a) (𝟙 a) g g').hom ≫
        MC.tensor.map₂ ((λ_ (𝟙 a)).hom ×ₘ 𝟙 (g ≫ g')))
      ((tensorator MC.tensor g g' (𝟙 a) (𝟙 a)).hom ≫
        MC.tensor.map₂ (𝟙 (g ≫ g') ×ₘ (λ_ (𝟙 a)).hom)) := by
  rw [← leftComp_inv_eq, ← rightComp_inv_eq]
  exact h.braid.naturality_sqVPaste g g'

/-- The naturality squares of a composite half-braiding respect 2-morphisms. -/
theorem legsComm_tensorFamilySquares_map₂ (h : TwoHalfBraiding MC a) (k : TwoHalfBraiding MC b)
    {x x' : C} {g g' : x ⟶ x'} (θ : g ⟶ g') :
    LegsComm (tensorFamilySquares h.squares k.squares g)
      (tensorFamilySquares h.squares k.squares g')
      (MC.tensor.map₂ (𝟙 (𝟙 (MC.tensorObj a b)) ×ₘ θ))
      (MC.tensor.map₂ (θ ×ₘ 𝟙 (𝟙 (MC.tensorObj a b)))) := by
  let i := MC.tensorIdIso a b
  have hi : i.inv ≫ MC.tensor.map₂ (𝟙 (𝟙 a) ×ₘ 𝟙 (𝟙 b)) ≫ i.hom = 𝟙 _ :=
    (whisker_eq _ ((eq_whisker (MC.tensor.map₂_id (𝟙 a ×ₘ 𝟙 b)) _).trans
      (Category.id_comp _))).trans i.inv_hom_id
  have h₁ := (LegsComm.inv (MC.tensorHomIso i (Iso.refl g)) (MC.tensorHomIso (Iso.refl g) i)
    (legsComm_tensorFamilySquares h.squares k.squares g)).comp <|
    (legsComm_tensorSquare (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) θ (legsComm_squares h θ)
      (legsComm_squares k θ)).comp (legsComm_tensorFamilySquares h.squares k.squares g')
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mpr h₁
  · rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg MC.tensor.map₂ (Prod.ext hi.symm (by simp))).trans (MC.tensor.map₂_comp _ _)
  · rw [← PrelaxFunctor.map₂_comp]
    exact (congrArg MC.tensor.map₂ (Prod.ext (by simp) hi.symm)).trans (MC.tensor.map₂_comp _ _)

/-- The naturality squares of a composite half-braiding at composites. -/
theorem legsComm_tensorFamilySquares_comp (h : TwoHalfBraiding MC a) (k : TwoHalfBraiding MC b)
    {x x' x'' : C} (g : x ⟶ x') (g' : x' ⟶ x'') :
    LegsComm (sqVPaste (tensorFamilySquares h.squares k.squares g)
      (tensorFamilySquares h.squares k.squares g'))
      (tensorFamilySquares h.squares k.squares (g ≫ g'))
      (leftComp (MC.tensorObj a b) g g').inv (rightComp g g' (MC.tensorObj a b)).inv := by
  let i := MC.tensorIdIso a b
  have hi : (i.hom ▷ _ ≫ _ ◁ i.hom) ≫ (λ_ (𝟙 (MC.tensorObj a b))).hom =
      ((tensorator MC.tensor (𝟙 a) (𝟙 a) (𝟙 b) (𝟙 b)).hom ≫
        MC.tensor.map₂ ((λ_ (𝟙 a)).hom ×ₘ (λ_ (𝟙 b)).hom)) ≫ i.hom := by
    have h₂ := tensorIdIso_inv_comp (S := MC.toTensorAssociator) a b
    rw [← cancel_epi (i.inv ▷ _ ≫ MC.tensorHom (𝟙 a) (𝟙 b) ◁ i.inv), ← Category.assoc _ _ i.hom, h₂]
    simp [whisker_exchange_assoc, i]
  have h₁ := (LegsComm.inv
    (whiskerRightIso (MC.tensorHomIso i (Iso.refl g)) _ ≪≫
      whiskerLeftIso (MC.tensorHom (𝟙 (MC.tensorObj a b)) g) (MC.tensorHomIso i (Iso.refl g')))
    (whiskerRightIso (MC.tensorHomIso (Iso.refl g) i) _ ≪≫
      whiskerLeftIso (MC.tensorHom g (𝟙 (MC.tensorObj a b))) (MC.tensorHomIso (Iso.refl g') i))
    ((legsComm_tensorFamilySquares h.squares k.squares g).sqVPaste
      (legsComm_tensorFamilySquares h.squares k.squares g'))).comp <|
    (legsComm_sqVPaste_tensorSquare (λ_ (𝟙 a)).hom (λ_ (𝟙 b)).hom (𝟙 (g ≫ g'))
      (legsComm_squares_comp h g g') (legsComm_squares_comp k g g')).comp
      (legsComm_tensorFamilySquares h.squares k.squares (g ≫ g'))
  refine (congrArg₂ (LegsComm _ _) ?_ ?_).mpr h₁
  · rw [Iso.eq_inv_comp, leftComp_inv_eq]
    exact map₂_whisker_mapComp_inv MC.tensor (f := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ g)
      (f' := 𝟙 (MC.tensorObj a b) ×ₘ g) (g := MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ g')
      (g' := 𝟙 (MC.tensorObj a b) ×ₘ g') (η := i.hom ×ₘ 𝟙 g) (θ := i.hom ×ₘ 𝟙 g')
      (Prod.ext hi (by simp))
  · rw [Iso.eq_inv_comp, rightComp_inv_eq]
    exact map₂_whisker_mapComp_inv MC.tensor (f := g ×ₘ MC.tensorHom (𝟙 a) (𝟙 b))
      (f' := g ×ₘ 𝟙 (MC.tensorObj a b)) (g := g' ×ₘ MC.tensorHom (𝟙 a) (𝟙 b))
      (g' := g' ×ₘ 𝟙 (MC.tensorObj a b)) (η := 𝟙 g ×ₘ i.hom) (θ := 𝟙 g' ×ₘ i.hom)
      (Prod.ext (by simp) hi)

/-- The composite half-braiding of a tensor product, without its monoidality. -/
def tensorBraid (h : TwoHalfBraiding MC a) (k : TwoHalfBraiding MC b) :
    tensorLeftBy MC.toTensorAssociator (MC.tensorObj a b) ⟶
      tensorRightBy MC.toTensorAssociator (MC.tensorObj a b) where
  app := tensorFamily h.app k.app
  naturality := fun g => tensorFamilySquares h.squares k.squares g
  naturality_naturality := fun θ => legsComm_tensorFamilySquares_map₂ h k θ
  naturality_id := fun x => by
    have e : tensorFamilySquares h.squares k.squares (𝟙 x) = idCell (tensorFamily h.app k.app) x :=
      LegsComm.unique (MC.tensorHomIso (MC.tensorIdIso a b) (Iso.refl (𝟙 x)))
        (MC.tensorHomIso (Iso.refl (𝟙 x)) (MC.tensorIdIso a b))
        (legsComm_tensorFamilySquares h.squares k.squares (𝟙 x)) (by
          rw [squares_id, squares_id]
          exact cellCompatible_tensorCell_idCell h.app k.app x)
    rw [e, tensorLeftBy_mapId, tensorRightBy_mapId]
    exact (legsComm_idCell (tensorFamily h.app k.app) x).symm
  naturality_comp := fun g g' =>
    (LegsComm.inv (leftComp _ g g').symm (rightComp g g' _).symm
      (legsComm_tensorFamilySquares_comp h k g g')).symm

/-- The components of the composite half-braiding are equivalences. -/
theorem isPseudonaturalEquivalence_tensorBraid (h : TwoHalfBraiding MC a)
    (k : TwoHalfBraiding MC b) : (tensorBraid h k).IsPseudonaturalEquivalence := fun x => by
  have ha : ∀ X Y Z : C, Bicategory.IsEquivalence (MC.assocApp X Y Z) := fun X Y Z =>
    ⟨MC.assocInvApp X Y Z, ⟨MC.assocUnitIso X Y Z⟩, ⟨MC.assocCounitIso X Y Z⟩⟩
  have hb : ∀ {c : C} (l : TwoHalfBraiding MC c), Bicategory.IsEquivalence (l.app x) := fun l => by
    obtain ⟨e, he⟩ := l.isEquivalence x
    rw [TwoHalfBraiding.app, ← he]
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩
  obtain ⟨f, ⟨η⟩, ⟨ε⟩⟩ := (ha a b x).comp <|
    (SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (.id a) (hb k)).comp <|
    (show Bicategory.IsEquivalence (MC.assocInvApp a x b) from
      ⟨MC.assocApp a x b, ⟨(MC.assocCounitIso a x b).symm⟩, ⟨(MC.assocUnitIso a x b).symm⟩⟩).comp <|
    (SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (hb h) (.id b)).comp (ha x a b)
  exact ⟨.mkOfAdjointifyCounit η ε, rfl⟩

end FurtherProofs.EmergentFermions

end

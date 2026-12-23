/-
The pentagon of composites of four module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.Trivialised
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AssociatorNaturality

/-!
# The pentagon of composites of module 2-functors

A composite of four module 2-functors is rebracketed from the right to the left in two steps or in
three. Both ways agree.

* `HigherFusion.ModuleTwoFunctor.assocInvThree`, `HigherFusion.ModuleTwoFunctor.assocInvTwo`: the
  two ways.
* `HigherFusion.ModuleTwoFunctor.pentagonInvIso`: they agree.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄ w₅ v₅ u₅ w₆ v₆ u₆

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

/-- The change that a comparison reads as may be rewritten. -/
theorem IsChange.congr {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {T : Q ⥤ᵖ Q} {o o' : Q}
    {χ χ' : T.obj o ⟶ o'} {t₀ : o ⟶ o} {t₁ : o' ⟶ o'} {κ : χ ≫ t₁ ⟶ T.map t₀ ≫ χ'} {e e' : χ ⟶ χ'}
    {u₀ : t₀ ≅ 𝟙 o} {u₁ : t₁ ≅ 𝟙 o'} (h : IsChange T κ e u₀ u₁) (he : e = e') :
    IsChange T κ e' u₀ u₁ :=
  he ▸ h

end HigherFusion

namespace HigherFusion.ModuleTwoFunctor

section Plain

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] {R : Type u₂} [Bicategory.{w₂, v₂} R]
  {S : Type u₃} [Bicategory.{w₃, v₃} S] (G : D ⥤ᵖ R) (K : R ⥤ᵖ S)

/-- Rebracketing the comparisons of four composites in both ways. -/
theorem core_pentagonInv {o : S} {r : R} {d₀ d₁ d₂ : D} (h : o ⟶ K.obj r) (g : r ⟶ G.obj d₀)
    (f : d₀ ⟶ d₁) (p : d₁ ⟶ d₂) :
    ((α_ h (K.map g) (K.map (G.map f))).hom ≫ h ◁ (K.mapComp g (G.map f)).inv) ▷ K.map (G.map p) ≫
        ((α_ h (K.map (g ≫ G.map f)) (K.map (G.map p))).hom ≫
          h ◁ (K.mapComp (g ≫ G.map f) (G.map p)).inv) ≫
        h ◁ K.map₂ ((α_ g (G.map f) (G.map p)).hom ≫ g ◁ (G.mapComp f p).inv) =
      ((α_ (h ≫ K.map g) (K.map (G.map f)) (K.map (G.map p))).hom ≫
          (h ≫ K.map g) ◁ ((K.mapComp (G.map f) (G.map p)).inv ≫ K.map₂ (G.mapComp f p).inv)) ≫
        (α_ h (K.map g) (K.map (G.map (f ≫ p)))).hom ≫ h ◁ (K.mapComp g (G.map (f ≫ p))).inv := by
  simp only [K.map₂_comp, K.map₂_whisker_left, K.map₂_associator, Category.assoc,
    Bicategory.whiskerLeft_comp, comp_whiskerRight, whiskerLeft_inv_hom_assoc]
  have e : (h ◁ (K.mapComp g (G.map f)).inv) ▷ K.map (G.map p) ≫
      (α_ h (K.map (g ≫ G.map f)) (K.map (G.map p))).hom ≫
        h ◁ (K.mapComp g (G.map f)).hom ▷ K.map (G.map p) = (α_ _ _ _).hom := by
    rw [whisker_assoc]
    simp [← Bicategory.whiskerLeft_comp, ← comp_whiskerRight]
  rw [reassoc_of% e]
  bicategory

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P] {Q : Type u₅} [Bicategory.{w₅, v₅} Q]
  {S : Type u₆} [Bicategory.{w₆, v₆} S]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  {R : ModuleTwoCategory MC Q} {Z : ModuleTwoCategory MC S}
  (E : ModuleTwoFunctor A B) (F : ModuleTwoFunctor B D) (G : ModuleTwoFunctor D R)
  (K : ModuleTwoFunctor R Z)

/-- Rebracketing a composite of four in three steps. -/
abbrev assocInvThree : E.comp (F.comp (G.comp K)) ⟶ ((E.comp F).comp G).comp K :=
  preTransformation E (assocTransformationInv F G K : F.comp (G.comp K) ⟶ (F.comp G).comp K) ≫
    (assocTransformationInv E (F.comp G) K :
      E.comp ((F.comp G).comp K) ⟶ (E.comp (F.comp G)).comp K) ≫
    postTransformation (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) K

/-- Rebracketing a composite of four in two steps. -/
abbrev assocInvTwo : E.comp (F.comp (G.comp K)) ⟶ ((E.comp F).comp G).comp K :=
  (assocTransformationInv E F (G.comp K) :
      E.comp (F.comp (G.comp K)) ⟶ (E.comp F).comp (G.comp K)) ≫
    (assocTransformationInv (E.comp F) G K :
      (E.comp F).comp (G.comp K) ⟶ ((E.comp F).comp G).comp K)

/-- **Both ways to rebracket a composite of four module 2-functors agree.** -/
def pentagonInvIso : assocInvThree E F G K ≅ assocInvTwo E F G K :=
  isoMk (Pseudofunctor.StrongTrans.isoMk
    (fun a => trivComp (Iso.refl _) (trivComp (Iso.refl _) (trivMap K.toPseudofunctor
      (Iso.refl (𝟙 (G.obj (F.obj (E.obj a))))))) ≪≫
        (trivComp (Iso.refl _) (Iso.refl (𝟙 (K.obj (G.obj (F.obj (E.obj a))))))).symm)
    fun {a b} f => by
      let θ : F.comp (G.comp K) ⟶ (F.comp G).comp K := assocTransformationInv F G K
      let φ : E.comp ((F.comp G).comp K) ⟶ (E.comp (F.comp G)).comp K :=
        assocTransformationInv E (F.comp G) K
      let ψ : E.comp (F.comp G) ⟶ (E.comp F).comp G := assocTransformationInv E F G
      let θ' : E.comp (F.comp (G.comp K)) ⟶ (E.comp F).comp (G.comp K) :=
        assocTransformationInv E F (G.comp K)
      let φ' : (E.comp F).comp (G.comp K) ⟶ ((E.comp F).comp G).comp K :=
        assocTransformationInv (E.comp F) G K
      have e₁ := naturality_comp_eq_pasteNat (preTransformation E θ).trans
        (φ ≫ postTransformation ψ K).trans f
      have e₂ := naturality_comp_eq_pasteNat φ.trans (postTransformation ψ K).trans f
      have e₃ := naturality_comp_eq_pasteNat θ'.trans φ'.trans f
      have h := IsIdSquare.refl (K.map (G.map (F.map (E.map f))))
      have hK := IsIdSquare.map K.toPseudofunctor (n := ρ_ (G.map (F.map (E.map f))) ≪≫ (λ_ _).symm)
        (IsIdSquare.refl (G.map (F.map (E.map f))))
      let n := ρ_ (K.map (G.map (F.map (E.map f)))) ≪≫ (λ_ _).symm
      have h₁ := IsIdSquare.paste (n := n) (n₂ := pasteNat n _) h
        (IsIdSquare.paste (n := n) (n₂ := K.toPseudofunctor.mapSquare _) h hK)
      have h₂ := IsIdSquare.paste (n := n) (n₂ := n) h h
      have h₃ := IsIdSquare.natural h₁ h₂
      exact aux2_congr (congrArg Iso.hom (e₁.trans (congrArg (pasteNat _) e₂)).symm)
        (congrArg Iso.hom e₃.symm) h₃) fun c m => by
    let θ : F.comp (G.comp K) ⟶ (F.comp G).comp K := assocTransformationInv F G K
    let φ : E.comp ((F.comp G).comp K) ⟶ (E.comp (F.comp G)).comp K :=
      assocTransformationInv E (F.comp G) K
    let ψ : E.comp (F.comp G) ⟶ (E.comp F).comp G := assocTransformationInv E F G
    let θ' : E.comp (F.comp (G.comp K)) ⟶ (E.comp F).comp (G.comp K) :=
      assocTransformationInv E F (G.comp K)
    let φ' : (E.comp F).comp (G.comp K) ⟶ ((E.comp F).comp G).comp K :=
      assocTransformationInv (E.comp F) G K
    let T := Z.toActionData.actLeft c
    have hθ : IsChange T (preTransformation E θ |>.comparison c m).hom
        ((assocχIso F G K c (E.obj m)).symm.hom ▷ K.map (G.map (F.map (E.χApp c m))))
        (Iso.refl (𝟙 _)) (Iso.refl (𝟙 _)) :=
      IsChange.pre (T := T) (y := K.map (G.map (F.map (E.χApp c m)))) (ρ_ _ ≪≫ (λ_ _).symm)
        (IsIdSquare.refl _)
        (Z.toActionData.changed_isChange c (assocχIso F G K c (E.obj m)).symm)
    have hφ : IsChange T (φ.comparison c m).hom _ _ _ :=
      Z.toActionData.changed_isChange c (assocχIso E (F.comp G) K c m).symm
    have hψ : IsChange T (postTransformation ψ K |>.comparison c m).hom
        (K.χApp c (G.obj (F.obj (E.obj m))) ◁ K.map₂ (assocχIso E F G c m).symm.hom)
        (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) (K.map₂Iso (Iso.refl (𝟙 _)) ≪≫ K.mapId _) :=
      IsChange.post (T := T) K.toPseudofunctor (R.toActionData.actLeft c)
        (K.χApp c (G.obj (F.obj (E.obj m)))) (K.χNat (𝟙 c) (𝟙 _)).symm
        (χNat_isChange K c (Iso.refl (𝟙 _)))
        (R.toActionData.changed_isChange c (assocχIso E F G c m).symm)
    have h₁ : IsChange T ((φ ≫ postTransformation ψ K).comparison c m).hom _ _ _ :=
      (hφ.comp hψ).of_eq (comp_comparison_hom' φ (postTransformation ψ K) c m)
    have h₂ : IsChange T ((preTransformation E θ ≫ φ ≫ postTransformation ψ K).comparison c m).hom
        _ _ _ :=
      (hθ.comp h₁).of_eq (comp_comparison_hom' (preTransformation E θ)
        (φ ≫ postTransformation ψ K) c m)
    have h₃ : IsChange T ((θ' ≫ φ').comparison c m).hom _ _ _ :=
      ((Z.toActionData.changed_isChange c (assocχIso E F (G.comp K) c m).symm).comp
        (Z.toActionData.changed_isChange c (assocχIso (E.comp F) G K c m).symm)).of_eq
          (comp_comparison_hom' θ' φ' c m)
    have e := core_pentagonInv G.toPseudofunctor K.toPseudofunctor
      (K.χApp c (G.obj (F.obj (E.obj m)))) (G.χApp c (F.obj (E.obj m))) (F.χApp c (E.obj m))
      (F.map (E.χApp c m))
    have h₄ : IsChange T _ _ _ _ := h₂.congr e
    exact IsChange.mem h₄ h₃

end HigherFusion.ModuleTwoFunctor

end

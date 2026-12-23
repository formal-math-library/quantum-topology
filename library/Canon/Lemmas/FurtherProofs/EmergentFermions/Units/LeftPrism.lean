import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Cells

/-!
# The unit equation with the unit in the first place

If the left cells of a unit `I` satisfy the unit equation for `I, I, C, D` beside one object, then
they satisfy that for `I, B, C, D`. Take the associahedron of `I, I, B, C, D` and cancel the second
`I` at each of its vertices: eight of its faces respect the resulting triangles, hence so does the
ninth.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S}

section Beside

variable {X : M} {r : S.tensorObj X U.unit ⟶ X}

/-- The unit equation for `X, I, B, C`, tensored with `D`. -/
theorem MiddlePrism.tensor {B C : M} {x : MiddleCell U r B}
    {y : MiddleCell U r (S.tensorObj B C)} {n : LeftCell U B C} (h : MiddlePrism π x y n) (D : M) :
    Respects
      (triComp (triPost (tensorTri S (tensorTri S x (λ_ (𝟙 C))) (λ_ (𝟙 D)))
          (S.tensorHom (S.assocApp X B C) (𝟙 D)))
        (triComp (S.tensorNat (S.assocNat (𝟙 X) (U.lApp B) (𝟙 C)) (idNat (𝟙 D))).symm
          (tensorTri S (tensorTri S (λ_ (𝟙 X)) n) (λ_ (𝟙 D)))))
      (triComp (S.tensorNat (firstNat S r B C) (idNat (𝟙 D))).symm
        (tensorTri S y (λ_ (𝟙 D))))
      (S.tensorIso3 (π.app X U.unit B C) (whiskerLeftIso (𝟙 D) (λ_ (𝟙 D)))).hom :=
  (respects_tensorIso3 S h (respects_unit D)).of_carries
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_symm S _ _).comp (Carries.refl _))

variable {m : ∀ B, MiddleCell U r B}

/-- Natural middle cells respect the naturality cells of the associator in the last variable. -/
theorem MiddleNatural.respects (hm : MiddleNatural m) {Y Y' : M} (f : Y ⟶ Y') :
    Respects
      (triComp (triPost (m Y) (S.tensorHom (𝟙 X) f)) (S.tensorNat (idNat (𝟙 X)) (U.lNat f)))
      (triComp (S.tensorNat (idNat r).symm (idNat f)) (m Y')) (lastNat S X U.unit f).symm.hom := by
  have h := hm f
  unfold SquareComm at h
  unfold Respects
  simp only [triComp, triPost, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, h]
  simp [pasteNat]

variable {n : ∀ B C, LeftCell U B C}

/-- The unit equation for `I, B, C, D`, tensored with `X`. -/
theorem respects_inner_of_middlePrism (hπ : π.Associahedron) (hm : MiddleNatural m)
    (h : ∀ B C, MiddlePrism π (m B) (m (S.tensorObj B C)) (n B C)) (B C D : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 X)) (tensorTri S (n B C) (λ_ (𝟙 D))))
          (S.tensorHom (𝟙 X) (S.assocApp B C D)))
        (triComp (triPost (tensorTri S (λ_ (𝟙 X)) (n (S.tensorObj B C) D))
          (S.tensorHom (𝟙 X) (S.assocApp B C D)))
          (S.tensorNat (idNat (𝟙 X)) (U.lNat (S.assocApp B C D)))))
      (triComp (S.tensorNat (idNat (𝟙 X)) (firstNat S (U.lApp B) C D)).symm
        (tensorTri S (λ_ (𝟙 X)) (n B (S.tensorObj C D))))
      (S.tensorIso3 (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X))) (π.app U.unit B C D)).hom := by
  have F₁ := (((h B C).tensor D).post (S.assocApp X (S.tensorObj B C) D)).post
    (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have F₂ := Respects.post (h (S.tensorObj B C) D) (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have S₃ := hm.respects (S.assocApp B C D)
  have F₃ := respects_of_squareComm (pentagonator_first π r B C D)
  have S₁ := (respects_assocNat S (λ_ (𝟙 X)) (n B C) (λ_ (𝟙 D))).post
    (S.tensorHom (𝟙 X) (S.assocApp B C D))
  have F₄ := respects_of_squareComm (pentagonator_second π X (U.lApp B) C D)
  have S₂ := (respects_firstNat S (m B) C D).post (S.assocApp X B (S.tensorObj C D))
  have F₆ := h B (S.tensorObj C D)
  simp only [triPost_triComp] at F₁ F₂ S₁ S₂
  replace S₂ := S₂.of_carries ((carries_turn _ (π.app X B C D)).comp (Carries.trans _ _))
    ((Carries.trans _ _).comp (Carries.refl _))
  rw [tensorNat_symm (idNat r), Iso.symm_symm_eq] at F₃
  have he : IsEquivalence (S.tensorHom (S.tensorHom (S.assocApp X U.unit B) (𝟙 C)) (𝟙 D) ≫
      S.tensorHom (S.assocApp X (S.tensorObj U.unit B) C) (𝟙 D) ≫
      S.assocApp X (S.tensorObj (S.tensorObj U.unit B) C) D) := by
    have ha (X Y Z : M) : IsEquivalence (S.assocApp X Y Z) :=
      isEquivalence_app S.associator ((X, Y), Z)
    have hD {X Y : M} {f : X ⟶ Y} (hf : IsEquivalence f) (Z : M) :
        IsEquivalence (S.tensorHom f (𝟙 Z)) :=
      SymBicatGeneral.isEquivalence_tensorHom S hf (isEquivalence_id Z)
    exact (hD (hD (ha _ _ _) C) D).comp ((hD (ha _ _ _) D).comp (ha _ _ _))
  exact (associahedron_pasting hπ X U.unit B C D).respects_inner
    (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence he) F₁ F₂ S₃ F₃ S₁ F₄ S₂ F₆

end Beside

/-- **The unit equation for `I, B, C, D`** follows from that for `I, I, C, D` and the
associahedron. -/
theorem leftPrism_of_middlePrism {r : S.tensorObj U.unit U.unit ⟶ U.unit}
    {β : ∀ B, MiddleCell U r B} (hβ : MiddleNatural β) {n : ∀ A B, LeftCell U A B}
    (hπ : π.Associahedron)
    (h : ∀ C D, MiddlePrism π (β C) (β (S.tensorObj C D)) (n C D)) (B C D : M) :
    LeftPrism π (n B C) (n (S.tensorObj B C) D) (n B (S.tensorObj C D)) := by
  refine respects_of_tensorIso3 S (fun _ _ => left_faithful U (λ_ (𝟙 U.unit))) ?_
    ((respects_inner_of_middlePrism hπ hβ h B C D).of_carries_back
      ((carries_tensorTri_triPost S _ _ _ _).comp ((carries_tensorTri_triPost S _ _ _ _).comp
        (carries_tensorTri_square S _ _)))
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

end FurtherProofs.EmergentFermions

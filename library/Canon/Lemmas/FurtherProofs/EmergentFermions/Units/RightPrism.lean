import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.LeftPrism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.NaturalTriangles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.PastingFaces

/-!
# The unit equation with the unit in the third place

Let the middle and left cells of a unit `I` satisfy the unit equation for `A, I, C, D`, and let its
right cells be the solutions of that for `A, B, I, I`. Then they satisfy the unit equation for
`A, B, I, D`. Take the associahedron of `A, B, I, I, D` and cancel the first `I` at each of its
vertices: eight of its faces respect the resulting triangles, hence so does the ninth, which is the
equation for `A, B, I, I ⊗ D`. By naturality it holds for every object equivalent to `I ⊗ D`.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S}

/-- The unit equation for `A, B, I, D`, tensored with `Y`. -/
theorem RightPrism.tensor {A B D : M} {ρ : RightCell U A B} {m : MiddleCell U (U.rApp B) D}
    {m' : MiddleCell U (U.rApp (S.tensorObj A B)) D} (h : RightPrism π ρ m m') (Y : M) :
    Respects
      (triComp (triPost (tensorTri S (tensorTri S ρ (λ_ (𝟙 D))) (λ_ (𝟙 Y)))
          (S.tensorHom (S.assocApp A B D) (𝟙 Y)))
        (triComp (S.tensorNat (S.assocNat (𝟙 A) (U.rApp B) (𝟙 D)) (idNat (𝟙 Y))).symm
          (tensorTri S (tensorTri S (λ_ (𝟙 A)) m) (λ_ (𝟙 Y)))))
      (triComp (triPost (tensorTri S m' (λ_ (𝟙 Y))) (S.tensorHom (S.assocApp A B D) (𝟙 Y)))
        (S.tensorNat (lastNat S A B (U.lApp D)) (idNat (𝟙 Y))).symm)
      (S.tensorIso3 (π.app A B U.unit D) (whiskerLeftIso (𝟙 Y) (λ_ (𝟙 Y)))).hom := by
  refine (respects_tensorIso3 S h ?_).of_carries
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ (idNat (𝟙 Y))).comp (Carries.refl _)))
    ((carries_tensorTri_triPost S _ _ _ _).comp (carries_tensorTri_symm S _ (idNat (𝟙 Y))))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The unit equation for `X, I, B, C`, tensored with `A` on the left. -/
theorem MiddlePrism.tensorLeft {X B C : M} {r : S.tensorObj X U.unit ⟶ X} {x : MiddleCell U r B}
    {y : MiddleCell U r (S.tensorObj B C)} {n : LeftCell U B C} (h : MiddlePrism π x y n) (A : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 A)) (tensorTri S x (λ_ (𝟙 C))))
          (S.tensorHom (𝟙 A) (S.assocApp X B C)))
        (triComp (S.tensorNat (idNat (𝟙 A)) (S.assocNat (𝟙 X) (U.lApp B) (𝟙 C))).symm
          (tensorTri S (λ_ (𝟙 A)) (tensorTri S (λ_ (𝟙 X)) n))))
      (triComp (S.tensorNat (idNat (𝟙 A)) (firstNat S r B C)).symm (tensorTri S (λ_ (𝟙 A)) y))
      (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app X U.unit B C)).hom :=
  (respects_tensorIso3 S (respects_unit A) h).of_carries
    ((carries_tensorTri_triPost S _ _ _ _).comp
      ((carries_tensorTri_symm S _ _).comp (Carries.refl _)))
    ((carries_tensorTri_symm S _ _).comp (Carries.refl _))

variable {n : ∀ A B, LeftCell U A B} {m : ∀ A B, MiddleCell U (U.rApp A) B}
  {ρ : ∀ A B, RightCell U A B}

/-- The unit equation for `A, B, I, I ⊗ D`. -/
theorem rightPrism_unit_tensor (hπ : π.Associahedron)
    (h₂ : ∀ A C D, MiddlePrism π (m A C) (m A (S.tensorObj C D)) (n C D))
    (h : ∀ A B, RightPrism π (ρ A B) (m B U.unit) (m (S.tensorObj A B) U.unit)) (A B D : M) :
    RightPrism π (ρ A B) (m B (S.tensorObj U.unit D))
      (m (S.tensorObj A B) (S.tensorObj U.unit D)) := by
  have F₁ := (((h A B).tensor D).post (S.assocApp A (S.tensorObj B U.unit) D)).post
    (S.tensorHom (𝟙 A) (S.assocApp B U.unit D))
  have F₂ := respects_of_squareComm (pentagonator_third π A B (U.lApp U.unit) D)
  have S₃ := (respects_lastNat S (n U.unit D) A B).inverse
  have F₃ := Respects.post (h₂ (S.tensorObj A B) U.unit D) (S.assocApp A B (S.tensorObj U.unit D))
  have S₁ := (respects_assocNat S (λ_ (𝟙 A)) (m B U.unit) (λ_ (𝟙 D))).post
    (S.tensorHom (𝟙 A) (S.assocApp B U.unit D))
  have F₅ := (h₂ B U.unit D).tensorLeft A
  have F₄ := respects_of_squareComm (pentagonator_second π A (U.rApp B) U.unit D)
  have S₂ := (respects_firstNat S (ρ A B) U.unit D).post (S.assocApp A B (S.tensorObj U.unit D))
  simp only [triPost_triComp] at F₁ F₃ S₁ S₂
  replace F₃ := F₃.of_carries
    ((carries_turn _ (π.app A B U.unit D)).comp ((Carries.trans _ _).comp (Carries.refl _)))
    ((Carries.trans _ _).comp (Carries.refl _))
  replace S₂ := S₂.of_carries ((carries_turn _ (π.app A B U.unit D)).comp (Carries.trans _ _))
    ((Carries.trans _ _).comp (Carries.refl _))
  exact (associahedron_pasting hπ A B U.unit U.unit D).respects_last
    (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
      (isEquivalence_app S.associator ((S.tensorObj (S.tensorObj A B) U.unit, U.unit), D)))
    F₁ F₂ S₃ F₃ S₁ F₅ F₄ S₂

/-- **The unit equation for `A, B, I, D`** follows from that for `A, B, I, I`, those for
`A, I, C, D` and the associahedron. -/
theorem rightPrism_of_middlePrism
    (hm : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (m A' B').hom ≫
          (S.tensorNat (U.rNat f) (idNat g)).hom =
        (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
          (m A B).hom ▷ S.tensorHom f g)
    (hρ : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
      S.tensorHom (S.tensorHom f g) (𝟙 U.unit) ◁ (ρ A' B').hom ≫
          (U.rNat (S.tensorHom f g)).hom =
        (pasteNat (S.assocNat f g (𝟙 U.unit)) (S.tensorNat (idNat f) (U.rNat g))).hom ≫
          (ρ A B).hom ▷ S.tensorHom f g)
    (hπ : π.Associahedron)
    (h₂ : ∀ A C D, MiddlePrism π (m A C) (m A (S.tensorObj C D)) (n C D))
    (h : ∀ A B, RightPrism π (ρ A B) (m B U.unit) (m (S.tensorObj A B) U.unit)) (A B D : M) :
    RightPrism π (ρ A B) (m B D) (m (S.tensorObj A B) D) := by
  refine (rightPrism_unit_tensor hπ h₂ h A B D).of_natural (a := 𝟙 A) (b := 𝟙 B) (g := U.lApp D)
    ?_ (hρ _ _) (hm _ _) (hm _ _)
  have hT {X X' Y Y' : M} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsEquivalence f)
      (hg : IsEquivalence g) : IsEquivalence (S.tensorHom f g) :=
    SymBicatGeneral.isEquivalence_tensorHom S hf hg
  exact hT (hT (hT (isEquivalence_id A) (isEquivalence_id B)) (isEquivalence_id _))
    (isEquivalence_app U.leftUnitor D)

end FurtherProofs.EmergentFermions

/-
The unit equation of a tensor product with the unit in the second place.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.LeftPrism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.NaturalTriangles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.PastingFaces

/-!
# The unit equation with the unit in the second place

Let `I` be a unit of an associative tensor product whose left cells satisfy the unit equation for
`I, B, C, D`. If middle cells beside an object `A` satisfy the unit equation for `A, I, I, D`, then
they satisfy that for `A, I, C, D`. Take the associahedron of `A, I, I, C, D` and cancel the first
`I` at each of its vertices: all faces but the one at `A, I, I ⊗ C, D` respect the resulting
triangles, hence so does that one, and `I ⊗ C` is equivalent to `C`.

## Main results

* `FurtherProofs.EmergentFermions.middlePrism_tensor`: the unit equation for `A, I, B ⊗ C, D`.
* `FurtherProofs.EmergentFermions.middlePrism_of_leftPrism`: that for `A, I, C, D`.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {π : Pentagonator S}

/-- The unit equation for `I, B, C, D`, tensored with `A`. -/
theorem LeftPrism.tensor {B C D : M} {n : LeftCell U B C} {n' : LeftCell U (S.tensorObj B C) D}
    {n'' : LeftCell U B (S.tensorObj C D)} (h : LeftPrism π n n' n'') (A : M) :
    Respects
      (triComp (triPost (tensorTri S (λ_ (𝟙 A)) (tensorTri S n (λ_ (𝟙 D))))
          (S.tensorHom (𝟙 A) (S.assocApp B C D)))
        (triComp (triPost (tensorTri S (λ_ (𝟙 A)) n') (S.tensorHom (𝟙 A) (S.assocApp B C D)))
          (S.tensorNat (idNat (𝟙 A)) (U.lNat (S.assocApp B C D)))))
      (triComp (S.tensorNat (idNat (𝟙 A)) (firstNat S (U.lApp B) C D)).symm
        (tensorTri S (λ_ (𝟙 A)) n''))
      (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app U.unit B C D)).hom := by
  refine (respects_tensorIso3 S ?_ h).of_carries
    ((carries_tensorTri_triPost S (λ_ (𝟙 A)) _ (𝟙 A) _).comp
      ((carries_tensorTri_triPost S (λ_ (𝟙 A)) _ (𝟙 A) _).comp
        (carries_tensorTri_square S (idNat (𝟙 A)) _)))
    ((carries_tensorTri_symm S (idNat (𝟙 A)) _).comp (Carries.refl _))
  simp only [Respects, triComp, triPost, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv]
  bicategory

variable {n : ∀ A B, LeftCell U A B}

/-- **The unit equation for `A, I, B ⊗ C, D`** follows from those for `A, I, B, C` and
`A, I, B, C ⊗ D` and from that for `I, B, C, D`. -/
theorem middlePrism_tensor (hπ : π.Associahedron) {A B C D : M} {r : S.tensorObj A U.unit ⟶ A}
    {m : ∀ B, MiddleCell U r B} (hm : MiddleNatural m)
    (h₁ : LeftPrism π (n B C) (n (S.tensorObj B C) D) (n B (S.tensorObj C D)))
    {x : MiddleCell U r B} (h₂ : MiddlePrism π x (m (S.tensorObj B C)) (n B C))
    (h₃ : MiddlePrism π x (m (S.tensorObj B (S.tensorObj C D))) (n B (S.tensorObj C D))) :
    MiddlePrism π (m (S.tensorObj B C)) (m (S.tensorObj (S.tensorObj B C) D))
      (n (S.tensorObj B C) D) := by
  have F₁ := ((h₂.tensor D).post (S.assocApp A (S.tensorObj B C) D)).post
    (S.tensorHom (𝟙 A) (S.assocApp B C D))
  have S₃ := hm.respects (S.assocApp B C D)
  have F₃ := respects_of_squareComm (pentagonator_first π r B C D)
  have S₁ := (respects_assocNat S (λ_ (𝟙 A)) (n B C) (λ_ (𝟙 D))).post
    (S.tensorHom (𝟙 A) (S.assocApp B C D))
  have F₄ := respects_of_squareComm (pentagonator_second π A (U.lApp B) C D)
  have S₂ := (respects_firstNat S x C D).post (S.assocApp A B (S.tensorObj C D))
  simp only [triPost_triComp] at F₁ S₁ S₂
  replace S₂ := S₂.of_carries ((carries_turn _ (π.app A B C D)).comp (Carries.trans _ _))
    ((Carries.trans _ _).comp (Carries.refl _))
  rw [tensorNat_symm (idNat r), Iso.symm_symm_eq] at F₃
  have he : IsEquivalence (S.tensorHom (S.assocApp (S.tensorObj A U.unit) B C) (𝟙 D)) :=
    SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_app S.associator ((_, B), C))
      (isEquivalence_id D)
  have h := (associahedron_pasting hπ A U.unit B C D).respects_second
    (SymBicatGeneral.whiskerLeft_injective_of_isEquivalence he) F₁ S₃ F₃ S₁ (h₁.tensor A) F₄ S₂ h₃
  simp only [← triPost_triComp] at h
  exact h.of_post (SymBicatGeneral.isEquivalence_tensorHom S (isEquivalence_id A)
    (isEquivalence_app S.associator ((B, C), D)))

variable {m : ∀ A B, MiddleCell U (U.rApp A) B}
  (hn : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (n A' B').hom ≫
        (S.tensorNat (U.lNat f) (idNat g)).hom =
      (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
        (n A B).hom ▷ S.tensorHom f g)
  {e : ∀ A, MiddleCell U (U.rApp A) U.unit}
  (hm : ∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
    S.tensorHom (S.tensorHom f (𝟙 U.unit)) g ◁ (m A' B').hom ≫
        (S.tensorNat (U.rNat f) (idNat g)).hom =
      (pasteNat (S.assocNat f (𝟙 U.unit) g) (S.tensorNat (idNat f) (U.lNat g))).hom ≫
        (m A B).hom ▷ S.tensorHom f g)

include hm in
/-- Middle cells that are natural in both objects are natural in the second one. -/
theorem middleNatural_of_natural (A : M) : MiddleNatural (m A) := by
  intro B B' f
  have s₁ := legsComm_lastNat S f (Iso.refl (𝟙 A)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_refl (S.tensorNat (idNat (𝟙 A)) (U.lNat f))
  have t := legsComm_tensorNat S (legsComm_rNat_id A (U := U)) (legsComm_refl (idNat f))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t
  exact SquareComm.of_legsComm_iso _ (Iso.refl _) (s₁.pasteNat s₂) t (hm (𝟙 A) f)

include hn hm in
/-- **The unit equation for `A, I, C, D`** follows from those for `A, I, I, D` and `I, B, C, D`. -/
theorem middlePrism_of_leftPrism (hπ : π.Associahedron)
    (h₁ : ∀ B C D, LeftPrism π (n B C) (n (S.tensorObj B C) D) (n B (S.tensorObj C D)))
    (h : ∀ A D, MiddlePrism π (e A) (m A (S.tensorObj U.unit D)) (n U.unit D)) (A C D : M) :
    MiddlePrism π (m A C) (m A (S.tensorObj C D)) (n C D) := by
  have ht {X X' Y Y' : M} {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : IsEquivalence f) (hg : IsEquivalence g) :
      IsEquivalence (S.tensorHom f g) := SymBicatGeneral.isEquivalence_tensorHom S hf hg
  exact (middlePrism_tensor hπ (middleNatural_of_natural hm A) (h₁ U.unit C D) (h A C)
    (h A (S.tensorObj C D))).of_natural (a := 𝟙 A) (f := U.lApp C) (g := 𝟙 D) (U.rNat (𝟙 A))
      (ht (ht (ht (isEquivalence_id A) (isEquivalence_id U.unit))
        (isEquivalence_app U.leftUnitor C)) (isEquivalence_id D))
      (hm (𝟙 A) (U.lApp C)) (hm (𝟙 A) (S.tensorHom (U.lApp C) (𝟙 D))) (hn (U.lApp C) (𝟙 D))

end FurtherProofs.EmergentFermions

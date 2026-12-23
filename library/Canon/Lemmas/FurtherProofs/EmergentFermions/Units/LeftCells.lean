import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Triangles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.SolvedTriangles
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.TensorTriangles

/-!
# The left cells of a unit

Let `I` be a unit object for an associative tensor product, with natural cells between the left
unitor beside `I` and the right unitor at `I`. The unit equation for `I, I, C, D` has exactly one
solution for the cell between the left unitor at `C ⊗ D` and that at `C`, beside `D`. These
solutions are natural.

## Main results

* `FurtherProofs.EmergentFermions.exists_leftCells`: the left cells.
-/

universe w v u

open CategoryTheory Bicategory Checks.MonoidalBicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- Middle cells that are natural in the second object satisfy the naturality law of 2-unitors at an
identity and a 1-morphism. -/
theorem MiddleNatural.natural {A : M} {m : ∀ B, MiddleCell U (U.rApp A) B} (hm : MiddleNatural m)
    {B B' : M} (f : B ⟶ B') :
    TriNatural (S.assocNat (𝟙 A) (𝟙 U.unit) f) (S.tensorNat (idNat (𝟙 A)) (U.lNat f))
      (S.tensorNat (U.rNat (𝟙 A)) (idNat f)) (m B) (m B') := by
  have s₁ := legsComm_lastNat S f (Iso.refl (𝟙 A)) (Iso.refl (𝟙 U.unit))
  have s₂ := legsComm_refl (S.tensorNat (idNat (𝟙 A)) (U.lNat f))
  have t := legsComm_tensorNat S (legsComm_rNat_id A (U := U)) (legsComm_refl (idNat f))
  simp only [tensorHomIso_refl, Iso.refl_trans] at s₁ t
  exact SquareComm.of_legsComm_iso (S.tensorHomIso (S.tensorIdIso A U.unit) (Iso.refl f)).symm
    (Iso.refl _) (LegsComm.inv _ (Iso.refl _) (s₁.pasteNat s₂)) (LegsComm.inv _ (Iso.refl _) t)
    (hm f)

/-- **Left cells exist**, natural in both objects, with the unit equation at `I, I, C, D` for given
middle cells at the unit. -/
theorem exists_leftCells (β : ∀ B, MiddleCell U (U.rApp U.unit) B) (hβ : MiddleNatural β)
    (π : Pentagonator S) :
    ∃ n : ∀ A B, LeftCell U A B,
      (∀ {A B A' B' : M} (f : A ⟶ A') (g : B ⟶ B'),
        S.tensorHom (S.tensorHom (𝟙 U.unit) f) g ◁ (n A' B').hom ≫
            (S.tensorNat (U.lNat f) (idNat g)).hom =
          (pasteNat (S.assocNat (𝟙 U.unit) f g) (U.lNat (S.tensorHom f g))).hom ≫
            (n A B).hom ▷ S.tensorHom f g) ∧
      ∀ C D, MiddlePrism π (β C) (β (S.tensorObj C D)) (n C D) := by
  have ha (X Y Z : M) : Bicategory.IsEquivalence (S.assocApp X Y Z) :=
    Bicategory.isEquivalence_app S.associator ((X, Y), Z)
  have ha' (X Y Z W : M) : Bicategory.IsEquivalence (S.tensorHom (S.assocApp X Y Z) (𝟙 W)) :=
    SymBicatGeneral.isEquivalence_tensorHom S (ha X Y Z) (.id W)
  have key (C D : M) : ∃ n : LeftCell U C D, MiddlePrism π (β C) (β (S.tensorObj C D)) n := by
    obtain ⟨χ, hχ⟩ := exists_respects_triComp (ha' U.unit U.unit C D)
      (π.app U.unit U.unit C D).symm
      (triComp (firstNat S (U.rApp U.unit) C D).symm (β (S.tensorObj C D)))
      (triPost (tensorTri S (β C) (λ_ (𝟙 D))) (S.assocApp U.unit C D))
    obtain ⟨ω, rfl⟩ := exists_triComp_eq (ha U.unit (S.tensorObj U.unit C) D)
      (S.assocNat (𝟙 U.unit) (U.lApp C) (𝟙 D)).symm χ
    obtain ⟨n, rfl⟩ := exists_tensorTri_left U ω
    exact ⟨n, hχ.inverse⟩
  choose n hn using key
  refine ⟨n, fun {A B A' B'} f g => ?_, hn⟩
  have h₁ := ((hβ.natural f).tensor S (triNatural_unit g)).post (S.assocNat (𝟙 U.unit) f g)
  have h₂ : TriNatural _ _ _ (S.assocNat (𝟙 U.unit) (U.lApp A) (𝟙 B)).symm
      (S.assocNat (𝟙 U.unit) (U.lApp A') (𝟙 B')).symm :=
    S.assocNat_inv_squareComm (idNat (𝟙 U.unit)) (U.lNat f) (idNat g)
  have H := TriNatural.of_respects_triComp (ha' _ _ _ _)
    (π.app_inv_squareComm (𝟙 U.unit) (𝟙 U.unit) f g)
    ((triNatural_firstNat S (U.rNat (𝟙 U.unit)) f g).comp (hβ.natural (S.tensorHom f g))) h₁
    (hn A B).inverse (hn A' B').inverse
  exact TriNatural.of_tensor_left (TriNatural.of_respects_triComp (σ := Iso.refl _)
    (σ' := Iso.refl _) (ha _ _ _) (SquareComm.refl _) H h₂ (Respects.refl _) (Respects.refl _))

end FurtherProofs.EmergentFermions

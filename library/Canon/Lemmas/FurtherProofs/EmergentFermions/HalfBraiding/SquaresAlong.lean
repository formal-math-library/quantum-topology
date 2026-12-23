/-
The squares between two half-braidings at isomorphic equivalences are conjugate.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.OverFamily

/-!
# Squares between half-braidings at isomorphic equivalences

Squares that put a half-braiding over another one along a monoidal homomorphism are given at all
1-morphisms into values of the homomorphism. If they are natural, then the squares at two isomorphic
equivalences are conjugate.

## Main results

* `HigherFusion.SquaresNatural.squareComm`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {D : Type u₂} [Bicategory.{w₂, v₂} D] {F : A ⥤ᵖ D}
  {z z' w : D} {X Y Z : A} {e e' : z ⟶ F.obj X} {e₁ e₁' : z' ⟶ F.obj Y} {e₂ e₂' : w ⟶ F.obj Z}
  {u : z ⟶ z'} {v : z' ⟶ w} {p : X ⟶ Y} {q : Y ⟶ Z}

/-- 2-morphisms between the ends that commute with two squares commute with their composite. -/
theorem compOver_squareComm {n : u ≫ e₁ ≅ e ≫ F.map p} {n' : u ≫ e₁' ≅ e' ≫ F.map p}
    {m : v ≫ e₂ ≅ e₁ ≫ F.map q} {m' : v ≫ e₂' ≅ e₁' ≫ F.map q} {c : e ⟶ e'} {c₁ : e₁ ⟶ e₁'}
    {c₂ : e₂ ⟶ e₂'} (h : SquareComm n n' c c₁) (h' : SquareComm m m' c₁ c₂) :
    SquareComm (F.compOver n m) (F.compOver n' m') c c₂ :=
  (h.sqVPaste h').of_legsComm_iso (Iso.refl _) (F.mapComp p q).symm
    (OverCell.compOver_legsComm n m) (OverCell.compOver_legsComm n' m')

/-- A square is determined by its composite with a square over an equivalence. -/
theorem compOver_injective (hu : Bicategory.IsEquivalence u) (n : u ≫ e₁ ≅ e ≫ F.map p)
    {m m' : v ≫ e₂ ≅ e₁ ≫ F.map q} (h : F.compOver n m = F.compOver n m') : m = m' := by
  obtain ⟨r, -, ⟨ε⟩⟩ := hu
  have h := congrArg Iso.hom h
  simp only [compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at h
  rw [cancel_epi] at h
  exact Iso.ext (eq_of_whiskerLeft ε ((cancel_mono _).1 h))

/-- A square is determined by its composite with a square whose second leg is an equivalence. -/
theorem compOver_injective_left (hq : Bicategory.IsEquivalence (F.map q))
    {n n' : u ≫ e₁ ≅ e ≫ F.map p} (m : v ≫ e₂ ≅ e₁ ≫ F.map q)
    (h : F.compOver n m = F.compOver n' m) : n = n' := by
  obtain ⟨r, ⟨η⟩, -⟩ := hq
  have h := congrArg Iso.hom h
  simp only [compOver, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc] at h
  rw [cancel_epi, cancel_epi, cancel_epi] at h
  exact Iso.ext (eq_of_whiskerRight η.symm ((cancel_mono _).1 h))

end CategoryTheory.Pseudofunctor

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {P : M'} {X : M} {e : P ⟶ H.obj X} {hA : BraidFamily S X}
  {hD : BraidFamily S' P}

/-- Natural squares at two isomorphic equivalences are conjugate. -/
theorem SquaresNatural.squareComm {sq : BraidSquares H e hA hD} {nA : FamilySquares S hA}
    {nD : FamilySquares S' hD} (h : SquaresNatural sq nA nD) {z : M'} {x : M} {i i' : z ⟶ H.obj x}
    (hi : Bicategory.IsEquivalence i) (c : i ≅ i') :
    SquareComm (sq i) (sq i') (H.tensorEndIso (Iso.refl e) c).hom
      (H.tensorEndIso c (Iso.refl e)).hom := by
  have e₀ : ∀ {Q R : M'} {A B : M} (f : Q ⟶ H.obj A) (g : R ⟶ H.obj B),
      (H.tensorEndIso (Iso.refl f) (Iso.refl g)).hom = 𝟙 _ := fun f g => by
    simp [TensorAssociator.tensorHomIso_refl]
  have hn := conjSquare_squareComm (H.toPseudofunctor.idOver i) (Iso.refl i) c
  have hl : SquareComm (H.tensorSquare (H.toPseudofunctor.idOver e) (H.toPseudofunctor.idOver i))
      (H.tensorSquare (H.toPseudofunctor.idOver e) _) (H.tensorEndIso (Iso.refl e) (Iso.refl i)).hom
      (H.tensorEndIso (Iso.refl e) c).hom :=
    SquareComm.whiskerRight (S'.tensorNat_squareComm (SquareComm.refl _) hn) _
  have hr : SquareComm (H.tensorSquare (H.toPseudofunctor.idOver i) (H.toPseudofunctor.idOver e))
      (H.tensorSquare _ (H.toPseudofunctor.idOver e)) (H.tensorEndIso (Iso.refl i) (Iso.refl e)).hom
      (H.tensorEndIso c (Iso.refl e)).hom :=
    SquareComm.whiskerRight (S'.tensorNat_squareComm hn (SquareComm.refl _)) _
  have hm := conjSquare_squareComm (sq i) (H.tensorEndIso (Iso.refl e) c)
    (H.tensorEndIso c (Iso.refl e))
  rw [e₀] at hl hr
  have h₁ := LegsComm.congr_ends (Iso.refl _) _ (Pseudofunctor.compOver_squareComm hl hm)
    (Pseudofunctor.compOver_squareComm (SquareComm.refl (sq i)) hr) (h i i hi _)
  have h₂ := (cancel_mono _).1 (h₁.symm.trans (h i i' hi _))
  have hu := SymBicatGeneral.isEquivalence_tensorHom S' (.id P) (.id z)
  rwa [← Pseudofunctor.compOver_injective hu _ (Iso.ext h₂)]

end HigherFusion

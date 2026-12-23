/-
The monoidality cell of a composite half-braiding is a modification.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# The monoidality cell of a composite half-braiding is a modification

`tensorMonoidality_squareComm`: if monoidality cells of the factors commute with squares over
1-morphisms `p`, `q` of the braided objects, so does `tensorMonoidality`, over `p ⊗ q`.

* At identities this is the law `monoidality_naturality` of a composite half-braiding,
  `tensorMonoidality_natural` and `TwoHalfBraiding.tensorMonoidality_naturality`.
* At identities of the passed objects it says that `tensorCell` of monoidal cells is monoidal,
  `CellMonoidal.tensorCell`, so the tensor product of two 1-morphisms of the centre is monoidal.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (π : Pentagonator S)
  {a b a' b' x y x' y' : M} {h : BraidFamily S a} {k : BraidFamily S b} {h' : BraidFamily S a'}
  {k' : BraidFamily S b'} {p : a ⟶ a'} {q : b ⟶ b'} {g : x ⟶ x'} {g' : y ⟶ y'}

/-- If the monoidality cells of the factors commute with squares over `p` and over `q`, the
monoidality cell of the composite half-braiding commutes with the squares over `p ⊗ q`. -/
theorem tensorMonoidality_squareComm {Rh : ∀ x y, MonoidalityCell S h x y}
    {Rk : ∀ x y, MonoidalityCell S k x y} {Rh' : ∀ x y, MonoidalityCell S h' x y}
    {Rk' : ∀ x y, MonoidalityCell S k' x y}
    {σ₁ : S.tensorHom p g ≫ h' x' ≅ h x ≫ S.tensorHom g p}
    {σ₂ : S.tensorHom p g' ≫ h' y' ≅ h y ≫ S.tensorHom g' p}
    {σ : S.tensorHom p (S.tensorHom g g') ≫ h' (S.tensorObj x' y') ≅
      h (S.tensorObj x y) ≫ S.tensorHom (S.tensorHom g g') p}
    {τ₁ : S.tensorHom q g ≫ k' x' ≅ k x ≫ S.tensorHom g q}
    {τ₂ : S.tensorHom q g' ≫ k' y' ≅ k y ≫ S.tensorHom g' q}
    {τ : S.tensorHom q (S.tensorHom g g') ≫ k' (S.tensorObj x' y') ≅
      k (S.tensorObj x y) ≫ S.tensorHom (S.tensorHom g g') q}
    (hh : SquareComm
      (pasteNat (S.assocNat p g g') (pasteNat σ (S.assocNat g g' p)))
      (pasteNat (S.tensorNat σ₁ (idNat g'))
        (pasteNat (S.assocNat g p g') (S.tensorNat (idNat g) σ₂)))
      (Rh x y).hom (Rh' x' y').hom)
    (hk : SquareComm
      (pasteNat (S.assocNat q g g') (pasteNat τ (S.assocNat g g' q)))
      (pasteNat (S.tensorNat τ₁ (idNat g'))
        (pasteNat (S.assocNat g q g') (S.tensorNat (idNat g) τ₂)))
      (Rk x y).hom (Rk' x' y').hom) :
    SquareComm
      (pasteNat (S.assocNat (S.tensorHom p q) g g')
        (pasteNat (tensorSquare σ τ) (S.assocNat g g' (S.tensorHom p q))))
      (pasteNat (S.tensorNat (tensorSquare σ₁ τ₁) (idNat g'))
        (pasteNat (S.assocNat g (S.tensorHom p q) g')
          (S.tensorNat (idNat g) (tensorSquare σ₂ τ₂))))
      (tensorMonoidality π Rh Rk x y).hom (tensorMonoidality π Rh' Rk' x' y').hom := by
  simp only [tensorMonoidality, tensorFamily, interchangePast, gatherRight, gatherLeft,
    middleAssociators, pentagonLeftIso, pentagonRightIso, TensorAssociator.tensorInterchange,
    TensorAssociator.tensorRightIso3, TensorAssociator.tensorLeftIso3,
    TensorAssociator.whiskerTensorLeft, TensorAssociator.whiskerTensorRight,
    bicategoricalIsoComp, BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, Iso.refl_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
  repeat' first
    | simp only [Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_inv]
    | with_reducible exact SquareComm.refl _
    | with_reducible apply SquareComm.comp
    | with_reducible apply SquareComm.whiskerLeft
    | with_reducible apply SquareComm.whiskerRight
    | with_reducible exact SquareComm.associator_hom _ _ _
    | with_reducible exact SquareComm.associator_inv _ _ _
    | with_reducible exact SquareComm.leftUnitor_hom _
    | with_reducible exact SquareComm.leftUnitor_inv _
    | with_reducible exact SquareComm.rightUnitor_hom _
    | with_reducible exact (SquareComm.rightUnitor_hom _).inv (ρ_ _) (ρ_ _)
    | with_reducible exact leftComp_squareComm _ _
    | with_reducible exact leftComp_inv_squareComm _ _
    | with_reducible exact rightComp_squareComm _ _
    | with_reducible exact rightComp_inv_squareComm _ _
    | with_reducible exact S.tensorator_squareComm _ _ _ _
    | with_reducible exact S.tensorator_inv_squareComm _ _ _ _
    | with_reducible exact S.tensorIdIso_squareComm
    | with_reducible exact S.tensorIdIso_inv_squareComm
    | with_reducible exact S.assocNat_squareComm _ _ _
    | with_reducible exact S.assocNat_inv_squareComm _ _ _
    | with_reducible exact S.assocInvNat_squareComm _ _ _
    | with_reducible exact S.assocInvNat_inv_squareComm _ _ _
    | with_reducible exact S.assocUnitIso_squareComm _ _ _
    | with_reducible exact S.assocUnitIso_inv_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_squareComm _ _ _
    | with_reducible exact S.assocCounitIso_inv_squareComm _ _ _
    | with_reducible exact π.app_squareComm _ _ _ _
    | with_reducible exact π.app_inv_squareComm _ _ _ _
    | with_reducible exact hh
    | with_reducible exact hh.inv _ _
    | with_reducible exact hk
    | with_reducible exact hk.inv _ _
    | with_reducible apply S.tensorHomIso_squareComm
    | with_reducible apply S.tensorHomIso_inv_squareComm

/-- The monoidality cells of a composite half-braiding are a modification. -/
theorem tensorMonoidality_natural {n : FamilySquares S h} {m : FamilySquares S k}
    {Rh : ∀ x y, MonoidalityCell S h x y} {Rk : ∀ x y, MonoidalityCell S k x y}
    (hn : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g')
        (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
      (Rh x y).hom (Rh x' y').hom)
    (hm : SquareComm
      (pasteNat (S.assocNat (𝟙 b) g g')
        (pasteNat (m (S.tensorHom g g')) (S.assocNat g g' (𝟙 b))))
      (pasteNat (S.tensorNat (m g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 b) g') (S.tensorNat (idNat g) (m g'))))
      (Rk x y).hom (Rk x' y').hom) :
    SquareComm
      (pasteNat (S.assocNat (𝟙 (S.tensorObj a b)) g g')
        (pasteNat (tensorFamilySquares n m (S.tensorHom g g'))
          (S.assocNat g g' (𝟙 (S.tensorObj a b)))))
      (pasteNat (S.tensorNat (tensorFamilySquares n m g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 (S.tensorObj a b)) g')
          (S.tensorNat (idNat g) (tensorFamilySquares n m g'))))
      (tensorMonoidality π Rh Rk x y).hom (tensorMonoidality π Rh Rk x' y').hom := by
  have e : ∀ {c d c' d' : M} (f : c ⟶ c') (f' : d ⟶ d'),
      S.tensor.map₂ (𝟙 f ×ₘ 𝟙 f') = 𝟙 (S.tensorHom f f') :=
    fun f f' => S.tensor.map₂_id (f ×ₘ f')
  have h₁ := S.assocNat_legsComm (S.tensorIdIso a b).hom (𝟙 g) (𝟙 g')
  have h₂ := S.assocNat_legsComm (𝟙 g) (S.tensorIdIso a b).hom (𝟙 g')
  have h₃ := S.assocNat_legsComm (𝟙 g) (𝟙 g') (S.tensorIdIso a b).hom
  rw [e] at h₁ h₃
  exact (tensorMonoidality_squareComm π hn hm).of_legsComm_iso
    (S.tensorHomIso (S.tensorHomIso (S.tensorIdIso a b) (Iso.refl g)) (Iso.refl g'))
    (S.tensorHomIso (Iso.refl g) (S.tensorHomIso (Iso.refl g') (S.tensorIdIso a b)))
    (h₁.pasteNat ((legsComm_tensorFamilySquares n m _).pasteNat h₃))
    (LegsComm.pasteNat (S.tensorNat_legs (legsComm_tensorFamilySquares n m g) (LegsComm.idNat _))
      (h₂.pasteNat (S.tensorNat_legs (LegsComm.idNat _) (legsComm_tensorFamilySquares n m g'))))

/-- The tensor product of monoidal cells is monoidal. -/
theorem CellMonoidal.tensorCell {Rh : ∀ x y, MonoidalityCell S h x y}
    {Rk : ∀ x y, MonoidalityCell S k x y} {Rh' : ∀ x y, MonoidalityCell S h' x y}
    {Rk' : ∀ x y, MonoidalityCell S k' x y} {γ : CellOver S h h' p} {δ : CellOver S k k' q}
    (hγ : CellMonoidal Rh Rh' γ) (hδ : CellMonoidal Rk Rk' δ) :
    CellMonoidal (tensorMonoidality π Rh Rk) (tensorMonoidality π Rh' Rk')
      (HigherFusion.tensorCell γ δ) := by
  intro x y
  have e : cellAtTensor (HigherFusion.tensorCell γ δ) x y =
      tensorSquare (cellAtTensor γ x y) (cellAtTensor δ x y) := by
    have h₁ := legsComm_cellAtTensor γ x y
    have h₂ := legsComm_cellAtTensor δ x y
    have h₃ := legsComm_cellAtTensor (HigherFusion.tensorCell γ δ) x y
    have h₄ := legsComm_tensorSquare (𝟙 p) (𝟙 q) (S.tensorIdIso x y).inv h₁ h₂
    have e₀ : S.tensor.map₂ (𝟙 p ×ₘ 𝟙 q) = 𝟙 (S.tensorHom p q) := S.tensor.map₂_id (p ×ₘ q)
    rw [e₀] at h₄
    exact LegsComm.unique (S.tensorHomIso (Iso.refl _) (S.tensorIdIso x y).symm)
      (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl _)) h₃ h₄
  exact e ▸ tensorMonoidality_squareComm π (hγ x y) (hδ x y)

/-- The composite of two half-braidings satisfies the law `monoidality_naturality`. -/
theorem TwoHalfBraiding.tensorMonoidality_naturality {C : MonoidalBicategory M}
    (h : TwoHalfBraiding C a) (k : TwoHalfBraiding C b) (g : x ⟶ x') (g' : y ⟶ y') :
    C.tensorHom (C.tensorHom (𝟙 (C.tensorObj a b)) g) g' ◁
          (tensorMonoidality C.pentagonator h.monoidality k.monoidality x' y').hom ≫
        (pasteNat (C.tensorNat (tensorFamilySquares h.squares k.squares g) (idNat g'))
          (pasteNat (C.assocNat g (𝟙 (C.tensorObj a b)) g')
            (C.tensorNat (idNat g) (tensorFamilySquares h.squares k.squares g')))).hom =
      (pasteNat (C.assocNat (𝟙 (C.tensorObj a b)) g g')
          (pasteNat (tensorFamilySquares h.squares k.squares (C.tensorHom g g'))
            (C.assocNat g g' (𝟙 (C.tensorObj a b))))).hom ≫
        (tensorMonoidality C.pentagonator h.monoidality k.monoidality x y).hom ▷
          C.tensorHom g (C.tensorHom g' (𝟙 (C.tensorObj a b))) :=
  tensorMonoidality_natural C.pentagonator (h.monoidality_naturality g g')
    (k.monoidality_naturality g g')

end HigherFusion

end

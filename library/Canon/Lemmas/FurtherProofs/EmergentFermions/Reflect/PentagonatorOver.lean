/-
The pentagonator over a pentagonator along a homomorphism.
-/
import Canon.Lemmas.Bicategory.OverInterchange
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.PentagonCell

/-!
# The pentagonator over a pentagonator

Let `H` be homomorphism data that are an equivalence on every category of 1-cells.  The pentagon
cells over a pentagonator of the target form a pentagonator of the source (`pentagonatorOver`).
It satisfies (HTA1), and the associahedron axiom if the former does.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'}

section Naturality

variable {P₁ P₂ P₃ P₄ Q₁ Q₂ Q₃ Q₄ : M'} {A₁ A₂ A₃ A₄ B₁ B₂ B₃ B₄ : M}
  {e₁ : P₁ ⟶ H.obj A₁} {e₂ : P₂ ⟶ H.obj A₂} {e₃ : P₃ ⟶ H.obj A₃} {e₄ : P₄ ⟶ H.obj A₄}
  {i₁ : Q₁ ⟶ H.obj B₁} {i₂ : Q₂ ⟶ H.obj B₂} {i₃ : Q₃ ⟶ H.obj B₃} {i₄ : Q₄ ⟶ H.obj B₄}
  {u₁ : P₁ ⟶ Q₁} {u₂ : P₂ ⟶ Q₂} {u₃ : P₃ ⟶ Q₃} {u₄ : P₄ ⟶ Q₄}
  {f₁ : A₁ ⟶ B₁} {f₂ : A₂ ⟶ B₂} {f₃ : A₃ ⟶ B₃} {f₄ : A₄ ⟶ B₄}
  (n₁ : u₁ ≫ i₁ ≅ e₁ ≫ H.map f₁) (n₂ : u₂ ≫ i₂ ≅ e₂ ≫ H.map f₂)
  (n₃ : u₃ ≫ i₃ ≅ e₃ ≫ H.map f₃) (n₄ : u₄ ≫ i₄ ≅ e₄ ≫ H.map f₄)

/-- The naturality square of the long side of a pentagon lies over one. -/
theorem overCell_pentagonSourceNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.tensorSquare (H.tensorSquare n₁ n₂) n₃) n₄)
        (pentagonSourceOver i₁ i₂ i₃ i₄))
      (H.toPseudofunctor.compOver (pentagonSourceOver e₁ e₂ e₃ e₄)
        (H.tensorSquare n₁ (H.tensorSquare n₂ (H.tensorSquare n₃ n₄))))
      (S'.pentagonSourceNat u₁ u₂ u₃ u₄).hom (S.pentagonSourceNat f₁ f₂ f₃ f₄).hom :=
  Pseudofunctor.OverCell.pasteNat
    (overCell_tensorNat (overCell_assocNat n₁ n₂ n₃) (Pseudofunctor.OverCell.idNat n₄)) <|
    Pseudofunctor.OverCell.pasteNat (overCell_assocNat n₁ (H.tensorSquare n₂ n₃) n₄)
      (overCell_tensorNat (Pseudofunctor.OverCell.idNat n₁) (overCell_assocNat n₂ n₃ n₄))

/-- The naturality square of the short side of a pentagon lies over one. -/
theorem overCell_pentagonTargetNat :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare (H.tensorSquare (H.tensorSquare n₁ n₂) n₃) n₄)
        (pentagonTargetOver i₁ i₂ i₃ i₄))
      (H.toPseudofunctor.compOver (pentagonTargetOver e₁ e₂ e₃ e₄)
        (H.tensorSquare n₁ (H.tensorSquare n₂ (H.tensorSquare n₃ n₄))))
      (S'.pentagonTargetNat u₁ u₂ u₃ u₄).hom (S.pentagonTargetNat f₁ f₂ f₃ f₄).hom :=
  Pseudofunctor.OverCell.pasteNat (overCell_assocNat (H.tensorSquare n₁ n₂) n₃ n₄)
    (overCell_assocNat n₁ n₂ (H.tensorSquare n₃ n₄))

end Naturality

variable [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] (π : Pentagonator S')

variable (H) in
/-- The pentagonator over a pentagonator. -/
def pentagonatorOver : Pentagonator S where
  app := pentagonCell H π
  naturality f g h k :=
    Pseudofunctor.OverCell.unique
      (isEquivalence_tensorEnd (isEquivalence_tensorEnd
        (isEquivalence_tensorEnd (.id _) (.id _)) (.id _)) (.id _))
      (((overCell_pentagonCell _ _ _ _).whiskerLeft _).comp (overCell_pentagonTargetNat
        (idNat (H.map f)) (idNat (H.map g)) (idNat (H.map h)) (idNat (H.map k))))
      ((overCell_pentagonSourceNat (idNat (H.map f)) (idNat (H.map g)) (idNat (H.map h))
        (idNat (H.map k))).comp ((overCell_pentagonCell _ _ _ _).whiskerRight _))
      (π.naturality (H.map f) (H.map g) (H.map h) (H.map k))

section Associahedron

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- The tensor of two pentagon-shaped cells lies over one. -/
theorem overCell_tensorIso3 {a b c d b' r s t z s' : M'} {A B C D B' R T V Z T' : M}
    {ea : a ⟶ H.obj A} {eb : b ⟶ H.obj B} {ec : c ⟶ H.obj C} {ed : d ⟶ H.obj D}
    {eb' : b' ⟶ H.obj B'} {er : r ⟶ H.obj R} {es : s ⟶ H.obj T} {et : t ⟶ H.obj V}
    {ez : z ⟶ H.obj Z} {es' : s' ⟶ H.obj T'}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ d}
    {z₁ : r ⟶ s} {z₂ : s ⟶ t} {z₃ : t ⟶ z} {w₁ : r ⟶ s'} {w₂ : s' ⟶ z}
    {X₁ : A ⟶ B} {X₂ : B ⟶ C} {X₃ : C ⟶ D} {Y₁ : A ⟶ B'} {Y₂ : B' ⟶ D}
    {Z₁ : R ⟶ T} {Z₂ : T ⟶ V} {Z₃ : V ⟶ Z} {W₁ : R ⟶ T'} {W₂ : T' ⟶ Z}
    {m₁ : x₁ ≫ eb ≅ ea ≫ H.map X₁} {m₂ : x₂ ≫ ec ≅ eb ≫ H.map X₂}
    {m₃ : x₃ ≫ ed ≅ ec ≫ H.map X₃} {l₁ : y₁ ≫ eb' ≅ ea ≫ H.map Y₁}
    {l₂ : y₂ ≫ ed ≅ eb' ≫ H.map Y₂}
    {m₁' : z₁ ≫ es ≅ er ≫ H.map Z₁} {m₂' : z₂ ≫ et ≅ es ≫ H.map Z₂}
    {m₃' : z₃ ≫ ez ≅ et ≫ H.map Z₃} {l₁' : w₁ ≫ es' ≅ er ≫ H.map W₁}
    {l₂' : w₂ ≫ ez ≅ es' ≫ H.map W₂}
    {i : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {I : X₁ ≫ X₂ ≫ X₃ ≅ Y₁ ≫ Y₂}
    {j : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂} {J : Z₁ ≫ Z₂ ≫ Z₃ ≅ W₁ ≫ W₂}
    (h : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver m₁ (H.toPseudofunctor.compOver m₂ m₃))
      (H.toPseudofunctor.compOver l₁ l₂) i.hom I.hom)
    (h' : H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver m₁' (H.toPseudofunctor.compOver m₂' m₃'))
      (H.toPseudofunctor.compOver l₁' l₂') j.hom J.hom) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare m₁ m₁')
        (H.toPseudofunctor.compOver (H.tensorSquare m₂ m₂') (H.tensorSquare m₃ m₃')))
      (H.toPseudofunctor.compOver (H.tensorSquare l₁ l₁') (H.tensorSquare l₂ l₂'))
      (S'.tensorIso3 i j).hom (S.tensorIso3 I J).hom :=
  ((overCell_tensorator _ _ _ _).whiskerLeft _).comp <| (overCell_tensorator _ _ _ _).comp <|
    (overCell_tensorHomIso h h').comp (overCell_tensorator_inv _ _ _ _)

variable {P Q R T V : M'} {A B C D E : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B)
  (e₃ : R ⟶ H.obj C) (e₄ : T ⟶ H.obj D) (e₅ : V ⟶ H.obj E)

/-- The square under the source of the associahedron. -/
abbrev associahedronSourceOver :=
  H.toPseudofunctor.compOver
    (H.toPseudofunctor.compOver
      (H.tensorSquare (H.tensorSquare (H.ωSquareAt e₁ e₂ e₃) (H.toPseudofunctor.idOver e₄))
        (H.toPseudofunctor.idOver e₅))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.ωSquareAt e₁ (H.tensorEnd e₂ e₃) e₄) (H.toPseudofunctor.idOver e₅))
        (H.tensorSquare (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.ωSquareAt e₂ e₃ e₄))
          (H.toPseudofunctor.idOver e₅))))
    (H.toPseudofunctor.compOver (H.ωSquareAt e₁ (H.tensorEnd e₂ (H.tensorEnd e₃ e₄)) e₅)
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e₁)
          (H.ωSquareAt e₂ (H.tensorEnd e₃ e₄) e₅))
        (H.tensorSquare (H.toPseudofunctor.idOver e₁)
          (H.tensorSquare (H.toPseudofunctor.idOver e₂) (H.ωSquareAt e₃ e₄ e₅)))))

/-- The square under the target of the associahedron. -/
abbrev associahedronTargetOver :=
  H.toPseudofunctor.compOver
    (pentagonTargetOver (H.tensorEnd e₁ e₂) e₃ e₄ e₅)
    (H.ωSquareAt e₁ e₂ (H.tensorEnd e₃ (H.tensorEnd e₄ e₅)))

/-- The side of the associahedron axiom that begins with `π ⊗ 1`. -/
abbrev associahedronLeft (π : Pentagonator S) (A B C D E : M) :=
  (S.tensorIso3 (π.app A B C D) (whiskerLeftIso (𝟙 E) (λ_ (𝟙 E)))).hom ▷
      (S.assocApp A (S.tensorObj B (S.tensorObj C D)) E ≫
        S.tensorHom (𝟙 A) (S.assocApp B (S.tensorObj C D) E) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E))) ⊗≫
    S.tensorHom (S.assocApp (S.tensorObj A B) C D) (𝟙 E) ◁
      (π.app A B (S.tensorObj C D) E).hom ▷
      S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E)) ⊗≫
    S.tensorHom (S.assocApp (S.tensorObj A B) C D) (𝟙 E) ◁
      S.assocApp (S.tensorObj A B) (S.tensorObj C D) E ◁
      ((S.assocNat (𝟙 A) (𝟙 B) (S.assocApp C D E)).inv ≫
        (S.tensorHomIso (S.tensorIdIso A B) (Iso.refl (S.assocApp C D E))).hom ▷
          S.assocApp A B (S.tensorObj C (S.tensorObj D E))) ⊗≫
    (π.app (S.tensorObj A B) C D E).hom ▷ S.assocApp A B (S.tensorObj C (S.tensorObj D E))

/-- The side of the associahedron axiom that ends with `π` at `D ⊗ E`. -/
abbrev associahedronRight (π : Pentagonator S) (A B C D E : M) :
    (S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
          S.tensorHom (S.assocApp A (S.tensorObj B C) D) (𝟙 E) ≫
          S.tensorHom (S.tensorHom (𝟙 A) (S.assocApp B C D)) (𝟙 E)) ≫
        S.assocApp A (S.tensorObj B (S.tensorObj C D)) E ≫
        S.tensorHom (𝟙 A) (S.assocApp B (S.tensorObj C D) E) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E)) ⟶
      (S.assocApp (S.tensorObj (S.tensorObj A B) C) D E ≫
          S.assocApp (S.tensorObj A B) C (S.tensorObj D E)) ≫
        S.assocApp A B (S.tensorObj C (S.tensorObj D E)) :=
  𝟙 _ ⊗≫
    (S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
        S.tensorHom (S.assocApp A (S.tensorObj B C) D) (𝟙 E)) ◁
      (S.assocNat (𝟙 A) (S.assocApp B C D) (𝟙 E)).hom ▷
      (S.tensorHom (𝟙 A) (S.assocApp B (S.tensorObj C D) E) ≫
        S.tensorHom (𝟙 A) (S.tensorHom (𝟙 B) (S.assocApp C D E))) ⊗≫
    (S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ≫
        S.tensorHom (S.assocApp A (S.tensorObj B C) D) (𝟙 E) ≫
        S.assocApp A (S.tensorObj (S.tensorObj B C) D) E) ◁
      (S.tensorIso3 (whiskerLeftIso (𝟙 A) (λ_ (𝟙 A))) (π.app B C D E)).hom ⊗≫
    S.tensorHom (S.tensorHom (S.assocApp A B C) (𝟙 D)) (𝟙 E) ◁
      (π.app A (S.tensorObj B C) D E).hom ▷
      S.tensorHom (𝟙 A) (S.assocApp B C (S.tensorObj D E)) ⊗≫
    ((S.assocNat (S.assocApp A B C) (𝟙 D) (𝟙 E)).hom ≫
        S.assocApp (S.tensorObj (S.tensorObj A B) C) D E ◁
          (S.tensorHomIso (Iso.refl (S.assocApp A B C)) (S.tensorIdIso D E)).hom) ▷
      (S.assocApp A (S.tensorObj B C) (S.tensorObj D E) ≫
        S.tensorHom (𝟙 A) (S.assocApp B C (S.tensorObj D E))) ⊗≫
    S.assocApp (S.tensorObj (S.tensorObj A B) C) D E ◁ (π.app A B C (S.tensorObj D E)).hom ⊗≫
  𝟙 _

/-- The first side of the associahedron axiom lies over that of the pentagonator over another. -/
theorem overCell_associahedronLeft : H.toPseudofunctor.OverCell
    (associahedronSourceOver e₁ e₂ e₃ e₄ e₅) (associahedronTargetOver e₁ e₂ e₃ e₄ e₅)
    (associahedronLeft π P Q R T V) (associahedronLeft (pentagonatorOver H π) A B C D E) := by
  refine Pseudofunctor.OverCell.bicategoricalComp
    ((overCell_tensorIso3 (overCell_pentagonCell _ _ _ _)
      ((Pseudofunctor.OverCell.leftUnitor_hom _).whiskerLeft _)).whiskerRight _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    (((overCell_pentagonCell _ _ _ _).whiskerRight _).whiskerLeft _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    ((((overCell_assocNat _ _ _).inv.comp ((overCell_tensorHomIso overCell_tensorIdIso
      (Pseudofunctor.OverCell.refl _)).whiskerRight _)).whiskerLeft _).whiskerLeft _) ?_
  exact (overCell_pentagonCell _ _ _ _).whiskerRight _

/-- The second side of the associahedron axiom lies over that of the pentagonator over another. -/
theorem overCell_associahedronRight : H.toPseudofunctor.OverCell
    (associahedronSourceOver e₁ e₂ e₃ e₄ e₅) (associahedronTargetOver e₁ e₂ e₃ e₄ e₅)
    (associahedronRight π P Q R T V) (associahedronRight (pentagonatorOver H π) A B C D E) := by
  refine Pseudofunctor.OverCell.bicategoricalComp (Pseudofunctor.OverCell.refl _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    (((overCell_assocNat _ _ _).whiskerRight _).whiskerLeft _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    ((overCell_tensorIso3 ((Pseudofunctor.OverCell.leftUnitor_hom _).whiskerLeft _)
      (overCell_pentagonCell _ _ _ _)).whiskerLeft _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    (((overCell_pentagonCell _ _ _ _).whiskerRight _).whiskerLeft _) ?_
  refine Pseudofunctor.OverCell.bicategoricalComp
    (((overCell_assocNat _ _ _).comp ((overCell_tensorHomIso (Pseudofunctor.OverCell.refl _)
      overCell_tensorIdIso).whiskerLeft _)).whiskerRight _) ?_
  exact Pseudofunctor.OverCell.bicategoricalComp
    ((overCell_pentagonCell _ _ _ _).whiskerLeft _) (Pseudofunctor.OverCell.refl _)

variable {π} in
/-- If the pentagonator over `π` satisfies the associahedron axiom, then so does `π` after tensor
products of 1-morphisms to images. -/
theorem associahedron_whiskerRight (hπ : (pentagonatorOver H π).Associahedron) :
    associahedronLeft π P Q R T V ▷
        H.tensorEnd e₁ (H.tensorEnd e₂ (H.tensorEnd e₃ (H.tensorEnd e₄ e₅))) =
      associahedronRight π P Q R T V ▷ _ :=
  (cancel_mono (associahedronTargetOver e₁ e₂ e₃ e₄ e₅).hom).1 <|
    (overCell_associahedronLeft π e₁ e₂ e₃ e₄ e₅).trans <|
      (congrArg (fun s => (associahedronSourceOver e₁ e₂ e₃ e₄ e₅).hom ≫ _ ◁ H.map₂ s)
        (hπ A B C D E)).trans (overCell_associahedronRight π e₁ e₂ e₃ e₄ e₅).symm

end Associahedron

/-- The pentagonator over one that satisfies the associahedron axiom satisfies it. -/
theorem associahedron_pentagonatorOver (hπ : π.Associahedron) :
    (pentagonatorOver H π).Associahedron := fun A B C D E =>
  Pseudofunctor.OverCell.unique
    (isEquivalence_tensorEnd (isEquivalence_tensorEnd (isEquivalence_tensorEnd
      (isEquivalence_tensorEnd (.id _) (.id _)) (.id _)) (.id _)) (.id _))
    (overCell_associahedronLeft π (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)) (𝟙 (H.obj D))
      (𝟙 (H.obj E)))
    (overCell_associahedronRight π _ _ _ _ _) (hπ _ _ _ _ _)

variable (H) in
/-- The pentagonator over a pentagonator satisfies (HTA1). -/
theorem hta1_pentagonatorOver :
    TensorComparison.HTA1 H.χ.hom H.ω (pentagonatorOver H π) π := fun A B C D =>
  (H.hta1Left_eq π A B C D).trans <| ((Iso.cancel_iso_hom_left _ _ _).2 <|
    (Iso.cancel_iso_hom_right _ _ _).2 <| (legsComm_iff_inv _ _ _ _).1 <|
      legsComm_pentagonCell H π A B C D).trans (H.hta1Right_eq (pentagonatorOver H π) A B C D).symm

/-- The pentagonator over a pentagonator is the only one that satisfies (HTA1). -/
theorem eq_pentagonatorOver {π} {π' : Pentagonator S}
    (h : TensorComparison.HTA1 H.χ.hom H.ω π' π) : π' = pentagonatorOver H π := by
  have e (A B C D : M) : π'.app A B C D = (pentagonatorOver H π).app A B C D := by
    have h' := (H.hta1Right_eq π' A B C D).symm.trans ((h A B C D).symm.trans
      ((hta1_pentagonatorOver H π A B C D).trans (H.hta1Right_eq (pentagonatorOver H π) A B C D)))
    rw [Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right, Iso.cancel_iso_inv_right] at h'
    have h'' := SymBicatGeneral.whiskerLeft_injective_of_isEquivalence
      (isEquivalence_pentagonEnd H A B C D) _ _ h'
    simp only [Iso.trans_hom, Iso.cancel_iso_hom_left, Iso.cancel_iso_hom_right] at h''
    exact Iso.ext ((H.mapFunctor _ _).map_injective h'')
  cases π'
  congr
  funext A B C D
  exact e A B C D

end FurtherProofs.EmergentFermions

end

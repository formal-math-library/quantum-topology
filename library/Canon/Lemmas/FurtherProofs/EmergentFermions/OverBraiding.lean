/-
The cells of a braiding lying over those of another along a braided homomorphism.
-/
import Canon.Lemmas.Bicategory.CompositeHomomorphismBHA
import Canon.Lemmas.TopologicalTheories.Fusion.Descent.Squares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.EndSquares

/-!
# Braidings over braidings

Along braided homomorphism data `H` the braiding of the target at two objects with 1-cells to
`H A` and `H B` lies over the braiding of the source (`braidSquareAt`).  So do its naturality
cells (`overCell_bNat`) and, if `H` satisfies (BHA1) or (BHA2), the first or the second
hexagonator (`overCell_hexR`, `overCell_hexS`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

open FarTopology.Fusion

/-- A cube read between the legs of two pastings of squares one above the other. -/
theorem LegsComm.of_transpose {D : Type u₁} [Bicategory.{w₁, v₁} D] {a a' b b' c c' d d' : D}
    {m : a ⟶ a'} {u : c ⟶ c'} {v : b ⟶ b'} {P : c ⟶ a} {P' : c' ⟶ a'} {Q : a ⟶ b}
    {Q' : a' ⟶ b'} {k : d ⟶ d'} {R : c ⟶ d} {R' : c' ⟶ d'} {S : d ⟶ b} {S' : d' ⟶ b'}
    {L₁ : u ≫ P' ≅ P ≫ m} {L₂ : m ≫ Q' ≅ Q ≫ v} {R₁ : u ≫ R' ≅ R ≫ k} {R₂ : k ≫ S' ≅ S ≫ v}
    (w : R ≫ S ≅ P ≫ Q) (w' : R' ≫ S' ≅ P' ≫ Q')
    (h : SquareComm (Bicategory.pasteNat L₁ L₂) (Bicategory.pasteNat R₁ R₂) w.inv w'.inv) :
    LegsComm (Bicategory.sqVPaste L₁ w') (Bicategory.sqVPaste w R₂) R₁.hom L₂.hom := by
  refine LegsComm.of_squareComm_symm ?_
  rw [sqVPaste_symm, sqVPaste_symm]
  exact SquareComm.inv R₁.symm L₂.symm (SquareComm.transpose L₁ L₂ R₁ R₂ w.symm w'.symm h)

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M}

/-- The naturality cells of a braiding satisfy the modification law. -/
theorem Braiding.bNat_squareComm (β : Braiding S) {X Y X' Y' X₁ Y₁ X₁' Y₁' : M} {p : X ⟶ X'}
    {q : Y ⟶ Y'} {p₁ : X₁ ⟶ X₁'} {q₁ : Y₁ ⟶ Y₁'} {x : X ⟶ X₁} {y : Y ⟶ Y₁} {x' : X' ⟶ X₁'}
    {y' : Y' ⟶ Y₁'} (σ : p ≫ x' ≅ x ≫ p₁) (τ : q ≫ y' ≅ y ≫ q₁) :
    SquareComm (pasteNat (S.tensorNat σ τ) (β.bNat p₁ q₁))
      (pasteNat (β.bNat p q) (S.tensorNat τ σ)) (β.bNat x y).hom (β.bNat x' y').hom := by
  have h := β.hom.naturality_squareComm (Iso.prod σ τ :
    ((p ×ₘ q) ≫ (x' ×ₘ y') : (X, Y) ⟶ (X₁', Y₁')) ≅ (x ×ₘ y) ≫ (p₁ ×ₘ q₁))
  have e : ((Prod.swap M M).toPseudofunctor.comp S.tensor).mapSquare (Iso.prod σ τ :
      ((p ×ₘ q) ≫ (x' ×ₘ y') : (X, Y) ⟶ (X₁', Y₁')) ≅ (x ×ₘ y) ≫ (p₁ ×ₘ q₁)) =
      S.tensorNat τ σ := by
    refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
    show _ = S.tensor.mapSquare (Iso.prod τ σ :
      ((q ×ₘ p) ≫ (y' ×ₘ x') : (Y, X) ⟶ (Y₁', X₁')) ≅ (y ×ₘ x) ≫ (q₁ ×ₘ p₁))
    refine congrArg S.tensor.mapSquare (Iso.ext (Prod.ext ?_ ?_))
    · change 𝟙 _ ≫ τ.hom ≫ 𝟙 _ = τ.hom
      simp
    · change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
      simp
  rw [e] at h
  exact h

/-- The naturality cells of the inverse associator are mates of those of the associator. -/
theorem TensorAssociator.assocInvNat_symm_eq_mateSquare {X Y Z X' Y' Z' : M} (f : X ⟶ X')
    (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (S.assocInvNat f g h).symm =
      mateSquare (S.assocUnitIso X' Y' Z') (S.assocCounitIso X Y Z) (S.assocNat f g h).symm :=
  symm_eq_mateSquare (S.assocAdjunction X' Y' Z').right_triangle
    (S.assocCounitIso_squareComm f g h)

namespace BraidedMonoidalHomomorphismData

open MonoidalHomomorphismData FarTopology.Fusion.Descent

variable {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {S' : TensorAssociator M'} {π : Pentagonator S}
  {π' : Pentagonator S'} {hπ : π.Associahedron} {hπ' : π'.Associahedron} {U : TensorUnit S}
  {U' : TensorUnit S'} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  {Br : BraidedMonoidalBicategory S π hπ U ν} {Br' : BraidedMonoidalBicategory S' π' hπ' U' ν'}
  (H : BraidedMonoidalHomomorphismData Br Br')

/-- The square of the braidings along two 1-cells. -/
def braidSquareAt {P Q : M'} {A B : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) :
    Br'.braiding.bApp P Q ≫ H.tensorEnd e₂ e₁ ≅
      H.tensorEnd e₁ e₂ ≫ H.map (Br.braiding.bApp A B) :=
  pasteNat (Br'.braiding.bNat e₁ e₂).symm (H.u A B)

/-- The square of the braidings along two 1-cells closes a cube with the one along two other
1-cells under them. -/
theorem braidSquareAt_cube {P P' Q Q' : M'} {A B : M} {m : P ⟶ P'} {m' : Q ⟶ Q'}
    {X' : P' ⟶ H.obj A} {Y' : Q' ⟶ H.obj B} {X : P ⟶ H.obj A} {Y : Q ⟶ H.obj B}
    (s : m ≫ X' ≅ X) (t : m' ≫ Y' ≅ Y) :
    SquareComm
      (pasteNat (Br'.braiding.bNat m m')
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).endFace (rhoFace t) (rhoFace s)))
      (pasteNat
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).endFace (rhoFace s) (rhoFace t))
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).naturality
          (Br.braiding.bApp A B)).symm)
      (H.braidSquareAt X Y).hom (H.braidSquareAt X' Y').hom := by
  have h : SquareComm (pasteNat (Br'.braiding.bNat m m').symm (H.braidSquareAt X' Y'))
      (H.braidSquareAt X Y) (endMerge (H := H.toMonoidalHomomorphismData) s t).hom
      (endMerge (H := H.toMonoidalHomomorphismData) t s).hom :=
    (SquareComm.associator_inv _ _ _).comp
      ((SymBicatComp.bNat_symm_squareComm Br'.braiding m m' s t).whiskerRight _)
  rw [eq_conjSquare_of_squareComm h, endFace_rhoFace, endFace_rhoFace]
  exact core_conjCube (Br'.braiding.bNat m m') (H.braidSquareAt X' Y') (endMerge s t)
    (endMerge t s) _ (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- The square of the braidings along two 1-cells closes a cube with the cell `u`. -/
theorem braidSquareAt_cube_u {P Q : M'} {A B : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) :
    SquareComm
      (pasteNat (Br'.braiding.bNat e₁ e₂)
        (rhoFace (Iso.refl (S'.tensorHom e₂ e₁ ≫ H.χApp B A))))
      (pasteNat (rhoFace (Iso.refl (S'.tensorHom e₁ e₂ ≫ H.χApp A B)))
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).naturality
          (Br.braiding.bApp A B)).symm)
      (H.braidSquareAt e₁ e₂).hom (H.u A B).hom := by
  rw [← conjSquare_refl (H.braidSquareAt e₁ e₂)]
  refine core_conjCube (Br'.braiding.bNat e₁ e₂) (H.u A B) (Iso.refl _) (Iso.refl _) _ ?_
  simp only [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id, Iso.symm_hom, Iso.trans_inv,
    Iso.symm_inv]
  rfl

variable {H}

/-- The naturality cells of a braiding lie over those of the braiding. -/
theorem overCell_bNat {P P' Q Q' : M'} {A A' B B' : M} {u : P ⟶ P'} {v : Q ⟶ Q'} {p : A ⟶ A'}
    {q : B ⟶ B'} {e₁ : P ⟶ H.obj A} {e₁' : P' ⟶ H.obj A'} {e₂ : Q ⟶ H.obj B}
    {e₂' : Q' ⟶ H.obj B'} (n : u ≫ e₁' ≅ e₁ ≫ H.map p) (m : v ≫ e₂' ≅ e₂ ≫ H.map q) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.tensorSquare n m) (H.braidSquareAt e₁' e₂'))
      (H.toPseudofunctor.compOver (H.braidSquareAt e₁ e₂) (H.tensorSquare m n))
      (Br'.braiding.bNat u v).hom (Br.braiding.bNat p q).hom := by
  let θ := SymBicatGeneral.idMTD H.toMonoidalHomomorphismData
  refine Pseudofunctor.OverCell.of_legsComm ?_ rfl
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack (tensorPair_cube n m) (H.braidSquareAt_cube_u e₁' e₂'))
    (SquareComm.stack (H.braidSquareAt_cube_u e₁ e₂) (tensorPair_cube m n))
    (Br'.braiding.bNat_squareComm n.symm m.symm)
    ((SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _)).comp <|
      (θ.naturality_symm_map₂ (Br.braiding.bNat p q).hom).comp (θ.naturality_symm_mapComp _ _)) ?_
  exact LegsComm.of_transpose (H.u A B) (H.u A' B')
    (SquareComm.inv (H.u A B) (H.u A' B') (H.u_naturality p q))

variable {P Q R : M'} {A B C : M} (e₁ : P ⟶ H.obj A) (e₂ : Q ⟶ H.obj B) (e₃ : R ⟶ H.obj C)

/-- The first hexagonator lies over the first hexagonator. -/
theorem overCell_hexR (hH : H.BHA1) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (H.ωSquareAt e₁ e₂ e₃)
        (H.toPseudofunctor.compOver (H.braidSquareAt e₁ (H.tensorEnd e₂ e₃))
          (H.ωSquareAt e₂ e₃ e₁)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.braidSquareAt e₁ e₂) (H.toPseudofunctor.idOver e₃))
        (H.toPseudofunctor.compOver (H.ωSquareAt e₂ e₁ e₃)
          (H.tensorSquare (H.toPseudofunctor.idOver e₂) (H.braidSquareAt e₁ e₃))))
      (Br'.hexagonators.hexR P Q R).hom (Br.hexagonators.hexR A B C).hom := by
  let H₀ := H.toMonoidalHomomorphismData
  let θ := SymBicatGeneral.idMTD H₀
  refine overCell_of_legsComm₃ ?_
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack (ωSquareAt_cube (H := H₀) e₁ e₂ e₃)
      (SquareComm.stack (H.braidSquareAt_cube (ρ_ e₁) (Iso.refl (H.tensorEnd e₂ e₃)))
        (ωSquareAt_cube (H := H₀) e₂ e₃ e₁)))
    (SquareComm.stack
      (θ.tensorSquareCube (H.braidSquareAt_cube_u e₁ e₂) (idOver_cube (H := H₀) e₃))
      (SquareComm.stack (ωSquareAt_cube (H := H₀) e₂ e₁ e₃)
        (θ.tensorSquareCube (idOver_cube (H := H₀) e₂) (H.braidSquareAt_cube_u e₁ e₃))))
    (Br'.hexagonators.hexR_naturality e₁ e₂ e₃) ?_ ((bha1_iff H).1 hH A B C)
  exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp <|
      (θ.naturality_symm_map₂ _).comp ((θ.naturality_symm_mapComp _ _).comp
        (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)))

/-- The square of inverse associators along three 1-cells closes a cube with the mate of `ω`. -/
theorem ωInvSquareAt_cube :
    SquareComm
      (pasteNat (S'.assocInvNat e₁ e₂ e₃)
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).endFace
          (rhoFace (Iso.refl (S'.tensorHom e₁ e₂ ≫ H.χApp A B))) (rhoFace (ρ_ e₃))))
      (pasteNat
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).endFace (rhoFace (ρ_ e₁))
          (rhoFace (Iso.refl (S'.tensorHom e₂ e₃ ≫ H.χApp B C))))
        ((SymBicatGeneral.idMTD H.toMonoidalHomomorphismData).naturality
          (S.assocInvApp A B C)).symm)
      (ωInvSquareAt (H := H.toMonoidalHomomorphismData) e₁ e₂ e₃).hom
      (H.ωStarSquare A B C).hom := by
  have h : ωInvSquareAt (H := H.toMonoidalHomomorphismData) e₁ e₂ e₃ =
      conjSquare (pasteNat (S'.assocInvNat e₁ e₂ e₃).symm (H.ωStarSquare A B C))
        (H.splitRight e₁ e₂ e₃) (H.splitLeft e₁ e₂ e₃) := by
    refine (eq_conjSquare_of_squareComm (SquareComm.mateSquare _ _
      (conjSquare_squareComm (pasteNat (S'.assocNat e₁ e₂ e₃).symm (H.ωSquare A B C))
        (H.splitLeft e₁ e₂ e₃) (H.splitRight e₁ e₂ e₃)))).trans
      (congrArg (fun n => conjSquare n (H.splitRight e₁ e₂ e₃) (H.splitLeft e₁ e₂ e₃)) ?_)
    refine (pasteNat_mateSquare (S'.assocUnitIso (H.obj A) (H.obj B) (H.obj C))
      (S'.assocCounitIso (H.obj A) (H.obj B) (H.obj C))
      (S'.assocAdjunction (H.obj A) (H.obj B) (H.obj C)).left_triangle _
      (S'.assocCounitIso P Q R) (S'.assocNat e₁ e₂ e₃).symm (H.ωSquare A B C)).symm.trans ?_
    rw [TensorAssociator.assocInvNat_symm_eq_mateSquare, ωStarSquare_eq]
  rw [h, endFace_rhoFace, endFace_rhoFace]
  exact core_conjCube (S'.assocInvNat e₁ e₂ e₃) (H.ωStarSquare A B C) (H.splitRight e₁ e₂ e₃)
    (H.splitLeft e₁ e₂ e₃) _ (by simp [SymBicatGeneral.idMTD, Pseudofunctor.StrongTrans.id])

/-- The second hexagonator lies over the second hexagonator. -/
theorem overCell_hexS (hH : H.BHA2) :
    H.toPseudofunctor.OverCell
      (H.toPseudofunctor.compOver (ωInvSquareAt e₁ e₂ e₃)
        (H.toPseudofunctor.compOver (H.braidSquareAt (H.tensorEnd e₁ e₂) e₃)
          (ωInvSquareAt e₃ e₁ e₂)))
      (H.toPseudofunctor.compOver
        (H.tensorSquare (H.toPseudofunctor.idOver e₁) (H.braidSquareAt e₂ e₃))
        (H.toPseudofunctor.compOver (ωInvSquareAt e₁ e₃ e₂)
          (H.tensorSquare (H.braidSquareAt e₁ e₃) (H.toPseudofunctor.idOver e₂))))
      (Br'.hexagonators.hexS P Q R).hom (Br.hexagonators.hexS A B C).hom := by
  let H₀ := H.toMonoidalHomomorphismData
  let θ := SymBicatGeneral.idMTD H₀
  refine overCell_of_legsComm₃ ?_
  refine LegsComm.of_cubes (λ_ (𝟙 _))
    (SquareComm.stack (ωInvSquareAt_cube e₁ e₂ e₃)
      (SquareComm.stack (H.braidSquareAt_cube (Iso.refl (H.tensorEnd e₁ e₂)) (ρ_ e₃))
        (ωInvSquareAt_cube e₃ e₁ e₂)))
    (SquareComm.stack
      (θ.tensorSquareCube (idOver_cube (H := H₀) e₁) (H.braidSquareAt_cube_u e₂ e₃))
      (SquareComm.stack (ωInvSquareAt_cube e₁ e₃ e₂)
        (θ.tensorSquareCube (H.braidSquareAt_cube_u e₁ e₃) (idOver_cube (H := H₀) e₂))))
    (Br'.hexagonators.hexS_naturality e₁ e₂ e₃) ?_ ((bha2_iff H).1 hH A B C)
  exact ((SquareComm.whiskerLeft _ (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp
      (SquareComm.inv _ _ (θ.naturality_symm_mapComp _ _))).comp <|
      (θ.naturality_symm_map₂ _).comp ((θ.naturality_symm_mapComp _ _).comp
        (SquareComm.whiskerLeft _ (θ.naturality_symm_mapComp _ _)))

end BraidedMonoidalHomomorphismData

end CategoryTheory.Bicategory

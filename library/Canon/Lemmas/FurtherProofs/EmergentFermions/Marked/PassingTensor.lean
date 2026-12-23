/-
The 1-morphisms that commute with cells over a 1-morphism between half-braided objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageCells

/-!
# 1-morphisms that commute with cells

The 1-morphisms that commute with given cells over a 1-morphism between two half-braided objects are
closed under composition and inverses. Their tensor products commute with the pasted cells.

## Main results

* `FurtherProofs.EmergentFermions.CellsCommute.comp`
* `FurtherProofs.EmergentFermions.CellsCommute.inv`
* `FurtherProofs.EmergentFermions.CellsCommute.tensor`
-/

universe w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.SquareComm

variable {C : Type*} [Bicategory C] {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ d₀ d₁ d₂ : C}
  {a : a₀ ⟶ a₁} {r : a₁ ⟶ a₂} {l : a₀ ⟶ c₀} {n : c₀ ⟶ a₂} {r₂ : a₂ ⟶ b₀}
  {l₂ : c₀ ⟶ d₀} {n₂ : d₀ ⟶ b₀}
  {a' : b₁ ⟶ b₂} {r' : b₂ ⟶ c₁} {l' : b₁ ⟶ c₂} {n' : c₂ ⟶ c₁} {r₂' : c₁ ⟶ d₁}
  {l₂' : c₂ ⟶ d₂} {n₂' : d₂ ⟶ d₁}
  {m : a₀ ⟶ b₁} {m₁ : a₁ ⟶ b₂} {m₂ : a₂ ⟶ c₁} {m₃ : c₀ ⟶ c₂} {k : b₀ ⟶ d₁} {k₂ : d₀ ⟶ d₂}
  {A : m ≫ a' ≅ a ≫ m₁} {R₁ : m₁ ≫ r' ≅ r ≫ m₂} {L₁ : m ≫ l' ≅ l ≫ m₃}
  {N₁ : m₃ ≫ n' ≅ n ≫ m₂} {R₂ : m₂ ≫ r₂' ≅ r₂ ≫ k} {L₂ : m₃ ≫ l₂' ≅ l₂ ≫ k₂}
  {N₂ : k₂ ≫ n₂' ≅ n₂ ≫ k} {w₁ : a ≫ r ≅ l ≫ n} {w₁' : a' ≫ r' ≅ l' ≫ n'}
  {w₂ : n ≫ r₂ ≅ l₂ ≫ n₂} {w₂' : n' ≫ r₂' ≅ l₂' ≫ n₂'}

/-- If two cubes paste to a cube and the first one commutes, so does the second one. -/
theorem of_pasteNat_cube_left (hl : IsEquivalence l)
    (h₁ : SquareComm (pasteNat A R₁) (pasteNat L₁ N₁) w₁.hom w₁'.hom)
    (h : SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat (pasteNat L₁ L₂) N₂)
      (pasteNat w₁ w₂).hom (pasteNat w₁' w₂').hom) :
    SquareComm (pasteNat N₁ R₂) (pasteNat L₂ N₂) w₂.hom w₂'.hom := by
  have h₂ : SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat L₁ (pasteNat N₁ R₂))
      ((α_ a r r₂).symm ≪≫ whiskerRightIso w₁ r₂ ≪≫ α_ l n r₂).hom
      ((α_ a' r' r₂').symm ≪≫ whiskerRightIso w₁' r₂' ≪≫ α_ l' n' r₂').hom :=
    (associator_inv _ _ _).comp <| (h₁.whiskerRight _).comp (associator_hom _ _ _)
  refine of_isEquivalence_whiskerLeft hl L₁ (of_comp_right (τ := (α_ l l₂ n₂).symm)
    (τ' := (α_ l' l₂' n₂').symm) (associator_inv _ _ _) (of_comp_left h₂ ?_))
  simpa [pasteNat] using h

/-- If two cubes paste to a cube and the second one commutes, so does the first one. -/
theorem of_pasteNat_cube_right (hr : IsEquivalence r₂')
    (h₂ : SquareComm (pasteNat N₁ R₂) (pasteNat L₂ N₂) w₂.hom w₂'.hom)
    (h : SquareComm (pasteNat A (pasteNat R₁ R₂)) (pasteNat (pasteNat L₁ L₂) N₂)
      (pasteNat w₁ w₂).hom (pasteNat w₁' w₂').hom) :
    SquareComm (pasteNat A R₁) (pasteNat L₁ N₁) w₁.hom w₁'.hom := by
  have h₁ : SquareComm (pasteNat (pasteNat L₁ N₁) R₂) (pasteNat (pasteNat L₁ L₂) N₂)
      (α_ l n r₂ ≪≫ whiskerLeftIso l w₂ ≪≫ (α_ l l₂ n₂).symm).hom
      (α_ l' n' r₂' ≪≫ whiskerLeftIso l' w₂' ≪≫ (α_ l' l₂' n₂').symm).hom :=
    (associator_hom _ _ _).comp <| (h₂.whiskerLeft _).comp (associator_inv _ _ _)
  refine of_isEquivalence_whiskerRight hr R₂ (of_comp_left (σ := (α_ a r r₂).symm)
    (σ' := (α_ a' r' r₂').symm) (associator_inv _ _ _) (of_comp_right h₁ ?_))
  simpa [pasteNat] using h

end CategoryTheory.Bicategory.SquareComm

namespace FurtherProofs.EmergentFermions

section Families

variable {D : Type u} [Bicategory.{w, v} D] {S : TensorAssociator D} {a a' : D}
  {h : BraidFamily S a} {h' : BraidFamily S a'} {n : FamilySquares S h} {n' : FamilySquares S h'}
  {f : a ⟶ a'} {x x' y y' : D} {g : x ⟶ x'} {g' : y ⟶ y'}

/-- A cell at a tensor product commutes with a tensor product if the associators around it do. -/
theorem CellsCommute.of_atTensor {ε : CellAt h h' f (S.tensorObj x y)}
    {ε' : CellAt h h' f (S.tensorObj x' y')}
    (H : SquareComm
      (pasteNat (S.tensorNat (S.tensorInterchange f g).symm (idNat g'))
        (pasteNat (S.assocNat (𝟙 a') g g')
          (pasteNat (n' (S.tensorHom g g')) (S.assocNat g g' (𝟙 a')))))
      (pasteNat (pasteNat (S.assocNat (𝟙 a) g g')
          (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
        (S.tensorNat (idNat g) (S.tensorInterchange g' f)))
      (pasteNat (S.assocNat f (𝟙 x) (𝟙 y))
        (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _ ≪≫ ε ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)))
          (S.assocNat (𝟙 x) (𝟙 y) f))).hom
      (pasteNat (S.assocNat f (𝟙 x') (𝟙 y'))
        (pasteNat (whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x' y')) _ ≪≫ ε' ≪≫
          whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x' y').symm (Iso.refl f)))
          (S.assocNat (𝟙 x') (𝟙 y') f))).hom) :
    CellsCommute n n' (S.tensorHom g g') ε ε' := by
  have h₁ := S.assocNat_squareComm (idNat f).symm (idNat g) (idNat g')
  have h₂ := S.assocNat_squareComm (idNat g) (idNat g') (idNat f).symm
  rw [← tensorInterchange_symm_eq] at h₁
  rw [← tensorInterchange_eq] at h₂
  have hα (b c d : D) : Bicategory.IsEquivalence (S.assocApp b c d) :=
    isEquivalence_app S.associator ((b, c), d)
  have h₀ := SquareComm.of_pasteNat_cube_right (hα x' y' a') h₂
    (SquareComm.of_pasteNat_cube_left (hα a x y) h₁ H)
  unfold CellsCommute
  rw [tensorInterchange_symm_eq, tensorInterchange_eq]
  refine SquareComm.of_comp_right
    (τ := whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl f)))
    (τ' := whiskerLeftIso _ (S.tensorHomIso (S.tensorIdIso x' y').symm (Iso.refl f)))
    (SquareComm.whiskerLeft _ (S.tensorHomIso_squareComm S.tensorIdIso_inv_squareComm
      (SquareComm.refl _))) (SquareComm.of_comp_left
        (σ := whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x y)) _)
        (σ' := whiskerRightIso (S.tensorHomIso (Iso.refl f) (S.tensorIdIso x' y')) _)
        (SquareComm.whiskerRight (S.tensorHomIso_squareComm (SquareComm.refl _)
          S.tensorIdIso_squareComm) _) h₀)

/-- Tensor products of 1-morphisms that commute with cells commute with the pasted cells, if they
respect the monoidality of both half-braidings. -/
theorem CellsCommute.tensor_of_squareComm {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y}
    (hR : SquareComm
      (pasteNat (S.assocNat (𝟙 a) g g')
        (pasteNat (n (S.tensorHom g g')) (S.assocNat g g' (𝟙 a))))
      (pasteNat (S.tensorNat (n g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a) g') (S.tensorNat (idNat g) (n g'))))
      (R x y).hom (R x' y').hom)
    (hR' : SquareComm
      (pasteNat (S.assocNat (𝟙 a') g g')
        (pasteNat (n' (S.tensorHom g g')) (S.assocNat g g' (𝟙 a'))))
      (pasteNat (S.tensorNat (n' g) (idNat g'))
        (pasteNat (S.assocNat g (𝟙 a') g') (S.tensorNat (idNat g) (n' g'))))
      (R' x y).hom (R' x' y').hom)
    {γ : CellAt h h' f x} {γ' : CellAt h h' f x'} {δ : CellAt h h' f y} {δ' : CellAt h h' f y'}
    {ε : CellAt h h' f (S.tensorObj x y)} {ε' : CellAt h h' f (S.tensorObj x' y')}
    (hγ : CellsCommute n n' g γ γ') (hδ : CellsCommute n n' g' δ δ') (H : CellsPaste R R' γ δ ε)
    (H' : CellsPaste R R' γ' δ' ε') : CellsCommute n n' (S.tensorHom g g') ε ε' := by
  have h₁ := (SquareComm.whiskerLeft (S.tensorNat (S.tensorInterchange f g).symm (idNat g'))
    hR').comp (squareComm_pasted hγ hδ)
  rw [H, H'] at h₁
  exact .of_atTensor (.of_comp_right (τ := whiskerRightIso (R x y) _)
    (τ' := whiskerRightIso (R x' y') _) (hR.whiskerRight _) h₁)

end Families

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {X X' : HalfBraided MD}
  {s : X.obj ⟶ X'.obj} {x y z x' y' : D}

/-- The identity commutes with every cell. -/
theorem cellsCommute_id (γ : CellAt X.braiding.app X'.braiding.app s x) :
    CellsCommute X.braiding.squares X'.braiding.squares (𝟙 x) γ γ :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_id
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) γ.hom)

/-- Composites of 1-morphisms that commute with cells do. -/
theorem CellsCommute.comp {γ : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {ε : CellAt X.braiding.app X'.braiding.app s z}
    {f : x ⟶ y} {g : y ⟶ z} (hf : CellsCommute X.braiding.squares X'.braiding.squares f γ δ)
    (hg : CellsCommute X.braiding.squares X'.braiding.squares g δ ε) :
    CellsCommute X.braiding.squares X'.braiding.squares (f ≫ g) γ ε :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_comp
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s) f g
    ((cellsCommute_iff_naturality _ _ _).1 hf) ((cellsCommute_iff_naturality _ _ _).1 hg))

/-- The inverse of an equivalence that commutes with cells does. -/
theorem CellsCommute.inv {γ : CellAt X.braiding.app X'.braiding.app s x}
    {δ : CellAt X.braiding.app X'.braiding.app s y} {e : Bicategory.Equivalence x y}
    (h : CellsCommute X.braiding.squares X'.braiding.squares e.hom γ δ) :
    CellsCommute X.braiding.squares X'.braiding.squares e.inv δ γ :=
  (cellsCommute_iff_naturality _ _ _).2 (Pseudofunctor.StrongTrans.commutes_of_adjunction
    (θ := tensorEndLeft (MC := MD) s ≫ X'.braiding.braid)
    (θ' := X.braiding.braid ≫ tensorEndRight (MC := MD) s)
    (⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩ : e.hom ⊣ e.inv)
    ((cellsCommute_iff_naturality _ _ _).1 h))

/-- **Tensor products of 1-morphisms that commute with cells commute with the pasted cells.** -/
theorem CellsCommute.tensor {γ : CellAt X.braiding.app X'.braiding.app s x}
    {γ' : CellAt X.braiding.app X'.braiding.app s x'}
    {δ : CellAt X.braiding.app X'.braiding.app s y}
    {δ' : CellAt X.braiding.app X'.braiding.app s y'}
    {ε : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x y)}
    {ε' : CellAt X.braiding.app X'.braiding.app s (MD.tensorObj x' y')} {f : x ⟶ x'} {g : y ⟶ y'}
    (hf : CellsCommute X.braiding.squares X'.braiding.squares f γ γ')
    (hg : CellsCommute X.braiding.squares X'.braiding.squares g δ δ')
    (h : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ δ ε)
    (h' : CellsPaste X.braiding.monoidality X'.braiding.monoidality γ' δ' ε') :
    CellsCommute X.braiding.squares X'.braiding.squares (MD.tensorHom f g) ε ε' :=
  .tensor_of_squareComm (X.braiding.monoidality_naturality f g)
    (X'.braiding.monoidality_naturality f g) hf hg h h'

end FurtherProofs.EmergentFermions

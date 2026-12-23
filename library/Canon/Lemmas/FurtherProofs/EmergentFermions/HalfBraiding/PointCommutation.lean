/-
Squares over a passage of the unit with which a generating point commutes are central.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.FactorSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitorInterchange

/-!
# Squares of a generating point commute

Let `c` be a retract of the unit object `I` with generating point `g : I ⟶ c`, and let
`t : c ⊗ I ⟶ I ⊗ c`. A half-braiding of `I` has squares at the endomorphisms of `I`. A square over
`t` at an endomorphism `n` with which `g` commutes is determined by that of `I`. So it commutes in
pastings with every 2-morphism over `t` at an endomorphism of `I`, up to the interchange of
endomorphisms.

## Main results

* `FurtherProofs.EmergentFermions.pasteOver_comm_of_point`: the squares commute.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.UnitBraiding FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M]

/-- An endomorphism of the unit on the left factor is isomorphic to the same one on the right
factor, and the isomorphism turns interchanges of endomorphisms into interchanges of factors. -/
theorem exists_factorIso {S : TensorAssociator M} (U : TensorUnit S)
    (θ : U.lApp U.unit ≅ U.rApp U.unit) (b : U.unit ⟶ U.unit) :
    ∃ j : S.tensorHom b (𝟙 U.unit) ≅ S.tensorHom (𝟙 U.unit) b,
      ∀ n : U.unit ⟶ U.unit, SquareComm ((tensorRightBy S U.unit).mapSquare (U.endSwap θ n b))
        (S.tensorInterchange n b) j.hom j.hom := by
  let e := unitEquivalence U
  have : (postcomp (S.tensorObj U.unit U.unit) (U.rApp U.unit)).IsEquivalence :=
    (e.symm.postcompEquivalence _).isEquivalence_functor
  let j := (postcomp (S.tensorObj U.unit U.unit) (U.rApp U.unit)).preimageIso
    (rightSquare U b ≪≫ (leftSquare U θ b).symm)
  have hj : j.hom ▷ U.rApp U.unit = (rightSquare U b).hom ≫ (leftSquare U θ b).inv :=
    (postcomp (S.tensorObj U.unit U.unit) (U.rApp U.unit)).map_preimage
      (rightSquare U b ≪≫ (leftSquare U θ b).symm).hom
  refine ⟨j, fun n => ?_⟩
  have h₁ := U.rightUnitor.hom.naturality_squareComm (U.endSwap θ n b)
  rw [Pseudofunctor.id_mapSquare] at h₁
  exact SquareComm.of_whiskerRight (rightSquare U n) (U.rUnitIso U.unit)
    ((congrArg₂ (SquareComm _ _) hj hj).mpr (h₁.comp ((squareComm_leftSquare U θ n).inv _ _)))

variable {MC : MonoidalBicategory M}

/-- The squares of a transformation of tensor products with a 1-morphism are interchanges. -/
theorem tensorEndLeft_naturality {a a' x y : M} (f : a ⟶ a') (g : x ⟶ y) :
    (tensorEndLeft (MC := MC) f).naturality g = (MC.tensorInterchange f g).symm := by
  rw [tensorInterchange_symm_eq]
  rfl

/-- The squares of a transformation of tensor products with a 1-morphism are interchanges. -/
theorem tensorEndRight_naturality {a a' x y : M} (f : a ⟶ a') (g : x ⟶ y) :
    (tensorEndRight (MC := MC) f).naturality g = MC.tensorInterchange g f := by
  rw [tensorInterchange_eq]
  rfl

variable (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
  (h : TwoHalfBraiding MC MC.tensorUnit.unit) {c : M}

/-- The squares of a half-braiding of the unit, followed by a point `g`, pass every 2-morphism. -/
theorem squareComm_endo_unit (g : MC.tensorUnit.unit ⟶ c)
    (n b : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit)
    (ζ : h.app MC.tensorUnit.unit ≫ MC.tensorHom b (𝟙 _) ≫ MC.tensorHom (𝟙 _) g ⟶
      h.app MC.tensorUnit.unit ≫ MC.tensorHom b (𝟙 _) ≫ MC.tensorHom (𝟙 _) g) :
    SquareComm (pasteNat (h.squares n) (pasteNat ((tensorRightBy MC.toTensorAssociator _).mapSquare
        (MC.tensorUnit.endSwap θ n b)) (MC.tensorInterchange n g)))
      (pasteNat (h.squares n) (pasteNat ((tensorRightBy MC.toTensorAssociator _).mapSquare
        (MC.tensorUnit.endSwap θ n b)) (MC.tensorInterchange n g))) ζ ζ := by
  obtain ⟨j, hj⟩ := exists_factorIso MC.tensorUnit θ b
  have hl := leftComp_inv_squareComm (S := MC.toTensorAssociator) (p := n) (idNat b).symm
    (idNat g).symm
  rw [pasteNat_idNat_symm, ← tensorInterchange_eq, ← tensorInterchange_eq,
    ← tensorInterchange_eq] at hl
  let e : h.app MC.tensorUnit.unit ≫ MC.tensorHom b (𝟙 _) ≫ MC.tensorHom (𝟙 _) g ≅
      h.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 _) (b ≫ g) :=
    whiskerLeftIso _ (whiskerRightIso j _ ≪≫ (leftComp _ b g).symm)
  have he := (((hj n).whiskerRight (MC.tensorInterchange n g)).comp hl).whiskerLeft (h.squares n)
  obtain ⟨ζ', hζ'⟩ : ∃ ζ' : b ≫ g ⟶ b ≫ g, h.app MC.tensorUnit.unit ◁ leftMap₂ _ ζ' =
      e.inv ≫ ζ ≫ e.hom := by
    obtain ⟨E, hE⟩ := h.isEquivalence MC.tensorUnit.unit
    have hh : IsEquivalence (h.braid.app MC.tensorUnit.unit) :=
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩
    obtain ⟨ξ, hξ⟩ := hh.exists_whiskerLeft_eq (e.inv ≫ ζ ≫ e.hom)
    obtain ⟨η, rfl⟩ := (bijective_leftMap₂_unit (C := MC) (b ≫ g) (b ≫ g)).2 ξ
    exact ⟨η, hξ⟩
  have hζ : ζ = e.hom ≫ h.app MC.tensorUnit.unit ◁ leftMap₂ _ ζ' ≫ e.inv := by
    rw [hζ']
    simp
  rw [hζ]
  exact he.comp (((tensorInterchange_squareComm' n ζ').whiskerLeft (h.squares n)).comp
    (SquareComm.inv e e he))

/-- **The squares of a generating point are central.** A square over `t` at an endomorphism of the
unit with which the generating point commutes also commutes with every 2-morphism over `t` at an
endomorphism of the unit. -/
theorem pasteOver_comm_of_point (r : PointRetraction MC.tensorUnit.unit c)
    {t : MC.tensorObj c MC.tensorUnit.unit ⟶ MC.tensorObj MC.tensorUnit.unit c}
    (γ : MC.tensorHom r.point (𝟙 MC.tensorUnit.unit) ≫ t ≅
      h.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 MC.tensorUnit.unit) r.point)
    {n b : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit}
    (σ : (tensorLeftBy MC.toTensorAssociator c).map n ≫ t ≅
      t ≫ (tensorRightBy MC.toTensorAssociator c).map n)
    (hγ : MC.tensorHom (𝟙 _) n ◁ γ.hom ≫
          (pasteNat (h.squares n) (MC.tensorInterchange n r.point)).hom =
        (pasteNat (MC.tensorInterchange r.point n).symm σ).hom ≫ γ.hom ▷ MC.tensorHom n (𝟙 c))
    (τ : (tensorLeftBy MC.toTensorAssociator c).map b ≫ t ⟶
      t ≫ (tensorRightBy MC.toTensorAssociator c).map b) :
    (tensorLeftBy MC.toTensorAssociator c).map₂ (MC.tensorUnit.endSwap θ n b).hom ▷ t ≫
        pasteOver (F := tensorLeftBy MC.toTensorAssociator c)
          (F' := tensorRightBy MC.toTensorAssociator c) τ σ.hom =
      pasteOver (F := tensorLeftBy MC.toTensorAssociator c)
          (F' := tensorRightBy MC.toTensorAssociator c) σ.hom τ ≫
        t ◁ (tensorRightBy MC.toTensorAssociator c).map₂ (MC.tensorUnit.endSwap θ n b).hom := by
  refine pasteOver_comm_of_factor (φ := tensorEndLeft (MC := MC) r.point)
    (φ' := tensorEndRight (MC := MC) r.point) (h := h.braid) (γ := γ)
    (fun h => PointTrans.hom_ext_point
      (F := tensorRightBy MC.toTensorAssociator MC.tensorUnit.unit) r h) _ ?_ ?_ τ
  · rw [tensorEndLeft_naturality, tensorEndRight_naturality]
    exact hγ
  · rw [tensorEndRight_naturality]
    exact squareComm_endo_unit θ h r.point n b

end FurtherProofs.EmergentFermions

end

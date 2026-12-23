/-
Transports of conjugates, sums of transports and transports along the unit.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Conjugates
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MatchedTensors

/-!
# Transports of conjugates

The transport of a pair of 2-morphisms along the tensor comparison of a central homomorphism is
additive and carries conjugates to conjugates. With the identity of the unit in the first factor it
is bijective.

## Main results

* `FarTopology.Fusion.Transported.related`: transports of conjugates.
* `FarTopology.Fusion.Transported.sum_left`: transports of sums.
* `FarTopology.Fusion.Transported.lNat`, `FarTopology.Fusion.existsUnique_transported_id`:
  transports along the unit.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FarTopology.Fusion

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {MZ : MonoidalBicategory Z} {C : MonoidalBicategory M}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {K : CentralHomomorphism Br C} {b d b' d' : Z} {f f' : b ⟶ d} {g g' : b' ⟶ d'}

/-- **Transports of conjugates** are conjugates. -/
theorem Transported.related {x : M} {η η' : K.map f ⟶ K.map f'} {θ θ' : K.map g ⟶ K.map g'}
    {ζ ζ' : K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g')} (h : Transported K η θ ζ)
    (h' : Transported K η' θ' ζ') (hη : Related (K.cell f) (K.cell f') x η η')
    (hθ : Related (K.cell g) (K.cell g') x θ θ') :
    Related (K.cell (MZ.tensorHom f g)) (K.cell (MZ.tensorHom f' g')) x ζ ζ' := by
  refine Related.of_whiskerLeft (K.tensorLift b b') (isEquivalence_χ K b b') ?_
  have h₁ := ((hη.tensor hθ).whiskerRight (K.tensorLift d d')).comp
    (Related.of_compatible (K.tensorLift_square f' g') x)
  have h₂ : Related (compCell (K.tensorLift b b') (K.cell (MZ.tensorHom f g)))
      (compCell (tensorCell (K.cell f) (K.cell g)) (K.tensorLift d d')) x
      (tensorComparisonNat K.χ.hom f g).inv (tensorComparisonNat K.χ.hom f g).inv :=
    LegsComm.inv ((tensorRightBy _ x).map₂Iso (tensorComparisonNat K.χ.hom f g))
      ((tensorLeftBy _ x).map₂Iso (tensorComparisonNat K.χ.hom f g)) (K.tensorLift_square f g x)
  exact (congrArg₂ (Related _ _ x) ((Iso.inv_comp_eq _).2 h) ((Iso.inv_comp_eq _).2 h')).mp
    (h₂.comp h₁)

/-- Transports are additive in the first variable. -/
theorem Transported.sum_left {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, Linear k (a ⟶ b)] (hC : C.IsLinear k) {J : Type*} {s : Finset J}
    {η : J → (K.map f ⟶ K.map f')} {θ : K.map g ⟶ K.map g'}
    {ζ : J → (K.map (MZ.tensorHom f g) ⟶ K.map (MZ.tensorHom f' g'))}
    (h : ∀ j, Transported K (η j) θ (ζ j)) :
    Transported K (∑ j ∈ s, η j) θ (∑ j ∈ s, ζ j) := by
  have := hC.toLocallyLinear
  exact (congrArg (LegsComm _ _ · _) (FurtherProofs.EmergentFermions.tensorHom₂_sum hC s η
    θ)).mpr (LegsComm.sum k h)

/-- The image of the naturality square of the left unitor removes a transport. -/
theorem Transported.lNat {η : K.map f ⟶ K.map f'}
    {ζ : K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f) ⟶
      K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f')}
    (hζ : Transported K (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) η ζ) :
    LegsComm (K.mapSquare (MZ.tensorUnit.lNat f)) (K.mapSquare (MZ.tensorUnit.lNat f')) ζ η := by
  have hL := LegsComm.congr_ends (K.γ b) (K.γ d) (K.γ_naturality f) (K.γ_naturality f')
    (C.tensorUnit.leftUnitor.hom.naturality_naturality η)
  exact LegsComm.of_pasteNat (isEquivalence_χ K MZ.tensorUnit.unit b)
    (LegsComm.of_pasteNat
      (SymBicatGeneral.isEquivalence_tensorHom C.toTensorAssociator
        ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩ ⟨𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩) hL
      (C.tensorNat_legs (LegsComm.refl _) (LegsComm.idNat η))) hζ

/-- **Tensoring with the unit on the left is bijective** on 2-morphisms between images. -/
theorem existsUnique_transported_id (ζ : K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f) ⟶
    K.map (MZ.tensorHom (𝟙 MZ.tensorUnit.unit) f')) :
    ∃! η : K.map f ⟶ K.map f', Transported K (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) η ζ := by
  have hl (c : Z) : Bicategory.IsEquivalence (K.map (MZ.tensorUnit.lApp c)) :=
    isEquivalence_map K.toPseudofunctor (FurtherNotions.UnitUnique.isEquivalence_lApp _ c)
  have ⟨_, ⟨i⟩, ⟨j⟩⟩ := hl b
  obtain ⟨η, hη⟩ := LegsComm.exists_right (x := K.map (MZ.tensorUnit.lApp b))
    (Bicategory.Equivalence.mkOfAdjointifyCounit i j) rfl (K.mapSquare (MZ.tensorUnit.lNat f))
    (K.mapSquare (MZ.tensorUnit.lNat f')) ζ
  obtain ⟨ζ', hζ'⟩ := exists_transported (𝟙 (K.map (𝟙 MZ.tensorUnit.unit))) η
  rw [LegsComm.unique_left (hl d) hη hζ'.lNat]
  exact ⟨η, hζ', fun η' h => LegsComm.unique_right (hl b) h.lNat hζ'.lNat⟩

end FarTopology.Fusion

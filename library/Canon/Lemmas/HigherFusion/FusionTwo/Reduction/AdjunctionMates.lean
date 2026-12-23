/-
The cells of adjoint module transformations are mates.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ActionLeft
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.MateSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ModuleAdjunction

/-!
# The cells of adjoint module transformations

For adjoint module transformations `θ ⊣ φ` the naturality cells of `φ` are the mates of those of
`θ` and the comparisons of `φ` the mates of those of `θ`, read along the image of the adjunction
under acting with the object.

* `HigherFusion.ModuleTwoFunctor.mateEquiv_naturality_of_adjunction`: the naturality cells.
* `HigherFusion.ModuleTwoFunctor.mateEquiv_comparison_of_adjunction`: the comparisons.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b a' b' : B} {g : a ⟶ b} {l₁ : a ⟶ a'}
  {r₁ : a' ⟶ a} {h : a' ⟶ b'} {l₂ : b ⟶ b'} {r₂ : b' ⟶ b}

/-- A law for units across two pasted squares, read on the inverse squares. -/
theorem legsComm_unit_of_pasteNat (n : g ≫ l₂ ≅ l₁ ≫ h) (m : h ≫ r₂ ≅ r₁ ≫ g)
    {η₁ : 𝟙 a ⟶ l₁ ≫ r₁} {η₂ : 𝟙 b ⟶ l₂ ≫ r₂}
    (e : g ◁ η₂ ≫ (pasteNat n m).hom = (ρ_ g ≪≫ (λ_ g).symm).hom ≫ η₁ ▷ g) :
    LegsComm (λ_ g ≪≫ (ρ_ g).symm) (sqVPaste n.symm m.symm) η₁ η₂ := by
  have hP : (sqVPaste n.symm m.symm).hom = (pasteNat n m).inv := by
    simp [sqVPaste, pasteNat]
  unfold LegsComm
  rw [hP, ← cancel_epi (ρ_ g ≪≫ (λ_ g).symm).hom, ← reassoc_of% e]
  simp

/-- The image of a unit after a merging, against the merging. -/
theorem core_unit_image {x y x₀ z : a ⟶ b} {χ : b ⟶ b'} {p : a ⟶ b'} {i i' : y ≅ x₀}
    (pre : p ≅ x₀ ≫ χ) (hi : i = i') (s : y ⟶ x) (e : z ≅ x) (e' : x ≅ z)
    (he : e'.hom = e.inv) :
    (pre.hom ≫ (i.inv ≫ s ≫ e'.hom) ▷ χ) ≫ e.hom ▷ χ =
      (pre.hom ≫ i'.inv ▷ χ) ≫ s ▷ χ := by
  subst hi
  simp [he]

end CategoryTheory.Bicategory

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F G : ModuleTwoFunctor A B}
  {θ : F ⟶ G} {φ : G ⟶ F} (adj : θ ⊣ φ)

/-- The naturality cells of a right adjoint are the mates of those of the left one. -/
theorem mateEquiv_naturality_of_adjunction {m m' : M} (x : m ⟶ m') :
    mateEquiv (appAdjunction adj m) (appAdjunction adj m') (θ.trans.naturality x).hom =
      (φ.trans.naturality x).inv := by
  refine (mate_eq_iff_legsComm (θ.trans.naturality x).symm (φ.trans.naturality x).symm).2
    (legsComm_unit_of_pasteNat _ _ ?_)
  have h := adj.unit.1.as.naturality x
  exact (congrArg (fun P => _ ≫ Iso.hom P)
    (naturality_comp_eq_pasteNat θ.trans φ.trans x).symm).trans (h.trans rfl)

/-- The comparisons of a right adjoint are the mates of those of the left one. -/
theorem mateEquiv_comparison_of_adjunction (c : C) (m : M) :
    mateEquiv ((actLeft B c).mapAdjunction (appAdjunction adj m))
        (appAdjunction adj (A.actObj c m)) (θ.comparison c m).hom =
      (φ.comparison c m).inv := by
  refine (mate_eq_iff_legsComm (θ.comparison c m).symm (φ.comparison c m).symm).2
    (legsComm_unit_of_pasteNat _ _ ?_)
  have h : F.χApp c m ◁ (appAdjunction adj (A.actObj c m)).unit ≫
      ((θ.compComparison φ c m).hom) =
      ((idComparison F c m).hom) ≫
        (actLeft B c).map₂ (appAdjunction adj m).unit ▷ F.χApp c m := adj.unit.2 c m
  rw [← cancel_mono ((B.mergeRight c (θ.trans.app m) (φ.trans.app m)).hom ▷ F.χApp c m),
    Category.assoc, ← Transformation.compComparison_hom, h]
  refine Eq.trans ?_ (core_unit_image (ρ_ (F.χApp c m) ≪≫ (λ_ (F.χApp c m)).symm)
    (Iso.ext (actLeft_mapId_hom B c (F.obj m)) :
      (actLeft B c).mapId (F.obj m) = B.actIdIso c (F.obj m))
    ((actLeft B c).map₂ (appAdjunction adj m).unit)
    (B.mergeRight c (θ.trans.app m) (φ.trans.app m))
    ((actLeft B c).mapComp (θ.trans.app m) (φ.trans.app m))
    (actLeft_mapComp_hom B c (θ.trans.app m) (φ.trans.app m))).symm
  exact congrArg (· ≫ _) (by simp [idComparison]; rfl)

end HigherFusion.ModuleTwoFunctor

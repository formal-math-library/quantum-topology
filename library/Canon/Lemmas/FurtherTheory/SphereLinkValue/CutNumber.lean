import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedPairs
import Canon.Lemmas.Lyubashenko.PowLegs

/-!
# The number of a tangle whose strings join the two ends of each pair

Such a tangle induces a morphism from a tensor power of the coend, whose composite with the power of
a morphism `Λ` from the unit object is the number of the tangle. A tangle below it whose values come
from a morphism of tensor powers acts by this morphism.

## Main definitions and results

* `FurtherTheory.lineLegs`: the morphisms from the colours of the ends to the power of the coend.
* `FurtherTheory.cutNumber`: the number of a tangle.
* `FurtherTheory.Carries`: the values of a tangle come from a morphism of tensor powers.
* `FurtherTheory.cutNumber_comp`: such a tangle below another one.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous TangleB.RibbonCat

namespace FurtherTheory

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F)

/-- The identification of an object with the dual of its left dual. -/
noncomputable abbrev leftDualIso (X : C) : X ≅ ((ᘁX : C)ᘁ : C) :=
  rightDualIso (X := (ᘁX : C)) (Y₁ := X) inferInstance (RightRigidCategory.rightDual (ᘁX : C)).exact

/-- The morphism to the coend from the objects of the two ends of a pair. -/
noncomputable def endLeg (X : C) : ((ᘁX : C)ᘁ : C) ⊗ (ᘁX : C) ⟶ F :=
  (leftDualIso X).inv ▷ (ᘁX : C) ≫ i X

/-- The morphism to the power of the coend from the objects of the ends of all pairs. -/
noncomputable def lineLegs (m : ℕ) (X : Fin m → C) :
    listObj signedObj (cutColours m X) ⟶ BraidRep.tensorPow F m :=
  (cutObjIso m X).inv ≫ legs i m X

/-- The morphism for a first pair and further ones. -/
theorem lineLegs_succ (m : ℕ) (X : Fin (m + 1) → C) :
    lineLegs i (m + 1) X = (α_ ((ᘁ(X 0) : C)ᘁ : C) (ᘁ(X 0) : C) _).inv ≫
      (endLeg i (X 0) ⊗ₘ lineLegs i m fun j => X j.succ) := by
  have h : lineLegs i (m + 1) X = ((α_ ((ᘁ(X 0) : C)ᘁ : C) (ᘁ(X 0) : C) _).inv ≫
      ((leftDualIso (X 0)).inv ▷ (ᘁ(X 0) : C) ⊗ₘ (cutObjIso m fun j => X j.succ).inv)) ≫
        𝟙 _ ≫ (i (X 0) ⊗ₘ legs i m fun j => X j.succ) := rfl
  rw [h, Category.id_comp, Category.assoc, tensorHom_comp_tensorHom]
  rfl

variable {i} [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) (hF : TensorCat.IsDualCoend (𝟭 C) F i)

/-- The induced morphism, read on the colours of the ends. -/
theorem isInducedMorphism_iff {m : ℕ} {f : FT.of (cutWord m) ⟶ FT.of []}
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f L)
    {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C} :
    IsInducedMorphism hθ (𝟭 C) hF hf Φ ↔
      ∀ X : Fin m → C, lineLegs i m X ≫ Φ = FramedHom.cval hθ f (cutColours m X) [] := by
  refine forall_congr' fun X => ?_
  rw [cTangleMorphism_eq_cval hθ hf X, lineLegs, Category.assoc, Iso.inv_comp_eq]
  exact ⟨fun h => h.trans (Category.comp_id _), fun h => h.trans (Category.comp_id _).symm⟩

include hF in
/-- A tangle whose strings join the two ends of each pair induces one morphism. -/
theorem IsCut.existsUnique {m : ℕ} {f : FramedHom (cutWord m) []} (hf : IsCut f) :
    ∃! Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C,
      ∀ X : Fin m → C, lineLegs i m X ≫ Φ = f.cval hθ (cutColours m X) [] := by
  obtain ⟨L, hL⟩ := exists_isCutTangle_of_admits (f := f) hf.1 hf.2
  exact (existsUnique_congr fun Φ => isInducedMorphism_iff hθ hF hL).1
    (hL.existsUnique_isInducedMorphism hθ hF)

open Classical in
/-- The number at `Λ` of a tangle whose strings join the two ends of each pair. -/
noncomputable def cutNumber (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (Λ : 𝟙_ C ⟶ F) (m : ℕ)
    (f : FramedHom (cutWord m) []) : 𝟙_ C ⟶ 𝟙_ C :=
  if h : ∃ Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C,
    ∀ X : Fin m → C, lineLegs i m X ≫ Φ = f.cval hθ (cutColours m X) [] then
      powPoint Λ m ≫ h.choose else 𝟙 _

include hF in
theorem cutNumber_eq {m : ℕ} {f : FramedHom (cutWord m) []} (hf : IsCut f) (Λ : 𝟙_ C ⟶ F)
    {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C}
    (hΦ : ∀ X : Fin m → C, lineLegs i m X ≫ Φ = f.cval hθ (cutColours m X) []) :
    cutNumber hθ i Λ m f = powPoint Λ m ≫ Φ := by
  have h : ∃ Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C,
    ∀ X : Fin m → C, lineLegs i m X ≫ Φ = f.cval hθ (cutColours m X) [] := ⟨Φ, hΦ⟩
  rw [cutNumber, dif_pos h, (hf.existsUnique hθ hF).unique hΦ h.choose_spec]

/-- The number of the link of a tangle. -/
theorem linkNumber_eq_cutNumber {m : ℕ} {f : FT.of (cutWord m) ⟶ FT.of []}
    {L : Knot.FramedLink (ℝ × ℝ × ℝ) m} (hf : IsCutTangle f L)
    {Φ : BraidRep.tensorPow F m ⟶ 𝟙_ C} (hΦ : IsInducedMorphism hθ (𝟭 C) hF hf Φ)
    (Λ : 𝟙_ C ⟶ F) : linkNumber hθ (𝟭 C) hΦ Λ = cutNumber hθ i Λ m f := by
  rw [cutNumber_eq hθ hF ⟨hf.1, hf.2.1⟩ Λ ((isInducedMorphism_iff hθ hF hf).1 hΦ)]
  apply (𝟭 C).map_injective
  rw [linkNumber, Functor.map_preimage]
  exact (Category.id_comp _).trans (congrArg (powPoint Λ m ≫ ·) (Category.comp_id _))

/-- The values of the tangle `g` between two lines of pairs come from the morphism `G` of powers of
the coend. -/
def Carries (θ : 𝟭 C ≅ 𝟭 C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {a b : ℕ}
    (g : FramedHom (cutWord a) (cutWord b))
    (G : BraidRep.tensorPow F a ⟶ BraidRep.tensorPow F b) : Prop :=
  ∀ X : Fin a → C, ∃ (Y : Fin b → C)
    (φ : listObj signedObj (cutColours a X) ⟶ listObj signedObj (cutColours b Y)),
    FramedHom.HasValue θ g (cutColours a X) (cutColours b Y) φ ∧
      φ ≫ lineLegs i b Y = lineLegs i a X ≫ G

include hF in
/-- **A tangle that acts on the powers of the coend**, below another tangle. -/
theorem cutNumber_comp {a b : ℕ} {g : FramedHom (cutWord a) (cutWord b)}
    {G : BraidRep.tensorPow F a ⟶ BraidRep.tensorPow F b} (hG : Carries θ i g G)
    {f : FramedHom (cutWord b) []} (hf : IsCut f) (h : IsCut (FramedHom.stacking.comp g f))
    (Λ : 𝟙_ C ⟶ F) {Φ : BraidRep.tensorPow F b ⟶ 𝟙_ C}
    (hΦ : ∀ X : Fin b → C, lineLegs i b X ≫ Φ = f.cval hθ (cutColours b X) []) :
    cutNumber hθ i Λ a (FramedHom.stacking.comp g f) = powPoint Λ a ≫ G ≫ Φ := by
  refine cutNumber_eq hθ hF h Λ fun X => ?_
  obtain ⟨Y, φ, hφ, e⟩ := hG X
  obtain ⟨L, hL⟩ := exists_isCutTangle_of_admits (f := f) hf.1 hf.2
  rw [← Category.assoc, ← e, Category.assoc, hΦ]
  exact (hφ.comp (FramedHom.hasValue_cval (vt := []) hθ hf.1 (hL.admits_cutColours Y)
    (cutColours_map_snd b Y) rfl)).eq_cval hθ h.1

end FurtherTheory

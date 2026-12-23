import Canon.CategoryTheory.Monoidal.Cartesian.RightAction
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Right actions of a group object and Mathlib's module objects

In a cartesian monoidal category with a braiding, the right actions of a group object `G` on `X`
(`CategoryTheory.GrpObj.RightAction`) are Mathlib's module objects over `G`: the element `g` acts
from the left as its inverse acts from the right.

## Main results

* `FurtherNotions.MathlibLinks.exists_bijective_modObj`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

namespace FurtherNotions.MathlibLinks

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {G X : C} [GrpObj G]

/-- On points, acting by the unit and by a product. -/
theorem lift_act (a : GrpObj.RightAction G X) {T : C} (x : T ⟶ X) (g h : T ⟶ G) :
    lift x 1 ≫ a.act = x ∧ lift (lift x g ≫ a.act) h ≫ a.act = lift x (g * h) ≫ a.act := by
  constructor
  · have h : lift x (1 : T ⟶ G) = x ≫ (ρ_ X).inv ≫ X ◁ η[G] := by
      ext <;> simp [Hom.one_def]
    rw [h, Category.assoc, Category.assoc, a.unit, Category.comp_id]
  · simpa [Hom.mul_def, ← lift_whiskerRight_assoc] using congr(lift (lift x g) h ≫ $(a.assoc))

/-- On points, the same for Mathlib's actions, which are left actions. -/
theorem lift_smul (m : ModObj G X) {T : C} (x : T ⟶ X) (g h : T ⟶ G) :
    lift 1 x ≫ m.smul = x ∧ lift g (lift h x ≫ m.smul) ≫ m.smul = lift (g * h) x ≫ m.smul := by
  have h1 : η[G] ▷ X ≫ m.smul = (λ_ X).hom := m.one_smul
  have h2 : μ[G] ▷ X ≫ m.smul = (α_ G G X).hom ≫ G ◁ m.smul ≫ m.smul := m.mul_smul
  constructor
  · have h : lift (1 : T ⟶ G) x = x ≫ (λ_ X).inv ≫ η[G] ▷ X := by
      ext <;> simp [Hom.one_def]
    rw [h, Category.assoc, Category.assoc, h1, Iso.inv_hom_id, Category.comp_id]
  · have h3 := congr(lift (lift g h) x ≫ $h2)
    rw [lift_whiskerRight_assoc, lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc] at h3
    rw [Hom.mul_def, h3]

/-- The right action that a left action gives: `x · g = g⁻¹ • x`. -/
def rightActionOfModObj (m : ModObj G X) : GrpObj.RightAction G X where
  act := lift (snd X G)⁻¹ (fst X G) ≫ m.smul
  assoc := by
    have ha {T : C} (x : T ⟶ X) (g : T ⟶ G) :
        lift x g ≫ lift (snd X G)⁻¹ (fst X G) ≫ m.smul = lift g⁻¹ x ≫ m.smul := by
      rw [comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst]
    have h1 : lift (lift (fst (X ⊗ G) G ≫ fst X G) (fst (X ⊗ G) G ≫ snd X G)) (snd _ _) =
        𝟙 ((X ⊗ G) ⊗ G) := by ext <;> simp
    rw [← cancel_epi (𝟙 ((X ⊗ G) ⊗ G)), ← h1, lift_whiskerRight_assoc,
      lift_lift_associator_hom_assoc, lift_whiskerLeft_assoc, ← Hom.mul_def, ha, ha, ha,
      (lift_smul m _ _ _).2, mul_inv_rev]
  unit := by
    have h : (ρ_ X).inv ≫ X ◁ η[G] = lift (𝟙 X) 1 := by ext <;> simp [Hom.one_def]
    rw [reassoc_of% h, comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, inv_one,
      (lift_smul m _ 1 1).1]

variable [BraidedCategory C]

/-- Right actions of a group object correspond to Mathlib's actions, which are left actions, by
`g • x = x · g⁻¹`. -/
theorem exists_bijective_modObj : ∃ φ : GrpObj.RightAction G X → ModObj G X,
    Function.Bijective φ ∧ ∀ a, (φ a).smul = (β_ G X).hom ≫ X ◁ ι[G] ≫ a.act := by
  have hs (a : X ⊗ G ⟶ X) {T : C} (g : T ⟶ G) (x : T ⟶ X) :
      lift g x ≫ (β_ G X).hom ≫ X ◁ ι[G] ≫ a = lift x g⁻¹ ≫ a := by
    have h1 : lift g x ≫ (β_ G X).hom = lift x g := by ext <;> simp
    rw [reassoc_of% h1, lift_whiskerLeft_assoc, Hom.inv_def]
  refine ⟨fun a => { smul := (β_ G X).hom ≫ X ◁ ι[G] ≫ a.act, one_smul := ?_, mul_smul := ?_ },
    ⟨fun a b h => ?_, fun m => ⟨rightActionOfModObj m, ?_⟩⟩, fun a => rfl⟩
  · change η[G] ▷ X ≫ _ = (λ_ X).hom
    have h : η[G] ▷ X = lift 1 (snd (𝟙_ C) X) := by
      ext <;> simp [Hom.one_def, toUnit_unique (fst (𝟙_ C) X) (toUnit _)]
    rw [h, hs, inv_one, (lift_act a _ 1 1).1, leftUnitor_hom]
  · change μ[G] ▷ X ≫ _ = (α_ G G X).hom ≫ G ◁ _ ≫ _
    have h1 : μ[G] ▷ X = lift (fst (G ⊗ G) X ≫ fst G G * fst (G ⊗ G) X ≫ snd G G) (snd _ _) := by
      ext <;> simp [Hom.mul_def]
    have h2 (s : G ⊗ X ⟶ X) : (α_ G G X).hom ≫ G ◁ s =
        lift (fst (G ⊗ G) X ≫ fst G G) (lift (fst (G ⊗ G) X ≫ snd G G) (snd _ _) ≫ s) := by
      ext
      · simp
      · rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc]
        congr 1
        ext <;> simp
    rw [h1, hs, reassoc_of% h2, hs, hs, (lift_act a _ _ _).2, mul_inv_rev]
  · have h' : (β_ G X).hom ≫ X ◁ ι[G] ≫ a.act = (β_ G X).hom ≫ X ◁ ι[G] ≫ b.act :=
      congrArg (fun m : ModObj G X => m.smul) h
    have h2 : a.act = b.act := by
      have h3 := congr(lift (snd X G)⁻¹ (fst X G) ≫ $h')
      simpa only [hs, inv_inv, lift_fst_snd, Category.id_comp] using h3
    cases a; cases b; congr
  · ext
    change (β_ G X).hom ≫ X ◁ ι[G] ≫ lift (snd X G)⁻¹ (fst X G) ≫ m.smul = m.smul
    have h := hs (lift (snd X G)⁻¹ (fst X G) ≫ m.smul) (fst G X) (snd G X)
    rw [lift_fst_snd, Category.id_comp] at h
    rw [h, comp_lift_assoc, GrpObj.comp_inv, lift_snd, lift_fst, inv_inv, lift_fst_snd,
      Category.id_comp]

end FurtherNotions.MathlibLinks

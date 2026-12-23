/-
Functors with a pair of natural tensorators that are associative together.
-/
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Correcting a mixed tensorator to a monoidal structure

Let `F : C ⥤ D` be a functor between monoidal categories with two natural families of isomorphisms
`μP, μQ : F a ⊗ F b ≅ F (a ⊗ b)`, such that the hexagon of associativity commutes when `μP` is
put in the first bracketing at the pair `(a, b)` and `μQ` at the three other places. Then `F` is
monoidal: with `r a` the automorphism of `F a` that `μQ a (𝟙_ C)` and the unit isomorphism give,
the family `(r a)⁻¹ ▷ F b ≫ μQ a b` is associative and unital.
-/

namespace FusionFieldTheory.Coherence

open CategoryTheory MonoidalCategory

variable {C D : Type*} [Category C] [MonoidalCategory C] [Category D] [MonoidalCategory D]
  {F : C ⥤ D} (ι : 𝟙_ D ≅ F.obj (𝟙_ C))
  (μ : ∀ a b, F.obj a ⊗ F.obj b ≅ F.obj (a ⊗ b))

/-- The automorphism of `F a` that a tensorator gives at the pair `(a, 𝟙)`. -/
def unitDefect (a : C) : F.obj a ≅ F.obj a :=
  (ρ_ (F.obj a)).symm ≪≫ whiskerLeftIso (F.obj a) ι ≪≫ μ a (𝟙_ C) ≪≫ F.mapIso (ρ_ a)

/-- The tensorator `μ` corrected by its unit defect in the first variable. -/
def corrected (a b : C) : F.obj a ⊗ F.obj b ≅ F.obj (a ⊗ b) :=
  whiskerRightIso (unitDefect ι μ a).symm (F.obj b) ≪≫ μ a b

/-- The unit defect is natural. -/
theorem unitDefect_naturality
    (hl : ∀ {a a' : C} (f : a ⟶ a') (b : C),
      F.map f ▷ F.obj b ≫ (μ a' b).hom = (μ a b).hom ≫ F.map (f ▷ b))
    {a a' : C} (f : a ⟶ a') :
    F.map f ≫ (unitDefect ι μ a').hom = (unitDefect ι μ a).hom ≫ F.map f := by
  simp only [unitDefect, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, reassoc_of% (hl f _),
    ← F.map_comp, ← F.map_comp, rightUnitor_naturality]

/-- If a tensorator `μP` and the tensorator `μ` satisfy the mixed hexagon, `μ` corrected by its
unit defect makes `F` monoidal. -/
theorem exists_monoidal_of_mixed (μP : ∀ a b, F.obj a ⊗ F.obj b ≅ F.obj (a ⊗ b))
    (hr : ∀ (a : C) {b b' : C} (g : b ⟶ b'),
      F.obj a ◁ F.map g ≫ (μ a b').hom = (μ a b).hom ≫ F.map (a ◁ g))
    (hl : ∀ {a a' : C} (f : a ⟶ a') (b : C),
      F.map f ▷ F.obj b ≫ (μ a' b).hom = (μ a b).hom ≫ F.map (f ▷ b))
    (H : ∀ a b c, (μP a b).hom ▷ F.obj c ≫ (μ (a ⊗ b) c).hom ≫ F.map (α_ a b c).hom =
      (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫ F.obj a ◁ (μ b c).hom ≫ (μ a (b ⊗ c)).hom) :
    ∃ _h : F.Monoidal, ∀ a b, Functor.LaxMonoidal.μ F a b = (corrected ι μ a b).hom := by
  let r := unitDefect ι μ
  -- the mixed hexagon at a unit
  have key : ∀ a b, (μP a b).hom ≫ (r (a ⊗ b)).hom = F.obj a ◁ (r b).hom ≫ (μ a b).hom := by
    intro a b
    have h := (F.obj a ⊗ F.obj b) ◁ ι.hom ≫= congrArg (· ≫ F.map (a ◁ (ρ_ b).hom)) (H a b (𝟙_ C))
    simp only [Category.assoc] at h
    rw [← F.map_comp, ← rightUnitor_tensor_hom, reassoc_of% (whisker_exchange (μP a b).hom ι.hom),
      ← hr, associator_naturality_right_assoc] at h
    simp only [r, unitDefect, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
      ← cancel_epi (ρ_ (F.obj a ⊗ F.obj b)).hom]
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id_assoc, h, rightUnitor_tensor_hom,
      Category.assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc, whiskerLeft_comp_assoc,
      whiskerLeft_hom_inv_assoc]
  have key' : ∀ a b, (μ a b).hom ≫ (r (a ⊗ b)).inv = F.obj a ◁ (r b).inv ≫ (μP a b).hom := by
    intro a b
    rw [Iso.comp_inv_eq, Category.assoc, key, whiskerLeft_inv_hom_assoc]
  have hr' : ∀ (a : C) {b b' : C} (g : b ⟶ b'), F.obj a ◁ F.map g ≫ (corrected ι μ a b').hom =
      (corrected ι μ a b).hom ≫ F.map (a ◁ g) := by
    intro a b b' g
    simp only [corrected, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [whisker_exchange_assoc, hr, Category.assoc]
  have hl' : ∀ {a a' : C} (f : a ⟶ a') (b : C), F.map f ▷ F.obj b ≫ (corrected ι μ a' b).hom =
      (corrected ι μ a b).hom ≫ F.map (f ▷ b) := by
    intro a a' f b
    simp only [corrected, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    have hn : F.map f ≫ (r a').inv = (r a).inv ≫ F.map f := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (unitDefect_naturality ι μ hl f).symm
    rw [← comp_whiskerRight_assoc, hn, comp_whiskerRight_assoc, hl, Category.assoc]
  have assoc : ∀ a b c, (corrected ι μ a b).hom ▷ F.obj c ≫ (corrected ι μ (a ⊗ b) c).hom ≫
      F.map (α_ a b c).hom = (α_ (F.obj a) (F.obj b) (F.obj c)).hom ≫
        F.obj a ◁ (corrected ι μ b c).hom ≫ (corrected ι μ a (b ⊗ c)).hom := by
    intro a b c
    simp only [corrected, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc,
      comp_whiskerRight, whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc _ (r (a ⊗ b)).inv, key', comp_whiskerRight_assoc, H,
      associator_naturality_middle_assoc, associator_naturality_left_assoc,
      whisker_exchange_assoc (r a).inv (μ b c).hom, ← whisker_exchange_assoc (r a).inv]
  have hru : ∀ a, (ρ_ (F.obj a)).hom =
      F.obj a ◁ ι.hom ≫ (corrected ι μ a (𝟙_ C)).hom ≫ F.map (ρ_ a).hom := by
    intro a
    simp only [corrected, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
    rw [whisker_exchange_assoc, ← cancel_epi (ρ_ (F.obj a)).inv, Iso.inv_hom_id,
      ← rightUnitor_inv_naturality_assoc]
    exact ((r a).inv_hom_id).symm.trans (by simp [r, unitDefect])
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := ι
      μIso := corrected ι μ
      μIso_hom_natural_left := fun f b => hl' f b
      μIso_hom_natural_right := fun a f => hr' a f
      associativity := assoc
      left_unitality := fun b => ?_
      right_unitality := hru }, fun a b => rfl⟩
  -- associativity at a middle unit reduces the left unit law to the right one
  have e : F.obj (𝟙_ C) ◁
      (ι.hom ▷ F.obj b ≫ (corrected ι μ (𝟙_ C) b).hom ≫ F.map (λ_ b).hom) =
        F.obj (𝟙_ C) ◁ (λ_ (F.obj b)).hom := by
    rw [← cancel_mono (corrected ι μ (𝟙_ C) b).hom, ← cancel_epi (α_ _ _ _).hom]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [hr', ← associator_naturality_middle_assoc, ← reassoc_of% (assoc (𝟙_ C) (𝟙_ C) b),
      ← F.map_comp, triangle, triangle_assoc, hru (𝟙_ C)]
    simp only [comp_whiskerRight, Category.assoc]
    rw [hl']
  exact ((whiskerLeft_iff _ _).1 (by
    rw [← cancel_mono (ι.hom ▷ F.obj b), whisker_exchange, whisker_exchange, e])).symm

end FusionFieldTheory.Coherence

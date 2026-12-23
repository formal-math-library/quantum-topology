import Canon.Lemmas.LatticeConjectures.Modular.SheetedWord

/-!
# Paired caps

Caps of sheeted words that are paired take up changes of their words, do not depend on the
bracket and may be crossed.

## Main results

* `LatticeConjectures.Modular.pairCap_assoc`, `LatticeConjectures.Modular.pairCap_assoc_inv`:
  the bracket does not matter.
* `LatticeConjectures.Modular.map_crossing_pairCap`: two caps may be crossed.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace LatticeConjectures.Modular

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {p q r q' : C × C}

/-- A change of the second word goes into the second cap. -/
@[reassoc]
theorem map_whiskerLeft_pairCap (g : q ⟶ q') (κ : (tensor C).obj p ⟶ 𝟙_ C)
    (κ' : (tensor C).obj q' ⟶ 𝟙_ C) :
    (tensor C).map (p ◁ g) ≫ pairCap κ κ' = pairCap κ ((tensor C).map g ≫ κ') := by
  rw [pairCap, pairCap, ← Functor.OplaxMonoidal.δ_natural_right_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A change of the first word goes into the first cap. -/
@[reassoc]
theorem map_whiskerRight_pairCap (g : q ⟶ q') (κ : (tensor C).obj q' ⟶ 𝟙_ C)
    (κ' : (tensor C).obj p ⟶ 𝟙_ C) :
    (tensor C).map (g ▷ p) ≫ pairCap κ κ' = pairCap ((tensor C).map g ≫ κ) κ' := by
  rw [pairCap, pairCap, ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [BraidedCategory C] in
/-- Three morphisms to the unit in two brackets. -/
theorem tensorHom_unit_assoc {W P Q R PQ QR : C} {a : W ⟶ P ⊗ QR} {b : QR ⟶ Q ⊗ R}
    {a' : W ⟶ PQ ⊗ R} {b' : PQ ⟶ P ⊗ Q} (h : a' ≫ b' ▷ R ≫ (α_ P Q R).hom = a ≫ P ◁ b)
    (f : P ⟶ 𝟙_ C) (g : Q ⟶ 𝟙_ C) (k : R ⟶ 𝟙_ C) :
    a ≫ (f ⊗ₘ (b ≫ (g ⊗ₘ k) ≫ (λ_ _).hom)) ≫ (λ_ _).hom =
      a' ≫ ((b' ≫ (f ⊗ₘ g) ≫ (λ_ _).hom) ⊗ₘ k) ≫ (λ_ _).hom := by
  calc
    _ = (a ≫ P ◁ b) ≫ (f ⊗ₘ (g ⊗ₘ k)) ≫ (𝟙_ C) ◁ (λ_ _).hom ≫ (λ_ _).hom := by
      simp only [tensorHom_def']; monoidal
    _ = _ := by
      rw [← h, ← whiskerRight_comp_tensorHom b' ((f ⊗ₘ g) ≫ (λ_ _).hom) k]
      simp only [tensorHom_def']; monoidal

/-- Three paired caps do not depend on the bracket. -/
theorem pairCap_assoc (κp : (tensor C).obj p ⟶ 𝟙_ C) (κq : (tensor C).obj q ⟶ 𝟙_ C)
    (κr : (tensor C).obj r ⟶ 𝟙_ C) :
    (tensor C).map (α_ p q r).hom ≫ pairCap κp (pairCap κq κr) =
      pairCap (pairCap κp κq) κr := by
  rw [pairCap, pairCap, pairCap, pairCap, ← Category.assoc ((tensor C).map _)]
  exact tensorHom_unit_assoc
    ((Functor.OplaxMonoidal.associativity (F := tensor C) p q r).trans (Category.assoc _ _ _).symm)
    κp κq κr

/-- Two paired caps may be crossed. -/
theorem map_crossing_pairCap (κp : (tensor C).obj p ⟶ 𝟙_ C) (κq : (tensor C).obj q ⟶ 𝟙_ C) :
    (tensor C).map (crossing p q).hom ≫ pairCap κq κp = pairCap κp κq := by
  rw [← cancel_epi (μ (tensor C) p q), reassoc_of% μ_map_crossing, pairCap, pairCap,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def κq κp,
    Category.assoc, ← reassoc_of% half_naturality, half_unit]
  simp only [tensorHom_def']
  monoidal

/-- Three paired caps do not depend on the bracket, read backwards. -/
theorem pairCap_assoc_inv (κp : (tensor C).obj p ⟶ 𝟙_ C) (κq : (tensor C).obj q ⟶ 𝟙_ C)
    (κr : (tensor C).obj r ⟶ 𝟙_ C) :
    (tensor C).map (α_ p q r).inv ≫ pairCap (pairCap κp κq) κr =
      pairCap κp (pairCap κq κr) := by
  rw [← pairCap_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, Functor.map_id, Category.id_comp]

end LatticeConjectures.Modular

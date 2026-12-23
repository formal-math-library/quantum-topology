/-
A map of two lines that passes the map forth through squares of the levels.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMaps

/-!
# The map forth through three squares

If the map forth is a map between the outer levels read through their identifications with the
stages, then a map of tuples at the other places commutes with it up to a unit as soon as it
becomes, at both ends, maps of the levels that commute with that map.

## Main results

* `FoamCat.exists_bandFwd_of_squares`: the generator passes the map forth.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

namespace FoamCat

open ShiftedDottedTL

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {D : Type 1} [Category.{0} D] [Preadditive D]
  [Linear k D] [HasFiniteBiproducts D] {i : Fin (n + 1)}
  {Φ Φ' : (Fin (n + 1) → ShiftedDottedTL k) ⥤ D} {w : (Fin n → ℕ) → ℕ}

omit [CharZero k] [HasFiniteBiproducts D] in
/-- **A map of tuples passes the map forth** if it passes the three maps it is made of; the unit
is the product of those of the squares. -/
theorem exists_bandFwd_of_squares
    (L : ∀ t μ, BandLevels k (Ind D) (indLine i Φ t μ) (indLine i Φ' t μ) (w μ))
    {t t₁ : Fin n → ℤ} {μ μ₁ : Fin n → ℕ}
    (g : (otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t μ) ⟶
      (otherPlaces (ShiftedDottedTL k) i).obj (powerTuple k t₁ μ₁)) (hw : w μ₁ = w μ) (m : ℕ)
    {X X' Y Y' : Ind D} (A : X ≅ (indLine i Φ t μ).obj (strandPower k m))
    (B : X' ≅ (indLine i Φ' t μ).obj (strandPower k (m + w μ)))
    (A₁ : Y ≅ (indLine i Φ t₁ μ₁).obj (strandPower k m))
    (B₁ : Y' ≅ (indLine i Φ' t₁ μ₁).obj (strandPower k (m + w μ))) {S : X ⟶ X'} {S₁ : Y ⟶ Y'}
    {Γ : X ⟶ Y} {Γ' : X' ⟶ Y'}
    (hL : (L t μ).fwdMap m = A.inv ≫ S ≫ B.hom)
    (hL₁ : (L t₁ μ₁).fwdMap m = A₁.inv ≫ S₁ ≫ B₁.hom ≫ eqToHom (by rw [hw]))
    {c₁ c₂ c₃ : kˣ}
    (h₁ : Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map g) ≫ A₁.inv =
      (c₁ : k) • (A.inv ≫ Γ))
    (h₂ : Γ ≫ S₁ = (c₂ : k) • (S ≫ Γ'))
    (h₃ : Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k (m + w μ))).map g) ≫ B₁.inv =
      (c₃ : k) • (B.inv ≫ Γ'))
    {Z : Ind D} (h : ∀ l, (indLine i Φ' t₁ μ₁).obj (strandPower k l) ⟶ Z) :
    Ind.yoneda.map (((insertPowers i Φ).obj (strandPower k m)).map g ≫ bandFwd L t₁ μ₁ m) ≫
        h (m + w μ₁) =
      ((c₁ * c₂ * c₃⁻¹ : kˣ) : k) • (Ind.yoneda.map (bandFwd L t μ m ≫
        ((insertPowers i Φ').obj (strandPower k (m + w μ))).map g) ≫ h (m + w μ)) := by
  have hh : ∀ {l : ℕ} (e : m + w μ = l),
      eqToHom (congrArg (fun l => (indLine i Φ' t₁ μ₁).obj (strandPower k l)) e) ≫ h l =
        h (m + w μ) := by
    rintro _ rfl
    exact Category.id_comp _
  have h₃' : Γ' ≫ B₁.hom = ((c₃⁻¹ : kˣ) : k) •
      (B.hom ≫ Ind.yoneda.map (((insertPowers i Φ').obj (strandPower k (m + w μ))).map g)) := by
    rw [← cancel_epi B.inv, Linear.comp_smul, B.inv_hom_id_assoc, ← cancel_mono B₁.inv,
      Linear.smul_comp, Category.assoc, Category.assoc, B₁.hom_inv_id, Category.comp_id, h₃,
      smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simp only [bandFwd, Functor.map_comp, Functor.map_preimage, Category.assoc, hL, hL₁]
  rw [hh (by rw [hw]), reassoc_of% h₁]
  simp only [Linear.smul_comp, Category.assoc]
  rw [reassoc_of% h₂]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
  rw [reassoc_of% h₃']
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul, ← Units.val_mul]

end FoamCat

end

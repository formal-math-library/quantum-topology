import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tensoring a self-dual object with an invertible object of order two

Let `G ⊗ G ≅ 𝟙`, let the braiding of `G` with itself be `g` and the double braiding of `X` and
`G` be `m`.

* `TubaWenzl.HasEigenvalues.tensor_invertible`: the eigenvalues of `X ⊗ G` are those of `X`
  multiplied by `m g`.
* `TubaWenzl.double_braiding_tensor`, `TubaWenzl.double_braiding_eq`: double braidings with `G`
  multiply along tensor products and are equal for objects with a morphism between them.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X G : C}

/-- The braiding of `X ⊗ G` with itself, in the order `X ⊗ X ⊗ G ⊗ G`. -/
theorem braiding_tensor_invertible {m g : k} (hm : (β_ X G).hom ≫ (β_ G X).hom = m • 𝟙 _)
    (hg : (β_ G G).hom = g • 𝟙 _) :
    (β_ (X ⊗ G) (X ⊗ G)).hom ≫ tensorμ X G X G =
      (m * g) • (tensorμ X G X G ≫ (β_ X X).hom ▷ (G ⊗ G)) := by
  calc (β_ (X ⊗ G) (X ⊗ G)).hom ≫ tensorμ X G X G
      = 𝟙 _ ⊗≫ X ◁ (β_ G X).hom ▷ G ⊗≫ X ◁ X ◁ (β_ G G).hom ⊗≫ (β_ X X).hom ▷ G ▷ G ⊗≫
          X ◁ ((β_ X G).hom ≫ (β_ G X).hom) ▷ G ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_tensor_left_hom X G (X ⊗ G),
          BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
        simp only [tensorμ]
        monoidal
    _ = (m * g) • (𝟙 _ ⊗≫ X ◁ (β_ G X).hom ▷ G ⊗≫ X ◁ X ◁ 𝟙 (G ⊗ G) ⊗≫ (β_ X X).hom ▷ G ▷ G ⊗≫
          X ◁ 𝟙 (X ⊗ G) ▷ G ⊗≫ 𝟙 _) := by
        rw [hm, hg]
        simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
          Linear.smul_comp, Linear.comp_smul, smul_smul]
    _ = (m * g) • (tensorμ X G X G ≫ (β_ X X).hom ▷ (G ⊗ G)) := by
        congr 1
        simp only [tensorμ]
        monoidal

/-- **Tensoring with an invertible object of order two** multiplies the eigenvalues by `m g`. -/
theorem HasEigenvalues.tensor_invertible (u : G ⊗ G ≅ 𝟙_ C) {Y Z : C} {a b c m g : k}
    (hm : (β_ X G).hom ≫ (β_ G X).hom = m • 𝟙 _) (hg : (β_ G G).hom = g • 𝟙 _)
    (h : HasEigenvalues X Y Z a b c) :
    HasEigenvalues (X ⊗ G) Y Z (m * g * a) (m * g * b) (m * g * c) := by
  let Ψ : (X ⊗ G) ⊗ (X ⊗ G) ≅ X ⊗ X :=
    { hom := tensorμ X G X G ≫ (X ⊗ X) ◁ u.hom ≫ (ρ_ _).hom
      inv := (ρ_ _).inv ≫ (X ⊗ X) ◁ u.inv ≫ tensorδ X G X G
      hom_inv_id := by simp
      inv_hom_id := by simp }
  have hΨ : (β_ (X ⊗ G) (X ⊗ G)).hom ≫ Ψ.hom = (m * g) • (Ψ.hom ≫ (β_ X X).hom) := by
    simp only [Ψ, reassoc_of% braiding_tensor_invertible hm hg, Linear.smul_comp, Category.assoc]
    congr 2
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  have key : ∀ {T : C} {e : k}, Nontrivial (T ⟶ X ⊗ X) ∧ rSymbol k X X T = e • LinearMap.id →
      Nontrivial (T ⟶ (X ⊗ G) ⊗ (X ⊗ G)) ∧
        rSymbol k (X ⊗ G) (X ⊗ G) T = (m * g * e) • LinearMap.id := fun {T e} ⟨hn, he⟩ => by
    refine ⟨(Equiv.nontrivial_congr ((Iso.refl T).homCongr Ψ.symm)).1 hn, LinearMap.ext fun t => ?_⟩
    have h1 : (t ≫ Ψ.hom) ≫ (β_ X X).hom = e • (t ≫ Ψ.hom) := by
      simpa [rSymbol] using LinearMap.congr_fun he (t ≫ Ψ.hom)
    simp only [rSymbol, Linear.rightComp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    refine (Iso.refl T).homCongr Ψ |>.injective ?_
    simp only [Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Category.assoc, hΨ,
      Linear.comp_smul, Linear.smul_comp]
    rw [← Category.assoc t, h1, smul_smul]
  exact ⟨key h.1, key h.2.1, key h.2.2⟩

/-- The double braiding with a tensor product of two objects is the product of the two double
braidings. -/
theorem double_braiding_tensor {Y : C} {m m' : k}
    (hm : (β_ G X).hom ≫ (β_ X G).hom = m • 𝟙 _) (hm' : (β_ G Y).hom ≫ (β_ Y G).hom = m' • 𝟙 _) :
    (β_ G (X ⊗ Y)).hom ≫ (β_ (X ⊗ Y) G).hom = (m * m') • 𝟙 _ := by
  calc (β_ G (X ⊗ Y)).hom ≫ (β_ (X ⊗ Y) G).hom
      = 𝟙 _ ⊗≫ (β_ G X).hom ▷ Y ⊗≫ X ◁ ((β_ G Y).hom ≫ (β_ Y G).hom) ⊗≫
          (β_ X G).hom ▷ Y ⊗≫ 𝟙 _ := by
        simp only [BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = m' • (𝟙 _ ⊗≫ (((β_ G X).hom ≫ (β_ X G).hom) ▷ Y) ⊗≫ 𝟙 _) := by
        rw [hm']
        simp only [monoidalComp, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
          Linear.comp_smul]
        congr 1
        monoidal
    _ = (m * m') • 𝟙 _ := by
        rw [hm]
        simp only [monoidalComp, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
          Linear.comp_smul, smul_smul, mul_comm m' m]
        congr 1
        monoidal

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double braiding with the unit object is trivial. -/
theorem double_braiding_unit :
    (β_ G (𝟙_ C)).hom ≫ (β_ (𝟙_ C) G).hom = (1 : k) • 𝟙 _ := by
  simp [braiding_tensorUnit_left, braiding_tensorUnit_right]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The double braidings of two objects with `G` agree when a morphism between them survives
tensoring with `G`. -/
theorem double_braiding_eq {T : C} {m m' : k} (hm : (β_ G T).hom ≫ (β_ T G).hom = m • 𝟙 _)
    (hm' : (β_ G X).hom ≫ (β_ X G).hom = m' • 𝟙 _) {t : T ⟶ X} (ht : G ◁ t ≠ 0) : m = m' := by
  refine smul_left_injective k ht ?_
  change m • G ◁ t = m' • G ◁ t
  have n : G ◁ t ≫ (β_ G X).hom ≫ (β_ X G).hom = (β_ G T).hom ≫ (β_ T G).hom ≫ G ◁ t := by
    rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]
  rw [hm', ← Category.assoc (β_ G T).hom, hm, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp] at n
  exact n.symm

end TubaWenzl

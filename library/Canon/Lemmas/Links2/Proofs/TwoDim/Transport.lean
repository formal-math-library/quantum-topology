import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Structure maps read through monoidal functors

A multiplication, a comultiplication, a unit or a counit on an object of a monoidal category can be
read on the other side of a monoidal equivalence and after a monoidal functor. Both readings respect
the identifications of tensor products.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

namespace Published2.Links.TwoDim

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

section Equivalence

variable (e : C ≌ D) {c : C} {d : D} (κ : d ≅ e.functor.obj c)

/-- An isomorphism from an object to the image of another one, read on the other side of an
equivalence. -/
def isoInverse : c ≅ e.inverse.obj d :=
  e.unitIso.app c ≪≫ e.inverse.mapIso κ.symm

variable [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]

/-- A multiplication on an object, read on the other side of an equivalence. -/
theorem comp_isoInverse {p : c ⊗ c ⟶ c} {q : d ⊗ d ⟶ d}
    (h : (κ.hom ⊗ₘ κ.hom) ≫ μ e.functor c c ≫ e.functor.map p = q ≫ κ.hom) :
    p ≫ (isoInverse e κ).hom = ((isoInverse e κ).hom ⊗ₘ (isoInverse e κ).hom) ≫
      μ e.inverse d d ≫ e.inverse.map q := by
  have h' : e.functor.map p ≫ κ.inv = δ e.functor c c ≫ (κ.inv ⊗ₘ κ.inv) ≫ q := by
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, ← h, tensorHom_comp_tensorHom_assoc]
    simp
  simp only [isoInverse, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← Functor.map_comp,
    ← e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc, ← Functor.map_comp, ← h',
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (e.unitIso.hom.naturality p)

/-- A comultiplication on an object, read on the other side of an equivalence. -/
theorem comp_isoInverse_tensor {p : c ⟶ c ⊗ c} {q : d ⟶ d ⊗ d}
    (h : κ.hom ≫ e.functor.map p = q ≫ (κ.hom ⊗ₘ κ.hom) ≫ μ e.functor c c) :
    p ≫ ((isoInverse e κ).hom ⊗ₘ (isoInverse e κ).hom) ≫ μ e.inverse d d =
      (isoInverse e κ).hom ≫ e.inverse.map q := by
  have h' : κ.inv ≫ q = e.functor.map p ≫ δ e.functor c c ≫ (κ.inv ⊗ₘ κ.inv) := by
    rw [Iso.inv_comp_eq, reassoc_of% h]
    simp
  simp only [isoInverse, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [← tensorHom_comp_tensorHom, Category.assoc, μ_natural, Category.assoc, ← Functor.map_comp,
    h', ← e.unitIso_hom_app_tensor_comp_inverse_map_δ_functor_assoc, ← Functor.map_comp,
    Functor.map_comp _ (e.functor.map p), ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (e.unitIso.hom.naturality p)

/-- A unit of an object, read on the other side of an equivalence. -/
theorem comp_isoInverse_unit {p : 𝟙_ C ⟶ c} {q : 𝟙_ D ⟶ d}
    (h : ε e.functor ≫ e.functor.map p = q ≫ κ.hom) :
    p ≫ (isoInverse e κ).hom = ε e.inverse ≫ e.inverse.map q := by
  have h' : e.functor.map p ≫ κ.inv = η e.functor ≫ q := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Functor.Monoidal.η_ε_assoc]
  simp only [isoInverse, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [← e.unitIso_hom_app_comp_inverse_map_η_functor, Category.assoc, ← Functor.map_comp, ← h',
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (e.unitIso.hom.naturality p)

/-- A counit of an object, read on the other side of an equivalence. -/
theorem comp_isoInverse_counit {p : c ⟶ 𝟙_ C} {q : d ⟶ 𝟙_ D}
    (h : κ.hom ≫ e.functor.map p = q ≫ ε e.functor) :
    p ≫ ε e.inverse = (isoInverse e κ).hom ≫ e.inverse.map q := by
  have h' : κ.inv ≫ q = e.functor.map p ≫ η e.functor := by
    rw [Iso.inv_comp_eq, reassoc_of% h, Functor.Monoidal.ε_η, Category.comp_id]
  simp only [isoInverse, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [← e.unitIso_hom_app_comp_inverse_map_η_functor, Category.assoc, ← Functor.map_comp, h',
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (e.unitIso.hom.naturality p)

end Equivalence

section Functor

variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] {G : D ⥤ C} [G.Monoidal] (Z : C ⥤ E)
  [Z.Monoidal] {c : C} {d : D} (κ : c ≅ G.obj d) {A : E} (φ : A ≅ Z.obj c)

/-- A morphism is a given multiplication after a functor `Z` exactly if it is the corresponding one
after the composite with a functor `G`. -/
theorem mul_iff {p : c ⊗ c ⟶ c} {q : d ⊗ d ⟶ d}
    (h : p ≫ κ.hom = (κ.hom ⊗ₘ κ.hom) ≫ μ G d d ≫ G.map q) (m : A ⊗ A ⟶ A) :
    m ≫ φ.hom = (φ.hom ⊗ₘ φ.hom) ≫ μ Z c c ≫ Z.map p ↔
      m ≫ (φ ≪≫ Z.mapIso κ).hom = ((φ ≪≫ Z.mapIso κ).hom ⊗ₘ (φ ≪≫ Z.mapIso κ).hom) ≫
        μ (G ⋙ Z) d d ≫ (G ⋙ Z).map q := by
  rw [← cancel_mono (Z.mapIso κ).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← tensorHom_comp_tensorHom,
    μ_natural_assoc, Functor.LaxMonoidal.comp_μ, Functor.comp_map, ← Functor.map_comp, h]

/-- A morphism is a given comultiplication after a functor `Z` exactly if it is the corresponding
one after the composite with a functor `G`. -/
theorem comul_iff {p : c ⟶ c ⊗ c} {q : d ⟶ d ⊗ d}
    (h : p ≫ (κ.hom ⊗ₘ κ.hom) ≫ μ G d d = κ.hom ≫ G.map q) (m : A ⟶ A ⊗ A) :
    m ≫ (φ.hom ⊗ₘ φ.hom) ≫ μ Z c c = φ.hom ≫ Z.map p ↔
      m ≫ ((φ ≪≫ Z.mapIso κ).hom ⊗ₘ (φ ≪≫ Z.mapIso κ).hom) ≫ μ (G ⋙ Z) d d =
        (φ ≪≫ Z.mapIso κ).hom ≫ (G ⋙ Z).map q := by
  rw [← cancel_mono (Z.mapIso ((κ ⊗ᵢ κ) ≪≫ Functor.Monoidal.μIso G d d)).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← tensorHom_comp_tensorHom,
    μ_natural_assoc, Functor.LaxMonoidal.comp_μ, Functor.comp_map, ← Functor.map_comp, h,
    tensorIso_hom, Functor.Monoidal.μIso_hom]

/-- A morphism is a given unit after a functor `Z` exactly if it is the corresponding one after the
composite with a functor `G`. -/
theorem unit_iff {p : 𝟙_ C ⟶ c} {q : 𝟙_ D ⟶ d}
    (h : p ≫ κ.hom = ε G ≫ G.map q) (m : 𝟙_ E ⟶ A) :
    m ≫ φ.hom = ε Z ≫ Z.map p ↔
      m ≫ (φ ≪≫ Z.mapIso κ).hom = ε (G ⋙ Z) ≫ (G ⋙ Z).map q := by
  rw [← cancel_mono (Z.mapIso κ).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Functor.LaxMonoidal.comp_ε,
    Functor.comp_map, ← Functor.map_comp, h]

/-- A morphism is a given counit after a functor `Z` exactly if it is the corresponding one after
the composite with a functor `G`. -/
theorem counit_iff {p : c ⟶ 𝟙_ C} {q : d ⟶ 𝟙_ D}
    (h : p ≫ ε G = κ.hom ≫ G.map q) (m : A ⟶ 𝟙_ E) :
    m ≫ ε Z = φ.hom ≫ Z.map p ↔
      m ≫ ε (G ⋙ Z) = (φ ≪≫ Z.mapIso κ).hom ≫ (G ⋙ Z).map q := by
  rw [← cancel_mono (Z.mapIso (Functor.Monoidal.εIso G)).hom]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Functor.LaxMonoidal.comp_ε,
    Functor.comp_map, ← Functor.map_comp, h, Functor.Monoidal.εIso_hom]

end Functor

end Published2.Links.TwoDim

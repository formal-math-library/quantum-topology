/-
Cones of maps of odd parts, and their base change.
-/
import Canon.TopologicalTheories.SkeinFloer.VanishingCycles
import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution

/-!
# Cones of maps between odd parts

The cone of the map of odd parts which a map of objects with involution induces is functorial, and
commutes with base change.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology.SkeinFloer (oddPart oddPartMap oddPartBaseChange oddPartBaseChange_naturality)

/-- A commutative square after a shift. -/
theorem comp_map_shift {C D : Type*} [Category C] [Category D] {S : C ⥤ C} {T : D ⥤ D} {L : C ⥤ D}
    (κ : S ⋙ L ⟶ L ⋙ T) {K K' : C} (a : K ⟶ K') {Y Y' : D} {P : L.obj K ⟶ Y} {P' : L.obj K' ⟶ Y'}
    {b : Y ⟶ Y'} (e : L.map a ≫ P' = P ≫ b) :
    (κ.app K ≫ T.map P) ≫ T.map b = L.map (S.map a) ≫ κ.app K' ≫ T.map P' := by
  have h := κ.naturality a
  simp only [Functor.comp_map] at h
  rw [← Category.assoc (L.map _), h, Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp, e]

section

variable {C D : Type*} [Category C] [Category D] [Abelian D] (A : Cᵒᵖ ⥤ D)

/-- A composite of maps of odd parts is the map of odd parts of the composite. -/
theorem oddPartMap_comp {q₁ q₂ q₃ : C} {τ₁ : q₁ ⟶ q₁} {τ₂ : q₂ ⟶ q₂} {τ₃ : q₃ ⟶ q₃} (a : q₂ ⟶ q₁)
    (b : q₃ ⟶ q₂) (ha : τ₂ ≫ a = a ≫ τ₁) (hb : τ₃ ≫ b = b ≫ τ₂) (c : q₃ ⟶ q₁)
    (hc : τ₃ ≫ c = c ≫ τ₁) (h : b ≫ a = c) :
    oddPartMap A a ha ≫ oddPartMap A b hb = oddPartMap A c hc := by
  subst h
  rw [← cancel_mono (kernel.ι _)]
  simp [oddPartMap, kernel.map]

/-- An isomorphism of objects with involution is an isomorphism of odd parts. -/
theorem isIso_oddPartMap {q₁ q₂ : C} {τ₁ : q₁ ⟶ q₁} {τ₂ : q₂ ⟶ q₂} (a : q₂ ⟶ q₁) [IsIso a]
    (ha : τ₂ ≫ a = a ≫ τ₁) : IsIso (oddPartMap A a ha) := by
  have hb : τ₁ ≫ inv a = inv a ≫ τ₂ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← ha, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  have hid : ∀ {q : C} (τ : q ⟶ q) (h : τ ≫ 𝟙 q = 𝟙 q ≫ τ), oddPartMap A (𝟙 q) h = 𝟙 _ := by
    intro q τ h
    rw [← cancel_mono (kernel.ι _)]
    simp [oddPartMap, kernel.map]
  exact ⟨oddPartMap A (inv a) hb,
    (oddPartMap_comp A _ _ _ _ (𝟙 _) (by simp) (by simp)).trans (hid _ _),
    (oddPartMap_comp A _ _ _ _ (𝟙 _) (by simp) (by simp)).trans (hid _ _)⟩

/-- An isomorphism of arrows of complexes is an isomorphism of cones. -/
theorem isIso_mappingCone_map {K L K' L' : CochainComplex D ℤ}
    (φ : K ⟶ L) (φ' : K' ⟶ L') (a : K ⟶ K') (b : L ⟶ L') (comm : φ ≫ b = a ≫ φ') [IsIso a]
    [IsIso b] : IsIso (CochainComplex.mappingCone.map φ φ' a b comm) := by
  have comm' : φ' ≫ inv b = inv a ≫ φ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, ← comm, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  refine ⟨CochainComplex.mappingCone.map φ' φ (inv a) (inv b) comm', ?_, ?_⟩
  · rw [← CochainComplex.mappingCone.map_comp]
    simp only [IsIso.hom_inv_id]
    exact CochainComplex.mappingCone.map_id φ
  · rw [← CochainComplex.mappingCone.map_comp]
    simp only [IsIso.inv_hom_id]
    exact CochainComplex.mappingCone.map_id φ'

end

variable {C D : Type*} [Category C] [Category D] [Abelian D] (A : Cᵒᵖ ⥤ CochainComplex D ℤ)

section

variable {q₁ r₁ q₂ r₂ : C} {τ₁ : q₁ ⟶ q₁} {σ₁ : r₁ ⟶ r₁} {τ₂ : q₂ ⟶ q₂} {σ₂ : r₂ ⟶ r₂}
  {p₁ : r₁ ⟶ q₁} (h₁ : σ₁ ≫ p₁ = p₁ ≫ τ₁) {p₂ : r₂ ⟶ q₂} (h₂ : σ₂ ≫ p₂ = p₂ ≫ τ₂)
  (u : q₂ ⟶ q₁) (hu : τ₂ ≫ u = u ≫ τ₁) (v : r₂ ⟶ r₁) (hv : σ₂ ≫ v = v ≫ σ₁)
  (huv : v ≫ p₁ = p₂ ≫ u)

/-- The map of cones of a commutative square of objects with involution. -/
def oddConeMap : CochainComplex.mappingCone (oddPartMap A p₁ h₁) ⟶
    CochainComplex.mappingCone (oddPartMap A p₂ h₂) :=
  CochainComplex.mappingCone.map _ _ (oddPartMap A u hu) (oddPartMap A v hv)
    ((oddPartMap_comp A _ _ _ _ (v ≫ p₁) (by
      rw [← Category.assoc, hv, Category.assoc, h₁, Category.assoc]) rfl).trans
      (oddPartMap_comp A _ _ _ _ _ _ huv.symm).symm)

/-- An isomorphism of squares is an isomorphism of cones. -/
theorem isIso_oddConeMap [IsIso u] [IsIso v] : IsIso (oddConeMap A h₁ h₂ u hu v hv huv) :=
  have := isIso_oddPartMap A u hu
  have := isIso_oddPartMap A v hv
  isIso_mappingCone_map _ _ _ _ _

end

variable {C' D' : Type*} [Category C'] [Category D'] [Abelian D'] (A' : C'ᵒᵖ ⥤ CochainComplex D' ℤ)
  (F : C' ⥤ C) (H : D ⥤ D') [H.Additive]
  (Γ : F.op ⋙ A ⋙ H.mapHomologicalComplex (ComplexShape.up ℤ) ⟶ A')

section

variable {q r : C} {q' r' : C'} {τ : q ⟶ q} {σ : r ⟶ r} {τ' : q' ⟶ q'} {σ' : r' ⟶ r'}
  {p : r ⟶ q} (hp : σ ≫ p = p ≫ τ) {p' : r' ⟶ q'} (hp' : σ' ≫ p' = p' ≫ τ')
  (m : F.obj q' ⟶ q) (hm : F.map τ' ≫ m = m ≫ τ) (l : F.obj r' ⟶ r) (hl : F.map σ' ≫ l = l ≫ σ)
  (hml : F.map p' ≫ m = l ≫ p)

/-- Base change of cones of maps of odd parts. -/
def oddConeBaseChange : (H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (CochainComplex.mappingCone (oddPartMap A p hp)) ⟶
    CochainComplex.mappingCone (oddPartMap A' p' hp') :=
  (CochainComplex.mappingCone.mapHomologicalComplexIso (oddPartMap A p hp) H).hom ≫
    CochainComplex.mappingCone.map _ (oddPartMap A' p' hp')
      (oddPartBaseChange A A' F (H.mapHomologicalComplex (ComplexShape.up ℤ)) Γ m hm)
      (oddPartBaseChange A A' F (H.mapHomologicalComplex (ComplexShape.up ℤ)) Γ l hl)
      (oddPartBaseChange_naturality A A' F (H.mapHomologicalComplex (ComplexShape.up ℤ)) Γ m hm l hl
        p hp p' hp' hml).symm

end

variable {q₁ r₁ q₂ r₂ : C} {τ₁ : q₁ ⟶ q₁} {σ₁ : r₁ ⟶ r₁} {τ₂ : q₂ ⟶ q₂} {σ₂ : r₂ ⟶ r₂}
  {p₁ : r₁ ⟶ q₁} (h₁ : σ₁ ≫ p₁ = p₁ ≫ τ₁) {p₂ : r₂ ⟶ q₂} (h₂ : σ₂ ≫ p₂ = p₂ ≫ τ₂)
  (u : q₂ ⟶ q₁) (hu : τ₂ ≫ u = u ≫ τ₁) (v : r₂ ⟶ r₁) (hv : σ₂ ≫ v = v ≫ σ₁)
  (huv : v ≫ p₁ = p₂ ≫ u)
  {q₁' r₁' q₂' r₂' : C'} {τ₁' : q₁' ⟶ q₁'} {σ₁' : r₁' ⟶ r₁'} {τ₂' : q₂' ⟶ q₂'} {σ₂' : r₂' ⟶ r₂'}
  {p₁' : r₁' ⟶ q₁'} (h₁' : σ₁' ≫ p₁' = p₁' ≫ τ₁') {p₂' : r₂' ⟶ q₂'} (h₂' : σ₂' ≫ p₂' = p₂' ≫ τ₂')
  (u' : q₂' ⟶ q₁') (hu' : τ₂' ≫ u' = u' ≫ τ₁') (v' : r₂' ⟶ r₁') (hv' : σ₂' ≫ v' = v' ≫ σ₁')
  (huv' : v' ≫ p₁' = p₂' ≫ u')
  (m₁ : F.obj q₁' ⟶ q₁) (hm₁ : F.map τ₁' ≫ m₁ = m₁ ≫ τ₁)
  (l₁ : F.obj r₁' ⟶ r₁) (hl₁ : F.map σ₁' ≫ l₁ = l₁ ≫ σ₁) (hml₁ : F.map p₁' ≫ m₁ = l₁ ≫ p₁)
  (m₂ : F.obj q₂' ⟶ q₂) (hm₂ : F.map τ₂' ≫ m₂ = m₂ ≫ τ₂)
  (l₂ : F.obj r₂' ⟶ r₂) (hl₂ : F.map σ₂' ≫ l₂ = l₂ ≫ σ₂) (hml₂ : F.map p₂' ≫ m₂ = l₂ ≫ p₂)
  (hum : F.map u' ≫ m₁ = m₂ ≫ u) (hvl : F.map v' ≫ l₁ = l₂ ≫ v)

include hum hvl in
/-- Base change commutes with the maps of cones. -/
theorem oddConeBaseChange_naturality :
    (H.mapHomologicalComplex (ComplexShape.up ℤ)).map (oddConeMap A h₁ h₂ u hu v hv huv) ≫
        oddConeBaseChange A A' F H Γ h₂ h₂' m₂ hm₂ l₂ hl₂ hml₂ =
      oddConeBaseChange A A' F H Γ h₁ h₁' m₁ hm₁ l₁ hl₁ hml₁ ≫
        oddConeMap A' h₁' h₂' u' hu' v' hv' huv' := by
  rw [oddConeBaseChange, oddConeMap, ← Category.assoc, CochainComplex.map_mappingCone_map_comp_iso,
    Category.assoc, oddConeBaseChange, oddConeMap, Category.assoc,
    ← CochainComplex.mappingCone.map_comp, ← CochainComplex.mappingCone.map_comp]
  congr 2
  · exact (oddPartBaseChange_naturality A A' F (H.mapHomologicalComplex (ComplexShape.up ℤ)) Γ
      m₁ hm₁ m₂ hm₂ u hu u' hu' hum).symm
  · exact (oddPartBaseChange_naturality A A' F (H.mapHomologicalComplex (ComplexShape.up ℤ)) Γ
      l₁ hl₁ l₂ hl₂ v hv v' hv' hvl).symm

end FurtherTheory.LagrangianFloer

end

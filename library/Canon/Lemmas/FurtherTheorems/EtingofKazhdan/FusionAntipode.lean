/-
The antipode of a bimonoid with invertible fusion map.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.FreeModule

/-!
# The fusion map and the antipode

Let `B` be a monoid that is also a comonoid.  If the map `b ⊗ c ↦ b₁ ⊗ b₂ c` is invertible, then `B`
has an antipode.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.fusion`: the map `b ⊗ c ↦ b₁ ⊗ f(b₂) c`.
* `FurtherTheorems.EtingofKazhdan.fusionAntipode`: the antipode.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} [MonObj B] [ComonObj B]

/-- The map `b ⊗ c ↦ b₁ ⊗ f(b₂) c`. -/
def fusion (f : B ⟶ B) : B ⊗ B ⟶ B ⊗ B :=
  Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ (f ▷ B ≫ μ[B])

/-- Two fusion maps compose to that of the convolution product. -/
theorem fusion_comp_fusion (f g : B ⟶ B) :
    fusion f ≫ fusion g = fusion (Δ[B] ≫ (g ⊗ₘ f) ≫ μ[B]) :=
  shear_comp Δ[B] f g (Mod.regular B).X (ComonObj.comul_assoc B)

/-- The fusion map determines the endomorphism. -/
theorem one_fusion_counit (f : B ⟶ B) :
    (ρ_ B).inv ≫ B ◁ η[B] ≫ fusion f ≫ ε[B] ▷ B ≫ (λ_ B).hom = f := by
  calc
    _ = (ρ_ B).inv ≫ B ◁ η[B] ≫ Δ[B] ▷ B ≫ (α_ B B B).hom ≫ ε[B] ▷ (B ⊗ B) ≫
        𝟙_ C ◁ (f ▷ B ≫ μ[B]) ≫ (λ_ B).hom := by
      rw [← whisker_exchange_assoc, fusion]
      simp only [Category.assoc]
    _ = (ρ_ B).inv ≫ B ◁ η[B] ≫ (Δ[B] ≫ ε[B] ▷ B) ▷ B ≫ (α_ (𝟙_ C) B B).hom ≫
        𝟙_ C ◁ (f ▷ B ≫ μ[B]) ≫ (λ_ B).hom := by monoidal
    _ = (ρ_ B).inv ≫ B ◁ η[B] ≫ f ▷ B ≫ μ[B] := by
      rw [ComonObj.counit_comul]
      monoidal
    _ = f := by
      rw [whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- The fusion map is linear for the right multiplication. -/
theorem fusion_mul (f : B ⟶ B) : fusion f ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] =
    (α_ B B B).hom ≫ B ◁ μ[B] ≫ fusion f := by
  unfold fusion
  calc
    _ = 𝟙 _ ⊗≫ (Δ[B] ≫ B ◁ f) ▷ (B ⊗ B) ⊗≫ B ◁ (μ[B] ▷ B ≫ μ[B]) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Δ[B] ≫ B ◁ f) ▷ (B ⊗ B) ≫ (B ⊗ B) ◁ μ[B]) ⊗≫ B ◁ μ[B] ⊗≫ 𝟙 _ := by
      rw [MonObj.mul_assoc]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

/-- The fusion map is colinear for the comultiplication. -/
theorem fusion_comul (f : B ⟶ B) : fusion f ≫ Δ[B] ▷ B ≫ (α_ B B B).hom =
    Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ fusion f := by
  calc
    _ = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ Δ[B] ▷ (B ⊗ B) ≫ (B ⊗ B) ◁ (f ▷ B ≫ μ[B]) ≫
        (α_ B B B).hom := by
      rw [← whisker_exchange_assoc, fusion]
      simp only [Category.assoc]
    _ = (Δ[B] ≫ Δ[B] ▷ B ≫ (α_ B B B).hom) ▷ B ⊗≫ B ◁ B ◁ (f ▷ B ≫ μ[B]) := by monoidal
    _ = _ := by
      rw [← ComonObj.comul_assoc, fusion]
      monoidal

/-- A linear and colinear endomorphism is a fusion map. -/
theorem eq_fusion {g : B ⊗ B ⟶ B ⊗ B}
    (hm : g ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] = (α_ B B B).hom ≫ B ◁ μ[B] ≫ g)
    (hc : g ≫ Δ[B] ▷ B ≫ (α_ B B B).hom = Δ[B] ▷ B ≫ (α_ B B B).hom ≫ B ◁ g) :
    g = fusion ((ρ_ B).inv ≫ B ◁ η[B] ≫ g ≫ ε[B] ▷ B ≫ (λ_ B).hom) := by
  have h₁ : ((ρ_ B).inv ≫ B ◁ η[B] ≫ g ≫ ε[B] ▷ B ≫ (λ_ B).hom) ▷ B ≫ μ[B] =
      g ≫ ε[B] ▷ B ≫ (λ_ B).hom := by
    calc
      _ = (ρ_ B).inv ▷ B ≫ (B ◁ η[B]) ▷ B ≫ (g ▷ B ≫ (α_ B B B).hom) ≫ ε[B] ▷ (B ⊗ B) ≫
          𝟙_ C ◁ μ[B] ≫ (λ_ B).hom := by monoidal
      _ = (ρ_ B).inv ▷ B ≫ (B ◁ η[B]) ▷ B ≫ (g ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B]) ≫ ε[B] ▷ B ≫
          (λ_ B).hom := by
        rw [← whisker_exchange_assoc]
        simp only [Category.assoc]
      _ = (ρ_ B).inv ▷ B ≫ (α_ B (𝟙_ C) B).hom ≫ B ◁ (η[B] ▷ B ≫ μ[B]) ≫ g ≫ ε[B] ▷ B ≫
          (λ_ B).hom := by
        rw [hm]
        monoidal
      _ = _ := by
        rw [MonObj.one_mul]
        monoidal
  rw [fusion, h₁]
  calc
    g = g ≫ (Δ[B] ≫ B ◁ ε[B]) ▷ B ≫ (ρ_ B).hom ▷ B := by
      rw [ComonObj.comul_counit]
      monoidal
    _ = (g ≫ Δ[B] ▷ B ≫ (α_ B B B).hom) ≫ B ◁ (ε[B] ▷ B ≫ (λ_ B).hom) := by monoidal
    _ = _ := by
      rw [hc]
      monoidal

/-- The fusion map of the unit of the convolution product is the identity. -/
theorem fusion_one : fusion (ε[B] ≫ η[B]) = 𝟙 (B ⊗ B) :=
  shear_one Δ[B] (Mod.regular B).X (ComonObj.comul_counit B)

/-- Different endomorphisms have different fusion maps. -/
theorem fusion_injective : Function.Injective (fusion : (B ⟶ B) → (B ⊗ B ⟶ B ⊗ B)) :=
  fun f g h => by rw [← one_fusion_counit f, h, one_fusion_counit]

/-- The endomorphism whose fusion map is inverse to that of the identity. -/
noncomputable def fusionAntipode [IsIso (fusion (𝟙 B))] : B ⟶ B :=
  (ρ_ B).inv ≫ B ◁ η[B] ≫ inv (fusion (𝟙 B)) ≫ ε[B] ▷ B ≫ (λ_ B).hom

variable (B) in
/-- The inverse of the fusion map is a fusion map. -/
theorem inv_fusion [IsIso (fusion (𝟙 B))] : inv (fusion (𝟙 B)) = fusion (fusionAntipode (B := B)) :=
  eq_fusion
    (by
      rw [← cancel_epi (fusion (𝟙 B) ▷ B), ← comp_whiskerRight_assoc, IsIso.hom_inv_id,
        reassoc_of% fusion_mul, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp,
        Category.comp_id])
    (by
      rw [IsIso.inv_comp_eq, reassoc_of% fusion_comul, ← MonoidalCategory.whiskerLeft_comp,
        IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.comp_id])

/-- The endomorphism is a left antipode. -/
theorem fusionAntipode_left [IsIso (fusion (𝟙 B))] :
    Δ[B] ≫ fusionAntipode ▷ B ≫ μ[B] = ε[B] ≫ η[B] := by
  rw [← tensorHom_id]
  exact fusion_injective (by
    rw [← fusion_comp_fusion, ← inv_fusion, IsIso.hom_inv_id, fusion_one])

/-- The endomorphism is a right antipode. -/
theorem fusionAntipode_right [IsIso (fusion (𝟙 B))] :
    Δ[B] ≫ B ◁ fusionAntipode ≫ μ[B] = ε[B] ≫ η[B] := by
  rw [← id_tensorHom]
  exact fusion_injective (by
    rw [← fusion_comp_fusion, ← inv_fusion, IsIso.inv_hom_id, fusion_one])

end FurtherTheorems.EtingofKazhdan

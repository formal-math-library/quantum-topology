import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.InvolutionQuotient
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Local
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Descent.Parity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Components

/-!
# The quotient of a coherent section by its parity

Let an involution act trivially on a diagram of 2-categories in which separable monads split. Then
every coherent section is a summand of one with a trivial parity
(`TwoDiagram.Section.exists_trivialParity`).
-/

universe w v u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open MultifusionClassification (exists_isInvolutionQuotient)

/-- A 1-morphism whose square is trivial is trivial if it maps to the identity compatibly. -/
theorem isIso_of_square {B : Type u} [Bicategory.{w, v} B] {a : B} {θ : a ⟶ a} (μ : θ ≫ θ ≅ 𝟙 a)
    {t : θ ⟶ 𝟙 a} (h : θ ◁ t ≫ (ρ_ θ).hom ≫ t = μ.hom) : IsIso t := by
  have h₁ : IsSplitEpi t := ⟨⟨μ.inv ≫ θ ◁ t ≫ (ρ_ θ).hom, by
    rw [Category.assoc, Category.assoc, h, Iso.inv_hom_id]⟩⟩
  have h₂ : IsSplitEpi (θ ◁ t) := inferInstanceAs (IsSplitEpi ((precomp a θ).map t))
  have h₃ : IsSplitMono (θ ◁ t) := ⟨⟨(ρ_ θ).hom ≫ t ≫ μ.inv, by
    rw [← Category.assoc (ρ_ θ).hom, ← Category.assoc, h, Iso.hom_inv_id]⟩⟩
  have h₄ : IsIso (θ ◁ t) := isIso_of_epi_of_isSplitMono _
  rw [← IsIso.eq_inv_comp, ← IsIso.eq_inv_comp] at h
  rw [h]
  infer_instance

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {D : TwoDiagram.{w, u} k P}
  {τ : IdInvolution P}

namespace TwoDiagram.Section

instance (x : D.Section) : MonoidalPreadditive (x ⟶ x) where
  whiskerLeft_zero := hom₂_ext fun _ => whiskerLeft_zero _ _ _
  zero_whiskerRight := hom₂_ext fun _ => zero_whiskerRight _ _ _
  whiskerLeft_add _ _ := hom₂_ext fun _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
  add_whiskerRight _ _ := hom₂_ext fun _ => LocallyLinear.add_whiskerRight (k := k) _ _ _

instance (x : D.Section) : MonoidalLinear k (x ⟶ x) where
  whiskerLeft_smul _ _ _ _ _ := hom₂_ext fun _ => LocallyLinear.whiskerLeft_smul _ _ _
  smul_whiskerRight _ _ _ _ _ := hom₂_ext fun _ => LocallyLinear.smul_whiskerRight _ _ _

/-- Actions of the parity commute with it. -/
theorem cell_parityAppIso_mul (hD : D.ActsTrivially τ) {x L : D.Section} {r : x ⟶ L}
    (β : r ≫ L.parity hD ⟶ r) (p : P) :
    right (L.map (τ.app p)) (cell (β.app p)) * cell (parityAppIso hD r p).hom =
      right (L.map (τ.app p)) (cell (parityAppIso hD r p).hom) *
        left (x.map (τ.app p)) (cell (β.app p)) := by
  have h := β.cell_naturality (τ.app p)
  have h₁ := Hom.cell_comp₁ r (L.parity hD) (τ.app p)
  have h₂ : cell ((L.parity hD).naturality (τ.app p)).hom = 1 :=
    (L.cell_paritySquare hD (τ.app p)).trans (cell_hom_inv _)
  have h₃ : right ((L.parity hD).app p) = right (L.map (τ.app p)) :=
    right_arr (L.arr_parityMap hD p)
  rw [h₂, map_one, one_mul, h₃] at h₁
  rw [hD.cell_act₂] at h
  rw [cell_of_cell (heq_parityAppIso hD r p), ← h₁]
  exact h

/-- **Coherent sections have a quotient by the parity**, on which the parity is trivial. -/
theorem exists_trivialParity (hD : D.ActsTrivially τ) (h2 : (2 : k) ≠ 0)
    (h : ∀ p (a b : D.cat p), HasFiniteBiproducts (a ⟶ b)) (h' : SeparableMonadsSplit D.Section)
    (L : D.Section) : ∃ (x : D.Section) (l : L ⟶ x) (r : x ⟶ L) (t : x.parity hD ≅ 𝟙 x),
      x.parity hD ◁ t.hom ≫ (ρ_ _).hom ≫ t.hom = (x.parityComp hD).hom ∧
        Nonempty (Retract (𝟙 L) (l ≫ r)) := by
  have := Section.hasFiniteBiproducts D L L fun p => h p _ _
  obtain ⟨x, l, r, β, hβ, hr⟩ := exists_isInvolutionQuotient (k := k) (L.parityComp hD)
    (L.parityComp_whiskerRight hD) h2 h' fun f _ _ _ _ =>
      hom₂_ext fun _ => LocallyLinear.whiskerLeft_add (k := k) _ _ _
  let ψ : x.parity hD ≫ r ⟶ 𝟙 x ≫ r := (parityIso hD r).inv ≫ β ≫ (λ_ r).inv
  have hψ (p : P) : cell (ψ.app p) = cell (parityAppIso hD r p).inv * cell (β.app p) := by
    rw [cell_app_comp, cell_app_comp, cell_app_leftUnitor_inv, mul_one]
    rfl
  have e (p : P) : left (x.map (τ.app p)) (cell (β.app p)) * cell (parityAppIso hD r p).inv =
      right (L.map (τ.app p)) (cell (parityAppIso hD r p).inv) *
        right (L.map (τ.app p)) (cell (β.app p)) := by
    refine (mul_swap (cell_parityAppIso_mul hD β p).symm ?_ (cell_hom_inv _)).symm
    rw [← map_mul, cell_inv_hom, map_one]
  have hl (p : P) : left ((x.parity hD).app p) = left (x.map (τ.app p)) :=
    left_arr (x.arr_parityMap hD p)
  have hr' (p : P) : right ((L.parity hD).app p) = right (L.map (τ.app p)) :=
    right_arr (L.arr_parityMap hD p)
  obtain ⟨t, ht⟩ := hβ.exists_whiskerRight (f := x.parity hD) (g := 𝟙 x) ψ (by
    refine hom₂_ext fun p => cell_injective ?_
    have h₁ : left ((𝟙 x : x ⟶ x).app p) (cell (β.app p)) = cell (β.app p) := left_id_cell _
    simp only [cell_app_comp, cell_app_whiskerLeft, cell_app_whiskerRight,
      cell_app_associator_hom, one_mul, hψ, h₁, hl, hr', map_mul]
    rw [← mul_assoc, e])
  have ht' : x.parity hD ◁ t ≫ (ρ_ _).hom ≫ t = (x.parityComp hD).hom := by
    refine hβ.injective (hom₂_ext fun p => cell_injective ?_)
    have h₁ : right (r.app p) (cell (t.app p)) = cell (ψ.app p) := by
      rw [← cell_app_whiskerRight, ht]
    simp only [cell_app_comp, cell_app_whiskerLeft, cell_app_whiskerRight,
      cell_app_rightUnitor_hom, one_mul, map_mul, ← left_right_apply, h₁, hψ, hl]
    have h₂ := congrArg (fun η => cell (Hom₂.app η p)) hβ.act_act
    have h₃ := r.left_parityMapIso hD p
    simp only [cell_app_comp, cell_app_whiskerLeft, cell_app_whiskerRight,
      cell_app_rightUnitor_hom, cell_app_associator_hom, one_mul, mul_one, hr'] at h₂
    rw [← cell_of_cell (heq_parityAppIso hD r p)] at h₃
    have h₄ : left (x.map (τ.app p)) (cell (parityAppIso hD r p).inv) *
        left (x.map (τ.app p)) (cell (parityAppIso hD r p).hom) = 1 := by
      rw [← map_mul, cell_inv_hom, map_one]
    have h₅ : right (L.map (τ.app p)) (cell (parityAppIso hD r p).inv) *
        right (L.map (τ.app p)) (cell (parityAppIso hD r p).hom) = 1 := by
      rw [← map_mul, cell_inv_hom, map_one]
    rw [mul_assoc, ← mul_assoc _ _ (cell (β.app p)), e, mul_assoc, h₂.trans h₃, mul_assoc,
      ← mul_assoc (right _ _) (right _ _), h₅, one_mul, ← mul_assoc, h₄, one_mul]
    rfl
  have := isIso_of_square _ ht'
  exact ⟨x, l, r, asIso t, ht', hr⟩

end TwoDiagram.Section

end FurtherProofs.CoherentSections

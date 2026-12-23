/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphSmooth
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceSpaces

/-!
# The action of the jets on the last window as a map of smooth spaces

`(L, η, Γ) ↦ (L, η (Γ Λ₀))` is the chart of the lattices of the last window, followed by any
associativity of the products which is the associator, and by the action.

## Main results

* `LanglandsSatake.windowActionMap_map`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement

namespace LanglandsSatake

open SmoothSpace

/-- An action on the last of three factors after a chart of it. -/
theorem associator_hom_action {C : Type*} [Category C] [HasBinaryProducts C] {X J A A' : C}
    (g : A' ⟶ A) (act : J ⨯ A ⟶ A) {T : (X ⨯ J) ⨯ A' ⟶ (X ⨯ J) ⨯ A}
    {S : X ⨯ (J ⨯ A) ⟶ X ⨯ A} (hT₁ : T ≫ prod.fst = prod.fst)
    (hT₂ : T ≫ prod.snd = prod.snd ≫ g) (hS₁ : S ≫ prod.fst = prod.fst)
    (hS₂ : S ≫ prod.snd = prod.snd ≫ act) :
    T ≫ (Limits.prod.associator X J A).hom ≫ S =
      prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ g) ≫ act) := by
  refine Limits.prod.hom_ext ?_ ?_
  · rw [prod.lift_fst, Category.assoc, Category.assoc, hS₁, Limits.prod.associator_hom,
      prod.lift_fst, reassoc_of% hT₁]
  · rw [prod.lift_snd, Category.assoc, Category.assoc, hS₂, Limits.prod.associator_hom,
      prod.lift_snd_assoc, ← Category.assoc]
    refine congrArg (· ≫ act) (Limits.prod.hom_ext ?_ ?_)
    · rw [Category.assoc, prod.lift_fst, prod.lift_fst, reassoc_of% hT₁]
    · rw [Category.assoc, prod.lift_snd, prod.lift_snd, hT₂]

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.Smooth k H] (ρ : MatrixRealisation k H) (N a : ℕ)

/-- The lattices of the last window as a map of smooth spaces. -/
abbrev windowLatticeHom :
    (⟨graphAmbient ρ 0 a, smooth_graphAmbient ρ 0 a⟩ : SmoothSpace k) ⟶ ambientSpace ρ a :=
  ⟨graphLattice ρ 0 a, smooth_graphLattice ρ 0 a⟩

/-- **The action on the last window, on products of smooth spaces**, in the form in which the
multiplication of a family reads it. -/
theorem windowActionMap_map
    (α : ((ambientSpace ρ N).prod (jetSpace k H a)).prod (ambientSpace ρ a) ⟶
      (ambientSpace ρ N).prod ((jetSpace k H a).prod (ambientSpace ρ a)))
    (hα : α.map = (Limits.prod.associator _ _ _).hom) :
    ((smoothExternalSystem k).tmap (𝟙 ((ambientSpace ρ N).prod (jetSpace k H a)))
        (windowLatticeHom ρ a) ≫ α ≫
      (smoothExternalSystem k).tmap (𝟙 (ambientSpace ρ N)) (jetActionHom ρ a)).map =
      prod.lift (prod.fst ≫ prod.fst)
        (prod.lift (prod.fst ≫ prod.snd) (prod.snd ≫ graphLattice ρ 0 a) ≫ jetAction ρ a) :=
  (congrArg (fun z => Hom.map _ ≫ z ≫ Hom.map _) hα).trans
    (associator_hom_action (graphLattice ρ 0 a) (jetAction ρ a)
      ((tensorMap_fst (𝟙 _) (windowLatticeHom ρ a)).symm.trans (Category.comp_id _))
      (tensorMap_snd (𝟙 _) (windowLatticeHom ρ a)).symm
      ((tensorMap_fst (𝟙 _) (jetActionHom ρ a)).symm.trans (Category.comp_id _))
      (tensorMap_snd (𝟙 _) (jetActionHom ρ a)).symm)

end LanglandsSatake

end

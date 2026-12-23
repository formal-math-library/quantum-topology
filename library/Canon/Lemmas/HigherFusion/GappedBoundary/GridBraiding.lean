/-
The braiding of double loops is the interchange.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopExchange
import Canon.Lemmas.Supplements.DoubleLoops.GridLaws

/-!
# The braiding as an interchange

Comparisons of a braided category with grids in both directions exhibit it as the category of double
loops. The exchange of a row whose first cell is a unit and a row whose second cell is a unit is the
braiding of their composites along the object.

* `HigherFusion.GridComparisons.toLoopComparisonsOfSegal`: the double loops.
* `HigherFusion.LoopComparisons.exchange_eq_braiding`: the exchange of two rows.
* `HigherFusion.LoopComparisons.eq_braiding`: an interchange is the braiding.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open SimplexCategory (δ σ)
open Supplements

noncomputable section

namespace HigherFusion

variable {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

section Units

variable {a b c d : B}

/-- A unit is braided trivially with every object. -/
theorem braiding_braiding_of_unit (u : a ≅ 𝟙_ B) : (β_ a b).hom ≫ (β_ b a).hom = 𝟙 _ := by
  rw [← cancel_mono (u.hom ▷ b), ← cancel_mono (λ_ b).hom, Category.assoc, Category.assoc,
    ← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor,
    ← BraidedCategory.braiding_naturality_left_assoc, braiding_rightUnitor, Category.id_comp]

/-- The braiding of two products is taken factor by factor if the outer factors are braided
trivially. -/
theorem tensorμ_comp_braiding (h : (β_ a d).hom ≫ (β_ d a).hom = 𝟙 _) :
    tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ b d).hom) =
      (β_ (a ⊗ b) (c ⊗ d)).hom ≫ tensorμ c d a b := by
  calc _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).hom ▷ d ⊗≫ ((β_ a c).hom ▷ (b ⊗ d) ≫ (c ⊗ a) ◁ (β_ b d).hom) ⊗≫
        𝟙 _ := by
        rw [tensorμ, tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (β_ b c).hom ▷ d ⊗≫ ((a ⊗ c) ◁ (β_ b d).hom ≫ (β_ a c).hom ▷ (d ⊗ b)) ⊗≫
        c ◁ ((β_ a d).hom ≫ (β_ d a).hom) ▷ b ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange, h]; monoidal
    _ = _ := by
        rw [tensorμ, BraidedCategory.braiding_tensor_left_hom,
          BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_right_hom]
        monoidal

end Units

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

namespace GridComparisons

variable (d : GridComparisons X x B)

/-- Comparisons in both directions exhibit the category as that of double loops in a fold Segal
space. -/
def toLoopComparisonsOfSegal (hX : IsNFoldSegal X) : LoopComparisons X x B where
  toEndComparisons := d.toEndComparisons
  isNFoldSegal := hX
  alongIso := exchangeIso _ _ ≪≫ d.horizontalIso
  alongUnitIso := d.horizontalUnitIso
  alongAssociator_eq T := by
    rw [alongIsoAt_exchangeIso, alongIsoAt_exchangeIso, alongIsoAt_exchangeIso,
      alongIsoAt_exchangeIso]
    exact associator_iff.2 (d.horizontalAssociator_eq T)
  alongLeftUnitor_eq T := by
    rw [alongIsoAt_exchangeIso]
    exact rightUnitor_iff.2 (d.horizontalRightUnitor_eq T)
  alongRightUnitor_eq T := by
    rw [alongIsoAt_exchangeIso]
    exact leftUnitor_iff.2 (d.horizontalLeftUnitor_eq T)
  interchange_eq T :=
    interchange_iff.2 ((interchange_rows_iff d.toEndComparisons d.horizontalIso T).2
      (d.interchange_eq T))

/-- Comparisons in both directions exhibit the category as that of double loops in a complete fold
Segal space. -/
abbrev toLoopComparisons (hX : IsCompleteNFoldSegal X) : LoopComparisons X x B :=
  d.toLoopComparisonsOfSegal hX.1

end GridComparisons

namespace LoopComparisons

variable (c : LoopComparisons X x B)

/-- The exchange of a row whose first cell is a unit and a row whose second cell is a unit is the
braiding of their composites. -/
theorem exchange_eq_braiding {T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)}
    (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T') (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T')
    (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T')
    (u : (c.rowValue (δ 2)).obj ((gridRow 0).obj T) ≅ 𝟙_ B)
    (v : (c.rowValue (δ 0)).obj ((gridRow 2).obj T) ≅ 𝟙_ B)
    (hu : c.exchange (δ 2) ρ σ θ = unitExchange u _)
    (hv : c.exchange (δ 0) ρ σ θ = (unitExchange v _).symm) :
    c.exchange (δ 1) ρ σ θ = β_ _ _ := by
  let η := horizontalIso c
  have n {R S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)} (f : R ⟶ S) : (η.app R).hom ≫
      (c.rowValue (δ 1)).map f = ((c.rowValue (δ 2)).map f ⊗ₘ (c.rowValue (δ 0)).map f) ≫
        (η.app S).hom := (η.hom.naturality f).symm
  have l := horizontalIso_interchange c
  let V (q : ⦋1⦌ ⟶ ⦋2⦌) := (c.rowIso q T).hom ≫ (c.rowValue q).map θ.hom
  let V' (q : ⦋1⦌ ⟶ ⦋2⦌) := ((c.rowValue q).map σ.hom ⊗ₘ (c.rowValue q).map ρ.hom) ≫
    (c.rowIso q T').hom
  have e (q) : V q = (c.exchange q ρ σ θ).hom ≫ V' q := by
    simp [V, V', EndComparisons.exchange, tensorHom_comp_tensorHom_assoc, ← Functor.map_comp]
  have k : ((η.app ((gridRow 0).obj T)).hom ⊗ₘ (η.app ((gridRow 2).obj T)).hom) ≫ V (δ 1) =
      tensorμ _ _ _ _ ≫ (V (δ 2) ⊗ₘ V (δ 0)) ≫ (η.app ((gridRow 1).obj T')).hom := by
    rw [reassoc_of% l T, n, tensorHom_comp_tensorHom_assoc]
  have k' : ((η.app ((gridRow 2).obj T)).hom ⊗ₘ (η.app ((gridRow 0).obj T)).hom) ≫ V' (δ 1) =
      tensorμ _ _ _ _ ≫ (V' (δ 2) ⊗ₘ V' (δ 0)) ≫ (η.app ((gridRow 1).obj T')).hom := by
    rw [tensorHom_comp_tensorHom_assoc, n, n, ← tensorHom_comp_tensorHom_assoc, l T',
      tensorμ_natural_assoc, tensorHom_comp_tensorHom_assoc]
  rw [unitExchange_eq_braiding] at hu
  rw [unitExchange_symm_eq_braiding] at hv
  ext
  rw [← cancel_mono (V' (δ 1)), ← e,
    ← cancel_epi ((η.app ((gridRow 0).obj T)).hom ⊗ₘ (η.app ((gridRow 2).obj T)).hom), k, e, e, hu,
    hv, ← tensorHom_comp_tensorHom_assoc, reassoc_of% tensorμ_comp_braiding
      (braiding_braiding_of_unit u), ← k', BraidedCategory.braiding_naturality_assoc]
  rfl

/-- **An interchange is the braiding.** -/
theorem eq_braiding {a b : B} {s : a ⊗ b ≅ b ⊗ a} (h : c.IsInterchange s) : s = β_ a b := by
  obtain ⟨T, T', ρ, σ, θ, u, v, f, g, hu, hv, hs⟩ := h
  ext
  rw [← cancel_epi (f.hom ⊗ₘ g.hom)]
  refine (congrArg Iso.hom hs).symm.trans ?_
  rw [c.exchange_eq_braiding ρ σ θ u v hu hv]
  exact (BraidedCategory.braiding_naturality _ _).symm

end LoopComparisons

end HigherFusion

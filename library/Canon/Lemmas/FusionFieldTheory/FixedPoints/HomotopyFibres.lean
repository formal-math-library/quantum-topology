/-
Lifting homotopy fixed points along an equivariant map with discrete homotopy fibres.
-/
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.FusionFieldTheory.FixedPoints.DiscreteFibres

/-!
# Homotopy fixed points along a map with discrete homotopy fibres

The homotopy fibre product of an equivariant map with the identity replaces it by an equivariant
Kan fibration, so a homotopy fixed point of the target lifts as soon as the homotopy fibres are
discrete.

* `FusionFieldTheory.exists_fixedPoint_lift_of_π₀`: a fixed point of `R` in the component of `f y`
  lifts to one of `Y` in the component of `y`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {G Y R : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

/-- **Lifting fixed points along discrete homotopy fibres**: let `f` be an equivariant map of Kan
complexes whose associated fibration lifts against the boundaries of dimension at least two. A
homotopy fixed point of the target in the component of `f y` lifts to a homotopy fixed point of
the source in the component of `y`. -/
theorem exists_fixedPoint_lift_of_π₀ [SSet.KanComplex Y] [SSet.KanComplex R] (f : Y ⟶ R)
    [IsModHom G f] (hG : ∀ g : G _⦋0⦌, ∃ e : G _⦋1⦌, G.δ 1 e = oneApp G _ ∧ G.δ 0 e = g)
    (hf : ∀ n, 2 ≤ n → HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
      (hoPullback.snd f (𝟙 R)))
    (y : Y _⦋0⦌) (r : (homotopyFixedPoints G R) _⦋0⦌)
    (hr : SSet.π₀.mk ((homotopyFixedPoints.forget G R).app (op ⦋0⦌) r) =
      SSet.π₀.mk (f.app _ y)) :
    ∃ h : (homotopyFixedPoints G Y) _⦋0⦌,
      SSet.π₀.mk ((homotopyFixedPoints.forget G Y).app (op ⦋0⦌) h) = SSet.π₀.mk y := by
  have := CobordismLow.isModHom_id (G := G) (P := R)
  let _ := CobordismLow.hoPullbackModObj (G := G) f (𝟙 R)
  have hfst := CobordismLow.isModHom_hoPullback_fst (G := G) f (𝟙 R)
  have hsnd := CobordismLow.isModHom_hoPullback_snd (G := G) f (𝟙 R)
  have := fibration_hoPullback_snd f (𝟙 R)
  let r₀ := (homotopyFixedPoints.forget G R).app (op ⦋0⦌) r
  obtain ⟨p, hp₀, hp₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (f.app _ y) r₀).2
    (nonempty_edge_of_π₀_mk_eq R hr.symm)
  let q : Δ[0] ⟶ hoPullback f (𝟙 R) := hoPullback.mk (SSet.const y) (SSet.const r₀) p
    (by rw [SSet.const_comp, hp₀]) (by rw [Category.comp_id, hp₁])
  let m := SSet.yonedaEquiv q
  have hm₁ : (hoPullback.fst f (𝟙 R)).app _ m = y := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  have hm₂ : (hoPullback.snd f (𝟙 R)).app _ m = r₀ := by
    rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  obtain ⟨h, hh⟩ := exists_fixedPoint_lift (hoPullback.snd f (𝟙 R)) hG hf m r hm₂.symm
  let x : (equivariantHom G (hoPullback f (𝟙 R)) Y).toSSet _⦋0⦌ :=
    ⟨_, (ofNatTrans_mem_equivariantHom_iff G _ _ (hoPullback.fst f (𝟙 R)) _).2 hfst⟩
  refine ⟨(homotopyFixedPoints.map x).app (op ⦋0⦌) h, ?_⟩
  refine (congrArg SSet.π₀.mk (homotopyFixedPoints.forget_map_app x (op ⦋0⦌) h)).trans ?_
  change SSet.π₀.mk ((hoPullback.fst f (𝟙 R)).app (op ⦋0⦌) _) = _
  rw [← SSet.mapπ₀_mk, hh, SSet.mapπ₀_mk, hm₁]

end FusionFieldTheory

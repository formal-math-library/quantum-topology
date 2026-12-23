/-
Strict vertices of homotopy fibres.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedComparison
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst

/-!
# Strict vertices of homotopy fibres

A vertex of the source lying on the nose over a vertex of the base gives a vertex of the homotopy
fibre over it. Maps of fibres carry these to one another and, over a fibration, every vertex of
the homotopy fibre shares a component with one of them.

* `FusionFieldTheory.strictVertex`: the vertex of the homotopy fibre.
* `FusionFieldTheory.map_strictVertex`: naturality.
* `FusionFieldTheory.exists_strictVertex`: every component has a strict vertex.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

/-- A vertex of the source lying on the nose over a vertex, in the homotopy fibre over it. -/
def strictVertex {Y R : SSet.{u}} (f : Y ⟶ R) {r₀ : R _⦋0⦌} (y : Y _⦋0⦌)
    (hy : f.app (op ⦋0⦌) y = r₀) : (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (a := SSet.const y) (b := 𝟙 (Δ[0] : SSet.{u}))
    (by rw [SSet.const_comp, hy, Category.id_comp]))

/-- A map of fibres carries strict vertices to strict vertices. -/
theorem map_strictVertex {Y R Y' R' : SSet.{u}} {f : Y ⟶ R} {f' : Y' ⟶ R'} (a : Y ⟶ Y')
    (c : R ⟶ R') (w : f ≫ c = a ≫ f') {r₀ : R _⦋0⦌} {r₁ : R' _⦋0⦌}
    (w' : (SSet.const r₀ : Δ[0] ⟶ R) ≫ c = 𝟙 _ ≫ SSet.const r₁) (y : Y _⦋0⦌)
    (hy : f.app (op ⦋0⦌) y = r₀) (hy' : f'.app (op ⦋0⦌) (a.app (op ⦋0⦌) y) = r₁) :
    (hoPullback.map (g := SSet.const r₀) (g' := SSet.const r₁) a (𝟙 _) c w w').app (op ⦋0⦌)
        (strictVertex f y hy) = strictVertex f' (a.app (op ⦋0⦌) y) hy' := by
  rw [strictVertex, strictVertex, ← SSet.yonedaEquiv_comp, hoPullback.lift_map]
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ ?_)
  · rw [SSet.const_comp]
  · exact Category.comp_id _

/-- A vertex of the fibre of a fibration over a vertex is joined to one on the nose over it. -/
theorem exists_strictVertex {Y R : SSet.{u}} [SSet.KanComplex R] (f : Y ⟶ R) [Fibration f]
    (r₀ : R _⦋0⦌) (κ : (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) _⦋0⦌) :
    ∃ (y : Y _⦋0⦌) (hy : f.app (op ⦋0⦌) y = r₀),
      SSet.π₀.mk (strictVertex f y hy) = SSet.π₀.mk κ := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have sq := IsPullback.of_hasPullback f (SSet.const r₀ : Δ[0] ⟶ R)
  obtain ⟨q₀, hq₀⟩ := ((isWeakEquivalence_hoPullback_lift_of_fibration_fst sq).bijective_mapπ₀).2
    (SSet.π₀.mk κ)
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective q₀
  rw [SSet.mapπ₀_mk] at hq₀
  let j := SSet.yonedaEquiv.symm q ≫ Limits.pullback.fst f (SSet.const r₀ : Δ[0] ⟶ R)
  have hj : j = SSet.const (SSet.yonedaEquiv j) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have hy : f.app (op ⦋0⦌) (SSet.yonedaEquiv j) = r₀ := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, Limits.pullback.condition, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 (Δ[0] : SSet.{u})), Category.id_comp,
      SSet.yonedaEquiv_const]
  refine ⟨_, hy, Eq.trans (congrArg SSet.π₀.mk ?_) hq₀⟩
  rw [strictVertex]
  conv_rhs => rw [← SSet.yonedaEquiv.apply_symm_apply q, ← SSet.yonedaEquiv_comp,
    hoPullback.comp_lift]
  exact congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ hj.symm
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end FusionFieldTheory

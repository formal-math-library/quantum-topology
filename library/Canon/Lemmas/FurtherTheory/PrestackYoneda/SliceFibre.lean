import Canon.Lemmas.FurtherTheory.Yoneda.PointedFibreMappingSpace
import Canon.Lemmas.InfinityCat.LeftStraighten.MappingComplex
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# The fibres of the slice under a vertex

The fibre over `y` of the slice under `x` is the mapping space from `x` to `y`, a vertex going to
its edge.  So maps over the base from a vertex `y` to that slice form this mapping space.

## Main results

* `FurtherTheory.PrestackYoneda.exists_isIso_pullback_mapSpace_edge`
* `FurtherTheory.PrestackYoneda.exists_isIso_pullback_mapSpace`
* `FurtherTheory.PrestackYoneda.exists_isIso_overSHom_mapSpace`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace FurtherTheory.PrestackYoneda

open InfinityCat

/-- The fibre of the slice under `x` over `y` is the mapping space from `x` to `y`, and a vertex
of the fibre goes to its edge. -/
theorem exists_isIso_pullback_mapSpace_edge {C : SSet.{u}} (x y : C _⦋0⦌) :
    ∃ θ : pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ C)) (SSet.const y : Δ[0] ⟶ C) ⟶
      SSet.mapSpace C x y, IsIso θ ∧ ∀ v, (MapSpace.vertexEdge (θ.app _ v)).edge =
        SSet.yonedaEquiv (altSliceUnder.edge ((pullback.fst (altSlice.forget
          (SSet.const x : Δ[0] ⟶ C)) (SSet.const y : Δ[0] ⟶ C)).app _ v)) := by
  let p := altSlice.forget (SSet.const x : Δ[0] ⟶ C)
  let i := pullback.fst p (SSet.const y : Δ[0] ⟶ C)
  have hi : i ≫ p = SSet.const y := pullback.condition.trans (SSet.comp_const _ _)
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq i
  have hG₁ : ι₁ ≫ G = SSet.const y := by
    rw [← altSliceUnder.mk_forget G hG₀, hG]
    exact hi
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq G hG₀ hG₁
  let ψ : SSet.mapSpace C x y ⟶ pullback p (SSet.const y : Δ[0] ⟶ C) :=
    pullback.lift (altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval)
      (stdSimplex.isTerminalObj₀.from _)
      (((altSliceUnder.mk_forget _ _).trans MapSpace.ι₁_eval).trans (SSet.comp_const _ _).symm)
  have hψ : ψ ≫ i = altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval :=
    pullback.lift_fst _ _ _
  refine ⟨θ, ⟨ψ, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _),
    mapSpace_eq_of_family_eq ?_⟩, fun v => congrArg SSet.yonedaEquiv ?_⟩
  · change (θ ≫ ψ) ≫ i = 𝟙 _ ≫ i
    rw [Category.assoc, hψ, altSliceUnder.comp_mk, Category.id_comp]
    refine Eq.trans ?_ hG
    congr 1
  · rw [MapSpace.family_comp, hθ, MapSpace.family_id]
    have hmk : altSliceUnder.mk (ψ ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, hG₀, SSet.comp_const]) =
        altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval := by
      rw [← altSliceUnder.comp_mk ψ G hG₀, hG, hψ]
    have e' := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ▷ Δ[1] ≫ ·)
      (altSlice.eq_of_lift_eq hmk).1
    simpa only [← comp_whiskerRight_assoc, lift_snd_assoc, lift_snd, id_whiskerRight,
      Category.id_comp] using e'
  · change _ = altSliceUnder.edge (i.app _ v)
    rw [← hG, altSliceUnder.edge_mk, ← hθ, MapSpace.family, lift_whiskerRight_assoc, const_comp]

/-- The fibre of the slice under `x` over `y` is the mapping space from `x` to `y`. -/
theorem exists_isIso_pullback_mapSpace {C : SSet.{u}} (x y : C _⦋0⦌) :
    ∃ θ : pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ C)) (SSet.const y : Δ[0] ⟶ C) ⟶
      SSet.mapSpace C x y, IsIso θ :=
  let ⟨θ, h, _⟩ := exists_isIso_pullback_mapSpace_edge x y
  ⟨θ, h⟩

/-- Maps over the base from the vertex `y` to the slice under `x` form the mapping space from `x`
to `y`. -/
theorem exists_isIso_overSHom_mapSpace {C : SSet.{u}} (x y : C _⦋0⦌) :
    ∃ θ : overSHom (Over.mk (SSet.const y : Δ[0] ⟶ C))
      (Over.mk (altSlice.forget (SSet.const x : Δ[0] ⟶ C))) ⟶ SSet.mapSpace C x y, IsIso θ := by
  obtain ⟨θ, hθ⟩ := exists_isIso_pullback_mapSpace x y
  exact ⟨(overSHomIsoMapOver _ _ ≪≫ mapOver.pointIso _ y).hom ≫ θ, inferInstance⟩

end FurtherTheory.PrestackYoneda

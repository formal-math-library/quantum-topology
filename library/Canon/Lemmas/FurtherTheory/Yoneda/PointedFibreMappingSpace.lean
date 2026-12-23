import Canon.InfinityFoundations.HomotopyEquivalence
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ComparisonMap
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects
import Canon.Lemmas.InfinityCat.SpacesPoint

/-!
# The fibre of the universal left fibration is a mapping space

The fibre of `Spaces_{*/} ⟶ Spaces` over a space is the mapping space from the point to it.  Over
the point it is contractible, the point being final among spaces.

See more: Lurie, *Higher topos theory*, Corollary 3.3.2.5.

## Main results

* `FurtherTheory.exists_isIso_mapSpace_fibre_pointedSpacesProjection`
* `FurtherTheory.isHomotopyEquivalence_fibre_pointedSpacesProjection_point`
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace FurtherTheory

open InfinityCat InfinityFoundations

/-- A map to a mapping space is determined by its family of arrows. -/
theorem mapSpace_eq_of_family_eq {C M : SSet.{u}} {a b : C _⦋0⦌}
    {φ ψ : M ⟶ SSet.mapSpace C a b} (h : MapSpace.family φ = MapSpace.family ψ) : φ = ψ := by
  rw [MapSpace.family_eq, MapSpace.family_eq] at h
  refine pullback.hom_ext (MonoidalClosed.uncurry_injective ?_)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  have e : ∀ f : M ⟶ (ihom Δ[1]).obj C,
      (β_ Δ[1] M).hom ≫ (f ▷ Δ[1]) ≫ lift (snd _ _) (fst _ _) = Δ[1] ◁ f := fun f => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have k := congrArg ((β_ Δ[1] M).hom ≫ ·) h
  exact ((reassoc_of% (e (φ ≫ MapSpace.toArrows))) _).symm.trans
    (k.trans ((reassoc_of% (e (ψ ≫ MapSpace.toArrows))) _))

/-- The fibre of the universal left fibration over a space is the mapping space from the point
to it. -/
theorem exists_isIso_mapSpace_fibre_pointedSpacesProjection (z : kanComplexNerve.{w} _⦋0⦌) :
    ∃ θ : (fibre pointedSpacesProjection.{w} z : SSet.{w + 1}) ⟶
        SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point z, IsIso θ := by
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq (fibre pointedSpacesProjection.{w} z).ι
  have hG₁ : ι₁ ≫ G = SSet.const z := by
    rw [← altSliceUnder.mk_forget G hG₀, hG]
    exact fibre_ι_comp _ _
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq G hG₀ hG₁
  let ψ : SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point z ⟶
      fibre pointedSpacesProjection.{w} z :=
    Subcomplex.lift (altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval)
      (range_le_fibre _ z _ ((altSliceUnder.mk_forget _ _).trans MapSpace.ι₁_eval))
  have hψ : ψ ≫ (fibre pointedSpacesProjection.{w} z).ι =
      altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval := Subcomplex.lift_ι _ _
  have key : θ ≫ ψ = 𝟙 _ := by
    refine (cancel_mono (fibre pointedSpacesProjection.{w} z).ι).1 ?_
    rw [Category.assoc, hψ, altSliceUnder.comp_mk, Category.id_comp]
    refine Eq.trans ?_ hG
    congr 1
  refine ⟨θ, ⟨ψ, key, mapSpace_eq_of_family_eq ?_⟩⟩
  rw [MapSpace.family_comp, hθ, MapSpace.family_id]
  have hmk : altSliceUnder.mk (ψ ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, hG₀, SSet.comp_const]) =
      altSliceUnder.mk (mapSpaceEval _ _ _) MapSpace.ι₀_eval := by
    rw [← altSliceUnder.comp_mk ψ G hG₀, hG, hψ]
  have e' := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ▷ Δ[1] ≫ ·)
    (altSlice.eq_of_lift_eq hmk).1
  simpa only [← comp_whiskerRight_assoc, lift_snd_assoc, lift_snd, id_whiskerRight,
    Category.id_comp] using e'

/-- The fibre of the universal left fibration over the point is contractible. -/
theorem isHomotopyEquivalence_fibre_pointedSpacesProjection_point :
    InfinityFoundations.IsHomotopyEquivalence (stdSimplex.isTerminalObj₀.from
      (fibre pointedSpacesProjection.{w} kanComplexNerve.point : SSet.{w + 1})) := by
  obtain ⟨θ, hθ⟩ :=
    exists_isIso_mapSpace_fibre_pointedSpacesProjection kanComplexNerve.point.{w}
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (M := (Δ[0] : SSet.{w + 1}))
    (SSet.const kanComplexNerve.point.{w}) (SSet.comp_const _ _) (SSet.comp_const _ _)
  refine ⟨φ ≫ inv θ, ?_,
    ⟨SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm
      (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩⟩
  obtain ⟨H⟩ := SpacesPoint.nonempty_homotopy
    ((stdSimplex.isTerminalObj₀.from _ : (fibre pointedSpacesProjection.{w}
      kanComplexNerve.point : SSet.{w + 1}) ⟶ Δ[0]) ≫ φ) θ
  refine ⟨{ h := H.h ≫ inv θ, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ inv θ) H.h₀).trans (Category.assoc _ _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ inv θ) H.h₁).trans (IsIso.hom_inv_id θ))
  · ext n ⟨⟨x, hx⟩, t⟩
    exact hx.elim

end FurtherTheory

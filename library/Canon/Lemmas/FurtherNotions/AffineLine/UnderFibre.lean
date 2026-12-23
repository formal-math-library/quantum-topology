import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.MappingSpace
import Canon.Lemmas.InfinityCat.LocalObjects.UnderObjects

/-!
# Fibres of the objects under an object

The fibre over `z` of the objects under `x` is the mapping space from `x` to `z`.  In the coherent
nerve of a simplicial category whose mapping objects are Kan complexes, it is weakly equivalent to
the mapping object.

## Main definitions and results

* `FurtherNotions.toUnderFibre`: the map to the fibre that a family of edges gives.
* `FurtherNotions.isIso_toUnderFibre`: the mapping space is the fibre.
* `FurtherNotions.isWeakEquivalence_toUnderFibre`: so is the mapping object, weakly.
-/

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat CoherentNerve
open FurtherTheory.AnimatedEquivalence (mappingUnit bottomFamily family_mappingUnit
  isWeakEquivalence_mappingUnit)

noncomputable section

namespace FurtherNotions

section

variable {C : SSet.{u}}

/-- The fibre of the objects under a vertex `x` over a vertex `z`. -/
abbrev underFibre (x z : C _⦋0⦌) : SSet.{u} :=
  pullback (altSlice.forget (SSet.const x : Δ[0] ⟶ C)) (SSet.const (X := Δ[0]) z)

/-- A family of edges from `x` to `z`, as a map to the fibre. -/
def toUnderFibre {x z : C _⦋0⦌} {M : SSet.{u}} (G : M ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ G = SSet.const x)
    (h₁ : ι₁ ≫ G = SSet.const z) : M ⟶ underFibre x z :=
  pullback.lift (altSliceUnder.mk G h₀) (stdSimplex.isTerminalObj₀.from M)
    ((altSliceUnder.mk_forget G h₀).trans (h₁.trans (comp_const _ _).symm))

/-- The mapping space is the fibre of the objects under a vertex. -/
theorem isIso_toUnderFibre (x z : C _⦋0⦌) :
    IsIso (toUnderFibre (mapSpaceEval C x z) MapSpace.ι₀_eval MapSpace.ι₁_eval) := by
  let F := underFibre x z
  let κ := toUnderFibre (mapSpaceEval C x z) MapSpace.ι₀_eval MapSpace.ι₁_eval
  have hκ : κ ≫ pullback.fst _ _ = altSliceUnder.mk (mapSpaceEval C x z) MapSpace.ι₀_eval :=
    pullback.lift_fst _ _ _
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq (pullback.fst _ _ : F ⟶ altSliceUnder x)
  have hG₁ : ι₁ ≫ G = SSet.const z := by
    rw [← altSliceUnder.mk_forget G hG₀, hG]
    exact pullback.condition.trans (comp_const _ _)
  obtain ⟨θ, hθ⟩ := MapSpace.exists_family_eq G hG₀ hG₁
  refine ⟨θ, MapSpace.hom_ext_family ?_, pullback.hom_ext ?_
    (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  · rw [MapSpace.family_comp, hθ, MapSpace.family_id]
    have hmk : altSliceUnder.mk (κ ▷ Δ[1] ≫ G) (by rw [ι₀_comp_assoc, hG₀, SSet.comp_const]) =
        altSliceUnder.mk (mapSpaceEval C x z) MapSpace.ι₀_eval := by
      rw [← altSliceUnder.comp_mk κ G hG₀, hG, hκ]
    have e' := congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ▷ Δ[1] ≫ ·)
      (altSlice.eq_of_lift_eq hmk).1
    simpa only [← comp_whiskerRight_assoc, lift_snd_assoc, lift_snd, id_whiskerRight,
      Category.id_comp] using e'
  · rw [Category.assoc, Category.id_comp]
    refine (congrArg (θ ≫ ·) hκ).trans ((altSliceUnder.comp_mk _ _ _).trans (Eq.trans ?_ hG))
    congr 1

end

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ X Y : C, KanComplex (sHom X Y)]

/-- The simplices of maps between two objects are weakly the fibre of the objects under the first
one. -/
theorem isWeakEquivalence_toUnderFibre {X Y : C} {x z : (SimplicialNerve C) _⦋0⦌}
    (hx : vertexOf X = x) (hz : vertexOf Y = z) {M : SSet.{max u v}} (e : M ⟶ liftedHom X Y)
    (he : HigherCat.IsWeakEquivalence e) (G : M ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : bottomFamily e = G) (h₀ : ι₀ ≫ G = SSet.const x) (h₁ : ι₁ ≫ G = SSet.const z) :
    HigherCat.IsWeakEquivalence (toUnderFibre G h₀ h₁) := by
  subst hx hz hG
  have := isIso_toUnderFibre (vertexOf X) (vertexOf Y)
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
    ((he.comp (isWeakEquivalence_mappingUnit X Y)).comp (HigherCat.isWeakEquivalence_of_isIso
      (toUnderFibre (mapSpaceEval _ (vertexOf X) (vertexOf Y)) MapSpace.ι₀_eval MapSpace.ι₁_eval)))
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, toUnderFibre, pullback.lift_fst, toUnderFibre, pullback.lift_fst,
    altSliceUnder.comp_mk]
  congr 1
  exact family_mappingUnit e

end FurtherNotions

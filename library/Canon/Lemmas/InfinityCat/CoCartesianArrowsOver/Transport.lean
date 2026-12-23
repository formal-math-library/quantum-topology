import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# Transport and families of coCartesian arrows

Let `p : X ⟶ S` be a coCartesian fibration and `g : W ⟶ S^Δ[1]` a family of arrows of the base.
A coCartesian arrow of `X` over the value `g w` is determined by its start, and its end is the
transport of the start along `g w`.  Transport of arrows along an edge of `W` is transport of
their starts.

## Main results

* `InfinityCat.coCartesianArrowsOver.areNaturallyEquivalent_start_comp`
* `InfinityCat.coCartesianArrowsOver.areNaturallyEquivalent_comp_start`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat.coCartesianArrowsOver

variable {X S W : SSet.{u}} {p : X ⟶ S} {g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S}

variable (g) in
/-- The value of the family of arrows at a parameter, as an edge. -/
noncomputable def edgeAt (w : W _⦋0⦌) :
    Edge ((g ≫ arrowEnd S 0).app _ w) ((g ≫ arrowEnd S 1).app _ w) :=
  Edge.mk (ihomEdge (g.app _ w)) (ihomEdge_δ_one_eq _) (ihomEdge_δ_zero_eq _)

variable (p g) in
/-- The start of the arrows over one parameter. -/
noncomputable abbrev startAt (w : W _⦋0⦌) :
    (fibre (proj p g) w : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 0).app _ w) :=
  fibreMapOver (g ≫ arrowEnd S 0) (start p g) start_comp w

variable (p g) in
/-- The end of the arrows over one parameter. -/
noncomputable abbrev finishAt (w : W _⦋0⦌) :
    (fibre (proj p g) w : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 1).app _ w) :=
  fibreMapOver (g ≫ arrowEnd S 1) (finish p g) finish_comp w

/-- The end of an arrow is the transport of its start. -/
theorem areNaturallyEquivalent_start_comp (hp : IsCoCartesianFibration p) (w : W _⦋0⦌)
    {G : (fibre p ((g ≫ arrowEnd S 0).app _ w) : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 1).app _ w)}
    (hG : IsAssociatedFunctor p (edgeAt g w) G) :
    AreNaturallyEquivalent (startAt p g w ≫ G) (finishAt p g w) := by
  have hends : ∀ i : Fin 2, lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd _ _) (fst _ _) ≫ uncurry ((fibre (proj p g) w).ι ≫ arrow p g) =
        (fibre (proj p g) w).ι ≫ arrow p g ≫ arrowEnd X i := fun i => by
    rw [← Category.assoc, comp_lift, lift_snd, lift_fst, lift_const_uncurry, Category.assoc]
  refine hG.areNaturallyEquivalent_comp_of_transformation hp
    (h := lift (snd _ _) (fst _ _) ≫ uncurry ((fibre (proj p g) w).ι ≫ arrow p g))
    ⟨?_, fun x => ?_⟩ ((hends 0).trans (Subcomplex.lift_ι _ _).symm)
    ((hends 1).trans (Subcomplex.lift_ι _ _).symm)
  · rw [Category.assoc, ← uncurry_natural_right, Category.assoc, arrow_map, ← Category.assoc,
      fibre_ι_comp, SSet.const_comp, InfinityCat.uncurry_const, lift_fst_assoc]
    rfl
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact isCoCartesianEdge_arrow _

/-- Transport of arrows is transport of their starts. -/
theorem areNaturallyEquivalent_comp_start [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) {w w' : W _⦋0⦌} {e : Edge w w'}
    {F : (fibre (proj p g) w : SSet.{u}) ⟶ fibre (proj p g) w'}
    (hF : IsAssociatedFunctor (proj p g) e F)
    {G : (fibre p ((g ≫ arrowEnd S 0).app _ w) : SSet.{u}) ⟶ fibre p ((g ≫ arrowEnd S 0).app _ w')}
    (hG : IsAssociatedFunctor p (e.map (g ≫ arrowEnd S 0)) G) :
    AreNaturallyEquivalent (startAt p g w ≫ G) (F ≫ startAt p g w') := by
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hF
  refine hG.areNaturallyEquivalent_comp_of_transformation hp (h := h ≫ start p g)
    ⟨?_, fun x => ?_⟩ ?_ ?_
  · rw [Category.assoc, start_comp, ← Category.assoc, hh, Category.assoc,
      SSet.yonedaEquiv_symm_comp]
    rfl
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact (isCoCartesianEdge_proj_iff hp _).1 (hhc x)
  · rw [← Category.assoc, h₀]
    exact (Subcomplex.lift_ι _ _).symm
  · rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    exact congrArg (F ≫ ·) (Subcomplex.lift_ι _ _).symm

end InfinityCat.coCartesianArrowsOver

import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Basic

/-!
# The part of a family over a cylinder of arrows

A family `g : W ⟶ S^Δ[1]` of arrows of the base of a map `p : X ⟶ S` is a map `Δ[1] × W ⟶ S`.  The
part of `X` over this cylinder contains the part over its end `{1} × W`, and a family of coCartesian
arrows of `X` over `g` has values in it.

## Main definitions

* `InfinityCat.coCartesianArrowsOver.cylinder p g`: the part of `X` over the cylinder.
* `InfinityCat.coCartesianArrowsOver.last p g`: the part of `X` over the end of the cylinder.
* `InfinityCat.coCartesianArrowsOver.evaluation p g`: the values of the coCartesian arrows.
* `InfinityCat.coCartesianArrowsOver.target p g`: their ends.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open MonoidalClosed (uncurry)

noncomputable section

namespace InfinityCat.coCartesianArrowsOver

variable {X S W : SSet.{u}} (p : X ⟶ S) (g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S)

/-- The part of `X` over the cylinder of the arrows. -/
abbrev cylinder : SSet.{u} := pullback p (uncurry g)

/-- The part of `X` over the ends of the arrows. -/
abbrev last : SSet.{u} := pullback p (g ≫ arrowEnd S 1)

/-- The part over the ends of the arrows lies in the part over their cylinder. -/
def lastInclusion : last p g ⟶ cylinder p g :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W))
    (by rw [pullback.condition, Category.assoc, lift_const_uncurry])

theorem lastInclusion_fst : lastInclusion p g ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

theorem lastInclusion_snd : lastInclusion p g ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) :=
  pullback.lift_snd _ _ _

instance mono_lastInclusion : Mono (lastInclusion p g) where
  right_cancellation a b h := by
    have h₁ := congrArg (· ≫ pullback.fst _ _) h
    have h₂ := congrArg (· ≫ pullback.snd _ _ ≫ snd _ _) h
    simp only [Category.assoc, lastInclusion_fst, ← Category.assoc (lastInclusion p g),
      lastInclusion_snd, lift_snd, Category.comp_id] at h₁ h₂
    exact pullback.hom_ext h₁ h₂

/-- The values of the coCartesian arrows over the given ones. -/
def evaluation : (Δ[1] : SSet.{u}) ⊗ coCartesianArrowsOver p g ⟶ cylinder p g :=
  pullback.lift (uncurry (arrow p g)) (Δ[1] ◁ proj p g) (by
    rw [← MonoidalClosed.uncurry_natural_right, arrow_map, MonoidalClosed.uncurry_natural_left])

theorem evaluation_fst : evaluation p g ≫ pullback.fst _ _ = uncurry (arrow p g) :=
  pullback.lift_fst _ _ _

/-- The end of a coCartesian arrow, with the arrow that it lies over. -/
def target : coCartesianArrowsOver p g ⟶ last p g :=
  pullback.lift (finish p g) (proj p g) finish_comp

theorem target_fst : target p g ≫ pullback.fst _ _ = finish p g :=
  pullback.lift_fst _ _ _

theorem target_snd : target p g ≫ pullback.snd _ _ = proj p g :=
  pullback.lift_snd _ _ _

variable {p g} in
/-- Families of coCartesian arrows are determined by their points. -/
theorem hom_ext {K : SSet.{u}} {σ τ : K ⟶ coCartesianArrowsOver p g}
    (h : σ ≫ proj p g = τ ≫ proj p g)
    (h' : uncurry (σ ≫ arrow p g) = uncurry (τ ≫ arrow p g)) : σ = τ := by
  refine pullback.hom_ext ((cancel_mono (coCartesianArrows p).ι).1 ?_) h
  simpa only [Category.assoc] using MonoidalClosed.uncurry_injective h'

end InfinityCat.coCartesianArrowsOver

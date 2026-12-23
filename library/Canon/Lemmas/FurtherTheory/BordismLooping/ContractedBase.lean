import Canon.Lemmas.HigherCat.InvertibleArrow
import Canon.Lemmas.HigherCat.LoopingEmptyBoundary

/-!
# Homotopy fibres over a contracted base

If a simplicial set contracts to a vertex along a homotopy that keeps the vertex fixed, then the
projection from the homotopy fibre of every map to it, over this vertex, to the source of the map
is a weak homotopy equivalence. No simplicial set has to be a Kan complex.

## Main results

* `FurtherTheory.isWeakEquivalence_hoPullback_fst`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FurtherTheory

variable {A Z W V : SSet.{u}}

/-- The two ends of a homotopy have the same class. -/
theorem mk_incl_comp_eq (H : Δ[1] ⊗ W ⟶ Z) :
    HomotopyClass.mk (pathSpace.incl W 0 ≫ H) = HomotopyClass.mk (pathSpace.incl W 1 ≫ H) :=
  HomotopyClass.mk_eq_of_homotopy
    { h := (β_ W Δ[1]).hom ≫ H
      h₀ := by
        rw [← Category.assoc]
        congr 1
      h₁ := by
        rw [← Category.assoc]
        congr 1
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- A vertex of the interval, as a constant map. -/
def vertexMap (W : SSet.{u}) (i : Fin 2) : W ⟶ Δ[1] :=
  SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)

/-- Constant maps to the interval restrict to constant maps. -/
theorem comp_vertexMap (w : V ⟶ W) (i : Fin 2) : w ≫ vertexMap W i = vertexMap V i :=
  SSet.comp_const _ _

/-- The inclusion of an end of the cylinder, as a pair. -/
theorem incl_eq_lift (W : SSet.{u}) (i : Fin 2) :
    pathSpace.incl W i = lift (vertexMap W i) (𝟙 W) :=
  rfl

/-- The minimum of `0` and a time is `0`. -/
theorem vertexMap_zero_min (s : W ⟶ Δ[1]) :
    lift (vertexMap W 0) s ≫ intervalMin = vertexMap W 0 := by
  have h := congrArg (s ≫ ·) lift_const_zero_id_intervalMin
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
  exact h

/-- The minimum of `1` and a time is that time. -/
theorem vertexMap_one_min (s : W ⟶ Δ[1]) : lift (vertexMap W 1) s ≫ intervalMin = s := by
  have h := congrArg (s ≫ ·) lift_const_one_id_intervalMin
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
  exact h

/-- The minimum of a time and `0` is `0`. -/
theorem min_vertexMap_zero (s : W ⟶ Δ[1]) :
    lift s (vertexMap W 0) ≫ intervalMin = vertexMap W 0 := by
  have h := congrArg (s ≫ ·) lift_id_const_zero_intervalMin
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
  exact h

/-- The minimum of a time and `1` is that time. -/
theorem min_vertexMap_one (s : W ⟶ Δ[1]) : lift s (vertexMap W 1) ≫ intervalMin = s := by
  have h := congrArg (s ≫ ·) lift_id_const_one_intervalMin
  rw [comp_lift_assoc, Category.comp_id, SSet.comp_const] at h
  exact h

/-- A map from a cylinder at an end. -/
theorem lift_vertexMap_comp (K : Δ[1] ⊗ W ⟶ Z) (w : V ⟶ W) (i : Fin 2) :
    lift (vertexMap V i) w ≫ K = w ≫ pathSpace.incl W i ≫ K := by
  rw [← Category.assoc, incl_eq_lift, comp_lift, comp_vertexMap, Category.comp_id]

/-- A family of paths at an end. -/
theorem lift_vertexMap_uncurry (γ : W ⟶ pathSpace Z) (w : V ⟶ W) (i : Fin 2) :
    lift (vertexMap V i) w ≫ MonoidalClosed.uncurry γ = w ≫ γ ≫ pathSpace.ev Z i := by
  rw [lift_vertexMap_comp, pathSpace.comp_ev]

/-- The restriction of a family of paths given by a map from a cylinder. -/
theorem comp_curry_eq {K : Δ[1] ⊗ W ⟶ Z} {p : V ⟶ pathSpace Z} (w : V ⟶ W)
    (h : lift (fst _ _) (snd _ _ ≫ w) ≫ K = MonoidalClosed.uncurry p) :
    w ≫ MonoidalClosed.curry K = p := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, ← h]
  congr 1

/-- An end of a family of paths given by a map from a cylinder. -/
theorem curry_comp_ev (K : Δ[1] ⊗ (Δ[1] ⊗ W) ⟶ Z) (i : Fin 2) :
    MonoidalClosed.curry K ≫ pathSpace.ev Z i =
      lift (vertexMap _ i) (lift (fst _ _) (snd _ _)) ≫ K := by
  rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, incl_eq_lift, lift_fst_snd]

variable (f : A ⟶ Z) (g : Δ[0] ⟶ Z) (H : Δ[1] ⊗ Z ⟶ Z)

/-- The path of a point of a homotopy fibre, pushed along `H` up to the time `s`. -/
def pushPath : Δ[1] ⊗ (Δ[1] ⊗ hoPullback f g) ⟶ Z :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ intervalMin)
    (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H

/-- The path of a point of a homotopy fibre, stopped at the time `s` and pushed along `H`. -/
def stopPath : Δ[1] ⊗ (Δ[1] ⊗ hoPullback f g) ⟶ Z :=
  lift (fst _ _)
    (lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ intervalMin) (snd _ _ ≫ snd _ _) ≫
      MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H

/-- The pushed path at given times of a given point. -/
theorem comp_pushPath (t s : W ⟶ Δ[1]) (p : W ⟶ hoPullback f g) :
    lift t (lift s p) ≫ pushPath f g H = lift (lift t s ≫ intervalMin)
      (lift t p ≫ MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H := by
  simp [pushPath, comp_lift_assoc]

/-- The stopped path at given times of a given point. -/
theorem comp_stopPath (t s : W ⟶ Δ[1]) (p : W ⟶ hoPullback f g) :
    lift t (lift s p) ≫ stopPath f g H = lift t
      (lift (lift t s ≫ intervalMin) p ≫ MonoidalClosed.uncurry (hoPullback.path f g)) ≫ H := by
  simp [stopPath, comp_lift_assoc]

variable {f g H}
variable (h₀ : pathSpace.incl Z 0 ≫ H = 𝟙 Z)
  (h₁ : pathSpace.incl Z 1 ≫ H = SSet.stdSimplex.isTerminalObj₀.from Z ≫ g)
  (hg : (Δ[1] ◁ g) ≫ H = snd _ _ ≫ g)

include h₀ in
/-- The contraction at the time `0`. -/
theorem lift_zero_comp (z : W ⟶ Z) : lift (vertexMap W 0) z ≫ H = z := by
  rw [lift_vertexMap_comp, h₀, Category.comp_id]

include h₁ in
/-- The contraction at the time `1`. -/
theorem lift_one_comp (z : W ⟶ Z) (b : W ⟶ Δ[0]) : lift (vertexMap W 1) z ≫ H = b ≫ g := by
  rw [lift_vertexMap_comp, h₁, ← Category.assoc]
  congr 1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

include hg in
/-- The contraction at the vertex. -/
theorem lift_comp_of_base (s : W ⟶ Δ[1]) (b : W ⟶ Δ[0]) : lift s (b ≫ g) ≫ H = b ≫ g := by
  have h : lift s (b ≫ g) = lift s b ≫ (Δ[1] ◁ g) := by ext : 1 <;> simp
  rw [h, Category.assoc, hg, lift_snd_assoc]

/-- Pushing the paths of the points of a homotopy fibre. -/
def fibrePushHomotopy : Δ[1] ⊗ hoPullback f g ⟶ hoPullback f g :=
  hoPullback.mk (snd _ _ ≫ hoPullback.fst f g) (snd _ _ ≫ hoPullback.snd f g)
    (MonoidalClosed.curry (pushPath f g H))
    (by rw [curry_comp_ev, comp_pushPath, vertexMap_zero_min, lift_vertexMap_uncurry,
      lift_zero_comp h₀, ← hoPullback.condition₀, Category.assoc])
    (by rw [curry_comp_ev, comp_pushPath, vertexMap_one_min, lift_vertexMap_uncurry,
      ← hoPullback.condition₁, ← Category.assoc, lift_comp_of_base hg])

/-- Stopping the paths of the points of a homotopy fibre. -/
def fibreStopHomotopy : Δ[1] ⊗ hoPullback f g ⟶ hoPullback f g :=
  hoPullback.mk (snd _ _ ≫ hoPullback.fst f g) (snd _ _ ≫ hoPullback.snd f g)
    (MonoidalClosed.curry (stopPath f g H))
    (by rw [curry_comp_ev, comp_stopPath, vertexMap_zero_min, lift_vertexMap_uncurry,
      lift_zero_comp h₀, ← hoPullback.condition₀, Category.assoc])
    (by rw [curry_comp_ev, comp_stopPath, lift_one_comp h₁])

/-- The section of the projection of a homotopy fibre: the paths along the contraction. -/
def fibreSection : A ⟶ hoPullback f g :=
  hoPullback.mk (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A)
    (MonoidalClosed.curry ((Δ[1] ◁ f) ≫ H))
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, incl_eq_lift, lift_whiskerLeft_assoc,
        lift_zero_comp h₀])
    (by
      rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, incl_eq_lift, lift_whiskerLeft_assoc,
        lift_one_comp h₁])

/-- Pushing starts at the identity. -/
theorem incl_zero_fibrePushHomotopy :
    pathSpace.incl _ 0 ≫ fibrePushHomotopy (f := f) h₀ hg = 𝟙 _ := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, fibrePushHomotopy, hoPullback.mk_fst, incl_eq_lift, lift_snd_assoc]
  · rw [Category.assoc, fibrePushHomotopy, hoPullback.mk_path, Category.id_comp]
    refine comp_curry_eq _ ?_
    rw [incl_eq_lift, comp_lift, Category.comp_id, comp_vertexMap, comp_pushPath,
      min_vertexMap_zero, lift_zero_comp h₀, lift_fst_snd, Category.id_comp]

/-- Pushing ends where stopping ends. -/
theorem incl_one_fibrePushHomotopy : pathSpace.incl _ 1 ≫ fibrePushHomotopy (f := f) h₀ hg =
    pathSpace.incl _ 1 ≫ fibreStopHomotopy h₀ h₁ := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, Category.assoc, fibrePushHomotopy, fibreStopHomotopy, hoPullback.mk_fst,
      hoPullback.mk_fst]
  · rw [Category.assoc, Category.assoc, fibrePushHomotopy, fibreStopHomotopy, hoPullback.mk_path,
      hoPullback.mk_path]
    refine comp_curry_eq _ ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, incl_eq_lift, comp_lift,
      Category.comp_id, comp_vertexMap, comp_pushPath, min_vertexMap_one]
    have e : Δ[1] ◁ lift (vertexMap _ 1) (𝟙 (hoPullback f g)) =
        lift (fst _ _) (lift (vertexMap _ 1) (snd _ _)) := by
      ext : 1
      · simp
      · ext : 1 <;> simp [comp_vertexMap]
    rw [e, comp_stopPath, min_vertexMap_one]

/-- Stopping starts at the section. -/
theorem incl_zero_fibreStopHomotopy :
    pathSpace.incl _ 0 ≫ fibreStopHomotopy h₀ h₁ = hoPullback.fst f g ≫ fibreSection h₀ h₁ := by
  refine hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  · rw [Category.assoc, Category.assoc, fibreSection, fibreStopHomotopy, hoPullback.mk_fst,
      hoPullback.mk_fst, incl_eq_lift, lift_snd_assoc, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, Category.assoc, fibreSection, fibreStopHomotopy, hoPullback.mk_path,
      hoPullback.mk_path]
    refine comp_curry_eq _ ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, incl_eq_lift, comp_lift,
      Category.comp_id, comp_vertexMap, comp_stopPath, min_vertexMap_zero, lift_vertexMap_uncurry,
      ← hoPullback.condition₀, ← Category.assoc (Δ[1] ◁ _)]
    congr 1

include h₀ h₁ hg in
/-- Over a contracted base the projection of a homotopy fibre to the source is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_hoPullback_fst : IsWeakEquivalence (hoPullback.fst f g) := by
  refine isWeakEquivalence_of_homotopyInverse _ (fibreSection h₀ h₁) ?_ ?_
  · rw [← incl_zero_fibreStopHomotopy, mk_incl_comp_eq, ← incl_one_fibrePushHomotopy h₀ h₁ hg,
      ← mk_incl_comp_eq, incl_zero_fibrePushHomotopy]
  · rw [fibreSection, hoPullback.mk_fst]

end FurtherTheory

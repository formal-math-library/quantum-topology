import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms

/-!
# Strict pullbacks along left fibrations

The strict pullback of left fibrations over a base along a left fibration is the fibre product by
paths.

## Main results

* `InfinityCat.pathFibreProduct.isEquivalenceOver_lift_of_leftFibrations_left`,
  `InfinityCat.pathFibreProduct.isEquivalenceOver_lift_of_leftFibrations_right`
-/

universe u

open CategoryTheory Limits Simplicial SSet HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismSingularities.Pullback

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {T X U V : Over B}

/-- The map on fibres of a map over the base is its base change. -/
theorem isPullback_fibreMap (φ : X ⟶ V) (s : B _⦋0⦌) :
    IsPullback (pullback.fst X.hom (SSet.const (X := Δ[0]) s))
      (pullbackFibreMap φ.left (Over.w φ) (SSet.const (X := Δ[0]) s)) φ.left
      (pullback.fst V.hom (SSet.const (X := Δ[0]) s)) := by
  refine (IsPullback.of_right ?_ (pullbackFibreMap_fst φ.left (Over.w φ) _)
    (IsPullback.of_hasPullback V.hom _).flip).flip
  rw [pullbackFibreMap_snd, Over.w φ]
  exact (IsPullback.of_hasPullback X.hom _).flip

variable {a : T ⟶ X} {b : T ⟶ U} {f : X ⟶ V} {g : U ⟶ V}

/-- The fibres of a strict pullback along a left fibration form a homotopy pullback. -/
theorem isHomotopyPullback_fibreMap (w : a ≫ f = b ≫ g)
    (sq : IsPullback a.left b.left f.left g.left) (hf : leftFibrations f.left)
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (s : B _⦋0⦌) :
    IsHomotopyPullback (pullbackFibreMap a.left (Over.w a) (SSet.const (X := Δ[0]) s))
      (pullbackFibreMap b.left (Over.w b) _) (pullbackFibreMap f.left (Over.w f) _)
      (pullbackFibreMap g.left (Over.w g) _) := by
  have := kanComplex_fibre_of_leftFibration hX s
  have := kanComplex_fibre_of_leftFibration hU s
  have := kanComplex_fibre_of_leftFibration hV s
  have : Fibration (pullbackFibreMap f.left (Over.w f) (SSet.const (X := Δ[0]) s)) :=
    SSet.leftFibrations.fibration_of_kanComplex
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_fibreMap f s) hf)
  refine isHomotopyPullback_of_isPullback_of_fibration_left
    (IsPullback.of_right ?_ (fibreMap_comm w s) (isPullback_fibreMap f s))
  rw [pullbackFibreMap_fst, pullbackFibreMap_fst]
  exact (isPullback_fibreMap b s).paste_horiz sq

variable [Quasicategory B]

/-- **A strict pullback along a left fibration is a fibre product by paths.** -/
theorem isEquivalenceOver_lift_of_leftFibrations_left (w : a ≫ f = b ≫ g)
    (sq : IsPullback a.left b.left f.left g.left) (hf : leftFibrations f.left)
    (hT : leftFibrations T.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) :
    IsEquivalenceOver T.hom (pathFibreProduct f g).hom (lift a b w).left :=
  isEquivalenceOver_of_isWeakEquivalence_fibres hT (leftFibrations_hom _ _ hX hU hV) _ fun s =>
    (isWeakEquivalence_fibre_lift_iff f g hX hU hV a b w s).2
      (isHomotopyPullback_fibreMap w sq hf hX hU hV s)

/-- The same with the left fibration second. -/
theorem isEquivalenceOver_lift_of_leftFibrations_right (w : a ≫ f = b ≫ g)
    (sq : IsPullback a.left b.left f.left g.left) (hg : leftFibrations g.left)
    (hT : leftFibrations T.hom) (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) :
    IsEquivalenceOver T.hom (pathFibreProduct f g).hom (lift a b w).left :=
  isEquivalenceOver_of_isWeakEquivalence_fibres hT (leftFibrations_hom _ _ hX hU hV) _ fun s =>
    (isWeakEquivalence_fibre_lift_iff f g hX hU hV a b w s).2
      ((isHomotopyPullback_flip_iff _ _ _ _).1
        (isHomotopyPullback_fibreMap w.symm sq.flip hg hU hX hV s))

end InfinityCat.pathFibreProduct

end

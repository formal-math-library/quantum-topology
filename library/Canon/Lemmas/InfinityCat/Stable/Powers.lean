import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.PowerFunctorExistence
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.StablePushouts
import Canon.Lemmas.InfinityCat.Stable.ZeroSuspension
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# Powers of an object of a stable infinity-category

The objects of a stable infinity-category have power functors.  The projections from the square of
an object are invertible only if the object is zero.

## Main results

* `InfinityCat.exists_isPowerFunctor_of_isStableCategory`: existence.
* `InfinityCat.isZeroVertex_of_isInvertibleEdge_cofanLeg`: projections.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- Maps to an object are equal if one of several projections from a power of it is invertible. -/
theorem eq_of_isIso_proj {D : Type*} [Category* D] {J : Type*} {X P Y : D} {π : J → (P ⟶ X)}
    (L : IsLimit (Fan.mk P π)) {i j : J} (hij : j ≠ i) (hi : IsIso (π i)) (f g : Y ⟶ X) :
    f = g := by
  classical
  have hπ : ∀ (h : J → (Y ⟶ X)) l, Fan.IsLimit.lift L h ≫ π l = h l := Fan.IsLimit.fac L
  have e : Fan.IsLimit.lift L (fun _ => f) =
      Fan.IsLimit.lift L fun l => if l = i then f else g := by
    rw [← cancel_mono (π i), hπ, hπ, if_pos rfl]
  rw [← hπ (fun _ => f) j, e, hπ, if_neg hij]

variable {E : SSet.{u}}

/-- **The objects of a stable infinity-category have powers.** -/
theorem exists_isPowerFunctor_of_isStableCategory (hE : IsStableCategory E) (c : E _⦋0⦌) :
    ∃ P, IsPowerFunctor c P := by
  have := hE.quasicategory
  have : Quasicategory E.op := JoyalHorn.quasicategory_op
  refine FurtherTheory.AugmentedCechNerve.exists_isPowerFunctor (fun n => ?_) c
  have : (DiscreteDiagram.sset (ULift.{u} (Fin n))).Finite := LeftExactCone.finite_discrete _
  exact hasColimitsOfShape_of_iso_shape (DiscreteDiagram.discreteNerveIso _).symm
    (hasColimitsOfShape_of_hasFiniteColimits
      (hasFiniteColimits_of_stable (isStableCategory_op hE)) _)

/-- An object of a stable infinity-category is zero if it has one class of endomorphisms. -/
theorem isZeroVertex_of_subsingleton (hE : IsStableCategory E) {x : E _⦋0⦌}
    (hx : Subsingleton (hoObj x ⟶ hoObj x)) : IsZeroVertex E x := by
  have := hE.quasicategory
  obtain ⟨z, hz⟩ := hE.exists_zero
  obtain ⟨f⟩ := (isStronglyInitial_of_isHomInitial hz.1).nonempty_edge x
  obtain ⟨g⟩ := ((isStronglyFinal_iff_isHomTerminal z).2 hz.2).nonempty_edge x
  exact isZeroVertex_of_iso ⟨homotopyHom f, homotopyHom g,
    (subsingleton_hom_of_isHomInitial hz.1 _).elim _ _, hx.elim _ _⟩ hz

/-- **An object is zero if a projection from its square is invertible.** -/
theorem isZeroVertex_of_isInvertibleEdge_cofanLeg (hE : IsStableCategory E) {c : E _⦋0⦌}
    {P : nerve FintypeCat.Skeleton.{u}ᵒᵖ ⟶ E} (hP : IsPowerFunctor c P) {i : ULift.{u} (Fin 2)}
    (hi : IsInvertibleEdge (cofanLeg (pointsCofan 2) P i)) : IsZeroVertex E c := by
  have := hE.quasicategory
  obtain ⟨⟨e, he⟩, hlim⟩ := hP
  obtain ⟨L⟩ := nonempty_isLimit_fan_cofanLeg (pointsCofan 2) (hlim 2)
  obtain ⟨j, hj⟩ := exists_ne i
  exact isZeroVertex_of_iso (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class e).1 he))
    (isZeroVertex_of_subsingleton hE
      ⟨eq_of_isIso_proj L hj ((isInvertibleEdge_iff_isIso_class _).1 hi)⟩)

end InfinityCat

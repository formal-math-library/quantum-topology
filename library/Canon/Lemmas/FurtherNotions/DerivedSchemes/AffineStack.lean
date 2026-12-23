import Canon.Lemmas.DerivedGeometry.AffineMorphism.DiagonalSurjective
import Canon.Lemmas.DerivedGeometry.AffineOpenBaseChange
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.LocalPreimage
import Canon.Lemmas.InfinityCat.RestrictsPullback
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Affine schemes as derived stacks, and base change to them

A prestack with an initial point is the affine scheme of the algebra of that point, and so a derived
stack: it is a retract of the slice under the point.  Hence the base change of a map of derived
stacks to an affine scheme is a derived stack, and a map to a derived stack whose base changes to
affine schemes are derived stacks has a derived stack as its source.

## Main results

* `FurtherNotions.isAffineMorphismWith_diagonal_baseChange`: the diagonals of affine schemes are closed.
* `FurtherNotions.isDerivedStack_of_retract`: a retract of a derived stack is a derived stack.
* `FurtherNotions.isDerivedStack_of_isStronglyInitial`: affine schemes are derived stacks.
* `FurtherNotions.isDerivedStack_baseChange`: base changes to affine schemes.
* `FurtherNotions.isDerivedStack_of_baseChange`: a prestack is a derived stack if its base change to the
  spectrum of the ground ring is one.
* `FurtherNotions.isDerivedStack_of_forall_baseChange`: descent over a derived stack.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization DerivedGeometry

noncomputable section

namespace FurtherNotions

/-- Base changes to affine schemes of a left fibration over `B` are left fibrations over `B`. -/
theorem leftFibrations_baseChange {B V X : SSet.{u}} [Quasicategory X] {p : V ⟶ B}
    (hp : leftFibrations p) (f : V ⟶ X) (x : X _⦋0⦌) :
    leftFibrations ((pointFibreProduct f x).ι ≫ fst _ _ ≫ p) :=
  MorphismProperty.comp_mem leftHornInclusions.{u}.rlp ((pointFibreProduct f x).ι ≫ fst _ _) p
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (isPullback_fibreProduct f _).flip (altSlice.leftFibrations_forget _)) hp

variable {k : Type u} [CommRing k]

/-- An affine scheme is affine over the point. -/
theorem isAffineMorphism_toPoint_spec (A : (animatedAlgebras k) _⦋0⦌) :
    IsAffineMorphism (Prestack.Hom.points (Prestack.toPoint (Prestack.Spec A))) := by
  have := animatedAlgebras.quasicategory k
  exact isAffineMorphism_of_isStronglyInitial hasPushouts_animatedAlgebras
    (Prestack.Hom.points (Prestack.toPoint (Prestack.Spec A))) (Prestack.point k).property
    (by rw [Prestack.Hom.points_proj]; exact (Prestack.Spec A).property)
    ⟨_, HomInitial.isStronglyInitial_identity A⟩ ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩

/-- **The base changes of an affine map to affine schemes have closed diagonal.** -/
theorem isAffineMorphismWith_diagonal_baseChange {V X : Prestack k} {f : V ⟶ X}
    (hf : IsAffineMorphism (Prestack.Hom.points f)) (x : X.points _⦋0⦌) :
    let p := (pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj
    IsAffineMorphismWith ((fibreProduct p p).ι ≫ fst _ _ ≫ p)
      {e | Function.Surjective (animatedAlgebras.piZeroMap e)} (diagonal p) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨c, hc⟩ := hf x
  exact isAffineMorphismWith_diagonal hasPushouts_animatedAlgebras
    ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩ (leftFibrations_baseChange V.property _ x) hc

/-- Maps into a derived stack descend along descent cones. -/
theorem restricts_of_isDerivedStack {W : Over (animatedAlgebras k)} (hW : IsDerivedStack W)
    (c : DescentCone k) : Restricts c.inclusion W :=
  (isLocalAlong_iff_restricts c.inclusion hW.1).1 ((isDerivedStack_iff hW.1).1 hW c)

/-- A retract of a derived stack is a derived stack. -/
theorem isDerivedStack_of_retract {V W : Over (animatedAlgebras k)} (h : Retract W V)
    (hV : IsDerivedStack V) : IsDerivedStack W := by
  have hr : h.i.left ≫ h.r.left = 𝟙 W.left := by rw [← Over.comp_left, h.retract, Over.id_left]
  have hW : leftFibrations W.hom :=
    MorphismProperty.of_retract (P := leftHornInclusions.{u + 1}.rlp)
      { i := Arrow.homMk h.i.left (𝟙 _) (by simp)
        r := Arrow.homMk h.r.left (𝟙 _) (by simp)
        retract := by
          ext1
          · exact hr
          · exact Category.comp_id _ } hV.1
  have e {T : SSet.{u + 1}} (t : T ⟶ animatedAlgebras k) :
      mapOver.postcomp t h.i.left (Over.w h.i) ≫ mapOver.postcomp t h.r.left (Over.w h.r) = 𝟙 _ :=
    (mapOver.postcomp_comp t _ _ _ _).trans (mapOver.postcomp_id t _ _ hr)
  refine (isDerivedStack_iff hW).2 fun c => isLocalAlong_of_restricts hW ?_
  let d : RetractArrow (restr c.inclusion W) (restr c.inclusion V) :=
    { i := Arrow.homMk (mapOver.postcomp _ h.i.left (Over.w h.i))
        (mapOver.postcomp _ h.i.left (Over.w h.i))
        (mapOver.postcomp_precomp _ (Over.w c.inclusion) _ _)
      r := Arrow.homMk (mapOver.postcomp _ h.r.left (Over.w h.r))
        (mapOver.postcomp _ h.r.left (Over.w h.r))
        (mapOver.postcomp_precomp _ (Over.w c.inclusion) _ _)
      retract := by ext1 <;> exact e _ }
  exact MorphismProperty.of_retract (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) d
    (restricts_of_isDerivedStack hV c)

/-- A prestack is a derived stack if its base change to the affine of an initial algebra is one. -/
theorem isDerivedStack_of_baseChange {V : Prestack k} {a : (animatedAlgebras k) _⦋0⦌}
    (ha : IsStronglyInitial a)
    (h : IsDerivedStack (Over.mk ((pointFibreProduct V.proj a).ι ≫ fst _ _ ≫ V.proj))) :
    IsDerivedStack V.obj := by
  have := animatedAlgebras.quasicategory k
  let t := (pointFibreProduct V.proj a).ι ≫ fst _ _
  have ht : SSet.trivialFibrations ((pointFibreProduct V.proj a).ι ≫ fst _ _) :=
    SSet.trivialFibrations_of_isPullback (isPullback_fibreProduct V.proj _).flip
      (HomInitial.trivialFibrations_forget (IsStronglyInitial.isHomInitial ha))
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  have hsV : s ≫ t ≫ V.proj = V.proj :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.proj) hs).trans (Category.id_comp _))
  exact isDerivedStack_of_retract (V := Over.mk (t ≫ V.proj))
    ⟨Over.homMk s hsV, Over.homMk t rfl, by ext1; exact hs⟩ h

/-- The cone of a descent cone has an initial vertex. -/
theorem exists_isStronglyInitial_cone (c : DescentCone k) :
    ∃ b : c.cone.left _⦋0⦌, IsStronglyInitial b := by
  rcases c with ⟨n, F⟩ | ⟨A, B, f, X⟩
  · exact ⟨nerveEquiv.symm (op WithTerminal.star), fun m σ hσ =>
      nerve_boundary_extension_of_isInitial (initialOpOfTerminal WithTerminal.starTerminal) m σ hσ⟩
  · exact ⟨nerveEquiv.symm _, fun m σ hσ => nerve_boundary_extension_of_isInitial
      (IsInitial.isInitialObj AsSmall.equiv.functor _ WithInitial.starInitial) m σ hσ⟩

variable [Algebra ℚ k]

/-- **A prestack with an initial point is affine, and so a derived stack.** -/
theorem isDerivedStack_of_isStronglyInitial {W : Over (animatedAlgebras k)}
    (hW : leftFibrations W.hom) {c : W.left _⦋0⦌} (hc : IsStronglyInitial c) :
    IsDerivedStack W := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations hW
  let τ := altSlice.forget (SSet.const c : Δ[0] ⟶ W.left)
  have hx : (SSet.const c : Δ[0] ⟶ W.left) ≫ W.hom = SSet.const (W.hom.app _ c) :=
    SSet.const_comp _ _
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations
    (HomInitial.trivialFibrations_forget (IsStronglyInitial.isHomInitial hc))
  have hsW : s ≫ τ ≫ W.hom = W.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ W.hom) hs).trans (Category.id_comp _))
  refine isDerivedStack_of_retract (V := Over.mk (τ ≫ W.hom))
    ⟨Over.homMk s hsW, Over.homMk τ rfl, by ext1; exact hs⟩ ?_
  let r : Over.mk (τ ≫ W.hom) ⟶ (Prestack.Spec (W.hom.app _ c)).obj :=
    Over.homMk (altSlice.postcomp W.hom hx) (altSlice.postcomp_forget W.hom hx)
  exact isDerivedStack_of_rlp r (altSlice.trivialFibrations_postcomp_vertex hW c hx)
    (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec _)

/-- **The base change of a map of derived stacks to an affine scheme is a derived stack.** -/
theorem isDerivedStack_baseChange {V X : Prestack k} (hV : IsDerivedStack V.obj)
    (hX : IsDerivedStack X.obj) (f : V ⟶ X) (x : X.points _⦋0⦌) :
    IsDerivedStack
      (Over.mk ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ X.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσX : IsDerivedStack (Over.mk (σ ≫ X.proj)) := isDerivedStack_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ X.property)
    (HomInitial.isStronglyInitial_identity x)
  have hp := leftFibrations_baseChange V.property (Prestack.Hom.points f) x
  refine (isDerivedStack_iff hp).2 fun c => isLocalAlong_of_restricts hp ?_
  have sq : IsPullback ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ snd _ _)
      ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _) σ (Prestack.Hom.points f) :=
    (isPullback_fibreProduct (Prestack.Hom.points f) σ).flip
  let r : Over.mk ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj) ⟶
      Over.mk (pullback.snd σ (Prestack.Hom.points f) ≫ Prestack.Hom.points f ≫ X.proj) :=
    Over.homMk sq.isoPullback.hom (by simp)
  refine Restricts.of_trivialFibration r (MorphismProperty.rlp_of_isIso _ sq.isoPullback.hom)
    (MorphismProperty.rlp_of_isIso _ sq.isoPullback.hom)
    (Restricts.pullback (W := Over.mk (σ ≫ X.proj)) (S := X.obj) (Over.homMk σ rfl) hσ hσX.1
      X.property (Prestack.Hom.points f) (restricts_of_isDerivedStack hσX c)
      (restricts_of_isDerivedStack hX c) ?_)
  rw [show Prestack.Hom.points f ≫ X.obj.hom = V.proj from Prestack.Hom.points_proj f]
  exact restricts_of_isDerivedStack hV c

/-- A left fibration over a derived stack is a derived stack if its base changes to affine schemes
are derived stacks. -/
theorem isDerivedStack_of_forall_baseChange {V X : Prestack k} {f : V ⟶ X}
    (hf : leftFibrations (Prestack.Hom.points f)) (hX : IsDerivedStack X.obj)
    (h : ∀ x, IsDerivedStack
      (Over.mk ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj))) :
    IsDerivedStack V.obj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  refine (isDerivedStack_iff V.property).2 fun c => isLocalAlong_of_restricts V.property
    (Restricts.of_lifts f.hom hf (restricts_of_isDerivedStack hX c) fun b => ?_)
  obtain ⟨v, hv⟩ := exists_isStronglyInitial_cone c
  let x : X.points _⦋0⦌ := b.left.app _ v
  let σ := altSlice.forget (SSet.const x : Δ[0] ⟶ X.points)
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  have hσX : IsDerivedStack (Over.mk (σ ≫ X.proj)) := isDerivedStack_of_isStronglyInitial
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hσ X.property)
    (HomInitial.isStronglyInitial_identity x)
  obtain ⟨e, he, -⟩ := leftFibrations.exists_map_of_isStronglyInitial hσ b.left hv
    (altSlice.coconeVertexOf (SSet.const x) x (comp_const _ _) (comp_const _ _))
    (SSet.yonedaEquiv_const x)
  let p : Over.mk (σ ≫ X.proj) ⟶ X.obj := Over.homMk σ rfl
  let e' : c.cone ⟶ Over.mk (σ ≫ X.proj) := Over.homMk e (by rw [← Over.w b, ← he]; rfl)
  have hb : e' ≫ p = b := by ext1; exact he
  refine hb ▸ SSet.restricts_lift_of_baseChange hσX.1 f.hom hf p ?_
    (restricts_of_isDerivedStack hσX c) e'
  have sq := isPullback_fibreProduct (Prestack.Hom.points f) σ
  refine restricts_of_isDerivedStack (isDerivedStack_of_rlp (Q := Over.mk _)
    (Over.homMk sq.isoPullback.inv ?_) (MorphismProperty.rlp_of_isIso _ sq.isoPullback.inv) (h x)) c
  rw [← Prestack.Hom.points_proj f]
  exact (sq.isoPullback_inv_fst_assoc _).trans (pullback.condition_assoc _)

end FurtherNotions

end

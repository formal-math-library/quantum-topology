import Canon.LanglandsStatement.StackLine.Tensor
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.PullbackZeroValues
import Canon.Lemmas.InfinityCat.ConservativeHo
import Canon.Lemmas.LanglandsTheory.HalfTwist.TrivialisedSheaves
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.DisjointUnion

/-!
# The half-twisted crystal of the origin of the affine line

Square roots of a trivialised line are trivial étale locally.  So crystals on its gerbe of square
roots vanish where they do at the trivial roots.  On the gerbe of the trivial line over the affine
line there is a half-twisted crystal that vanishes where the coordinate is a unit and is the
structure crystal at the trivial roots where it is zero.

## Main results

* `LanglandsStatement.isZeroVertex_of_sqrtSection`: values of crystals on the gerbe that vanish;
* `LanglandsStatement.exists_halfTwisted_origin`: the half-twisted crystal of the origin.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack LanglandsTheory

/-- An object that a conservative functor takes to zero is zero. -/
theorem InfinityCat.IsConservative.isZeroVertex {C D : SSet.{u}} [Quasicategory D] {F : C ⟶ D}
    (hF : IsConservative F) (hC : IsStableCategory C)
    (h₀ : ∀ z, IsZeroVertex C z → IsZeroVertex D (F.app _ z)) {x : C _⦋0⦌}
    (hx : IsZeroVertex D (F.app _ x)) : IsZeroVertex C x := by
  have := hC.quasicategory
  have := hF.reflectsIsomorphisms_hoFunctor
  obtain ⟨z, hz⟩ := hC.exists_zero
  let f := (isZero_hoObj hz).to_ (hoObj x)
  have : IsIso ((hoFunctor.map F).toFunctor.map f) :=
    (isZero_hoObj (h₀ z hz)).isIso (isZero_hoObj hx) _
  have := isIso_of_reflects_iso f (hoFunctor.map F).toFunctor
  exact isZeroVertex_of_iso (asIso f) hz

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k]

/-- A crystal that a conservative pullback takes to zero is zero. -/
theorem isZeroVertex_of_isConservative {Z Y : ClassicalPrestack k}
    {q : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hq : IsConservative (dmodPullback q))
    {M : (QCoh Y.deRham : SSet.{u + 1}) _⦋0⦌} (hM : IsZeroVertex _ ((dmodPullback q).app _ M)) :
    IsZeroVertex _ M :=
  have := (SheafSuspensions.qcoh_stable_colimits Z.deRham).1.quasicategory
  hq.isZeroVertex (SheafSuspensions.qcoh_stable_colimits Y.deRham).1 (fun z hz =>
    (isZeroVertex_underlyingPullback_iff _ z).2 fun _ => (isZeroVertex_qcoh_iff _ z).1 hz _) hM

/-- **A crystal on the gerbe of square roots of a trivialised line** vanishes over a sub-prestack
if its values at the trivial roots there do. -/
theorem isZeroVertex_of_sqrtSection {Y : ClassicalPrestack k} {L : StackLine Y}
    (e : StackLine.Iso (StackLine.trivial Y) L) {P : ObjectProperty Y.obj}
    (hP : ∀ {a b : Y.obj}, (a ⟶ b) → P a → P b)
    {F : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hF : ∀ c : (dgPoints Y.deRham : SSet.{u + 1}) _⦋0⦌, P (classicalPointAt c) →
      IsZeroVertex _ ((underlyingEvaluation _ c).app _ ((dmodPullback (sqrtSection e)).app _ F)))
    {w : (dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    (hw : P (classicalPointAt w).point) :
    IsZeroVertex _ ((underlyingEvaluation _ w).app _ F) := by
  let Q : ObjectProperty (squareRootGerbe L).obj := fun R => P R.point
  have hQ {a b : (squareRootGerbe L).obj} (φ : a ⟶ b) (h : Q a) : Q b := hP φ.point h
  let G : (Y.restrictPoints P hP).toBasedCategory ⥤ᵇ
      ((squareRootGerbe L).restrictPoints Q hQ).toBasedCategory :=
    restrictPointsLift ((Y.restrictPointsι P hP).comp (sqrtSection e)) fun z => z.property
  have hG : IsConservative (dmodPullback G) := isConservative_dmodPullback_of_reached G
    fun R _ p => by
      obtain ⟨a, b, m, ⟨g⟩, hm, hp⟩ := LanglandsSpectral.exists_smooth_reach_hasTrivialisingRoot e
        (isUnit_iff_ne_zero.2 two_ne_zero) R.obj p
      obtain ⟨v⟩ := LanglandsSpectral.hasTrivialisingRoot_of_hom e g
        ⟨LanglandsSpectral.oneRoot e a⟩
      obtain ⟨f, -, -⟩ := exists_hom_sqrtSection e b v.1 v.2
      exact ⟨⟨b.point, hQ m R.property⟩, ⟨b, hQ m R.property⟩, Q.homMk m, ⟨Q.homMk f⟩, hm, hp⟩
  have h₀ : IsZeroVertex _ ((dmodPullback ((squareRootGerbe L).restrictPointsι Q hQ)).app _ F) := by
    refine isZeroVertex_of_isConservative hG ((isZeroVertex_underlyingPullback_iff _ _).2
      fun y => (isZeroVertex_evaluation_pullback_iff _ F _).2 ?_)
    exact (isZeroVertex_evaluation_pullback_iff _ F _).1
      (hF ((dgPointsMap (deRhamMap (Y.restrictPointsι P hP))).app _ y)
        (classicalPointAt (X := Y.restrictPoints P hP) y).property)
  obtain ⟨w', rfl⟩ := (range_dgPointsMap_restrictPointsι Q hQ).ge _
    ((vertex_mem_fullSubcomplex_iff (P := {x | Q (classicalPointAt x)}) w).2 hw)
  exact (isZeroVertex_underlyingPullback_iff _ _).1 h₀ w'

variable (k)

/-- The affine line: the algebras with an element. -/
abbrev affineLine : ClassicalPrestack k :=
  ClassicalPrestack.ofFunctor (forget (CommAlgCat.{u} k))

/-- The trivial line on it. -/
abbrev affineLineLine : StackLine (affineLine k) :=
  StackLine.trivial (affineLine k)

/-- The trivial square roots of the trivial line. -/
abbrev trivialRoots : (affineLine k).toBasedCategory ⥤ᵇ
    (squareRootGerbe (affineLineLine k)).toBasedCategory :=
  sqrtSection (StackLine.Iso.refl (affineLineLine k))

/-- **The half-twisted crystal of the origin** on the gerbe of square roots of the trivial line over
the affine line: it vanishes where the coordinate is a unit, and its values at the trivial roots are
those of the structure crystal where the coordinate is zero. -/
theorem exists_halfTwisted_origin :
    ∃ F ∈ (halfTwisted (affineLineLine k)).obj (op ⦋0⦌),
      (∀ w : (dgPoints (squareRootGerbe (affineLineLine k)).deRham : SSet.{u + 1}) _⦋0⦌,
        IsUnit (classicalPointAt w).point.2 →
          IsZeroVertex _ ((underlyingEvaluation _ w).app _ F)) ∧
      ∀ c : (dgPoints (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌,
        (classicalPointAt c).2 = (0 : (classicalPointAt c).1) →
          Nonempty (hoObj ((underlyingEvaluation _ c).app _
            ((dmodPullback (trivialRoots k)).app _ F)) ≅
              hoObj ((underlyingEvaluation _ c).app _ (structureSheaf _))) := by
  obtain ⟨M, -, hM⟩ := exists_localCohomology (W := affineLine k) (f := fun w => w.2)
    (fun φ => φ.2) (structureSheaf _)
  obtain ⟨F, r, hF, hr⟩ := exists_halfTwisted_sqrtSection (StackLine.Iso.refl (affineLineLine k)) M
  have := (SheafSuspensions.qcoh_stable_colimits (affineLine k).deRham).1.quasicategory
  let i (c : (dgPoints (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) :=
    (hoFunctor.map (underlyingEvaluation (affineLine k).deRham c)).toFunctor.mapIso
      (@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_homMk r).1 hr))
  refine ⟨F, hF, fun w hw => isZeroVertex_of_sqrtSection (StackLine.Iso.refl (affineLineLine k))
    (P := fun a => IsUnit a.2) (fun φ h => φ.2 ▸ h.map φ.1.hom) (fun c hc => ?_) hw, fun c hc => ?_⟩
  · have := quasicategory_underlying_modProj ((dgPoints.algebra (affineLine k).deRham).app _ c)
    exact isZeroVertex_of_iso (i c).symm ((hM c).1 hc)
  · obtain ⟨j⟩ := (hM c).2 (.inl hc)
    exact ⟨i c ≪≫ j⟩

end LanglandsStatement

end

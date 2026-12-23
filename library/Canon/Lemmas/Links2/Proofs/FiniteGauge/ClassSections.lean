/-
The state space of a closed manifold as the sections over the isomorphism classes of bundles, and as
the invariant sections: the version of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.FiniteGauge.Sections
import Canon.Published2.FiniteGauge.ClassSections

/-!
# The sections over the isomorphism classes of bundles

The lines of the principal bundles over a closed oriented manifold pass to a possibly degenerate
line bundle over the set of the isomorphism classes of bundles, whose sections are the same as the
invariant sections over all bundles. In the proofs this is the map
`Canon.FiniteGauge.stateSpaceEquivInvariantSections`, officially it is
`Published2.FiniteGauge.classSectionEquiv` for the line bundle of a cocycle of the group. The
fibres over the classes agree, the invariant sections agree, and so do the two maps.

## Main definitions

* `Published2.Links.FiniteGauge.classFibreEquiv`: the isomorphism of the fibres over a class.

## Main results

* `Published2.Links.FiniteGauge.classSectionEquiv_eq_iff`
-/

open BordismB CategoryTheory groupCohomology

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge Published2.FiniteGauge

variable {G : Type} [Group G] {d : ℕ} {Y : ClosedOrientedManifold d}
  {α : (Fin (d + 1) → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)

/-- An official bundle in the class that corresponds to `q` is a bundle of the class `q`. -/
private theorem isoClass_symm {q : Canon.FiniteGauge.IsoClasses G Y.carrier}
    {Q : PrincipalBundleB G Y.carrier}
    (h : Quotient.mk (isIsomorphicSetoid (PrincipalBundleB G Y.carrier)) Q = isoClassesEquiv q) :
    (principalBundle.symm Q).isoClass = q :=
  isoClassesEquiv.injective h

/-- **The fibres over the isomorphism classes agree**: the elements are the families of elements of
the lines of the bundles in a class that all isomorphisms carry to each other. -/
def classFibreEquiv (q : Canon.FiniteGauge.IsoClasses G Y.carrier) :
    (q.line Y.orientation.toOther fun g => Additive.ofMul (α g)).1 ≃ₗ[ℂ]
      classFibre (bundleLineFunctor α hα Y) (isoClassesEquiv q) where
  toFun u := ⟨fun Q => lineEquiv hα (principalBundle.symm Q.obj)
      ⟨u.1 ⟨principalBundle.symm Q.obj, isoClass_symm Q.property⟩,
        u.2.1 ⟨principalBundle.symm Q.obj, isoClass_symm Q.property⟩⟩, fun {Q Q'} f => by
    let φ : (principalBundle.symm Q.obj).Iso (principalBundle.symm Q'.obj) :=
      isoEquivHom.symm f.hom
    exact (lineEquiv_lineMap hα φ _).symm.trans (congrArg (lineEquiv hα _)
      (u.2.2 ⟨principalBundle.symm Q.obj, isoClass_symm Q.property⟩
        ⟨principalBundle.symm Q'.obj, isoClass_symm Q'.property⟩ φ))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun P => ((lineEquiv hα P.1).symm
      (v.1 ⟨official P.1, congrArg isoClassesEquiv P.2⟩)).1,
    fun P => ((lineEquiv hα P.1).symm (v.1 ⟨official P.1, congrArg isoClassesEquiv P.2⟩)).2,
    fun P Q φ => (lineEquiv hα Q.1).injective <| (lineEquiv_lineMap hα φ _).trans <| by
      refine (congrArg _ ((lineEquiv hα P.1).apply_symm_apply _)).trans
        (Eq.trans ?_ ((lineEquiv hα Q.1).apply_symm_apply _).symm)
      exact v.2 (j := ⟨official P.1, congrArg isoClassesEquiv P.2⟩)
        (j' := ⟨official Q.1, congrArg isoClassesEquiv Q.2⟩) (ObjectProperty.homMk (isoHom φ))⟩
  left_inv u := Subtype.ext (funext fun P => congrArg Subtype.val
    ((lineEquiv hα P.1).symm_apply_apply ⟨u.1 P, u.2.1 P⟩))
  right_inv v := Subtype.ext (funext fun Q =>
    (lineEquiv hα (principalBundle.symm Q.obj)).apply_symm_apply _)

/-- **The two ways from the sections over the isomorphism classes to the invariant sections agree.**
Let `s` be an element of the state space of the proofs, and `t` an official section over the
isomorphism classes. The invariant sections that they give correspond to each other exactly when the
values of `s` and `t` at every class do. -/
theorem classSectionEquiv_eq_iff [Finite G]
    (s : (Canon.FiniteGauge.twistedStateSpace Y.orientation.toOther
      fun g => Additive.ofMul (α g)).1) (t : ∀ c, classFibre (bundleLineFunctor α hα Y) c) :
    (∀ Q, (classSectionEquiv (bundleLineFunctor α hα Y) t).1 Q =
        invariantSectionEquiv hα Y (Canon.FiniteGauge.stateSpaceEquivInvariantSections _ _ s) Q) ↔
      ∀ q, t (isoClassesEquiv q) = classFibreEquiv hα q ⟨s.1 q, s.2 q trivial⟩ := by
  have h (Q : PrincipalBundleB G Y.carrier) :
      invariantSectionEquiv hα Y (Canon.FiniteGauge.stateSpaceEquivInvariantSections _ _ s) Q =
        (classFibreEquiv hα (principalBundle.symm Q).isoClass
          ⟨s.1 _, s.2 (principalBundle.symm Q).isoClass trivial⟩).1 ⟨Q, rfl⟩ := rfl
  simp only [h]
  constructor
  · intro ht q
    refine Subtype.ext (funext fun ⟨Q, hQ⟩ => ?_)
    obtain rfl := isoClass_symm hQ
    exact ht Q
  · intro ht Q
    exact congrArg (fun v => v.1 ⟨Q, rfl⟩) (ht (principalBundle.symm Q).isoClass)

end Published2.Links.FiniteGauge

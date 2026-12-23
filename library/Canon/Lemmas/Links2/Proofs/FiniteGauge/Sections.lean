/-
The invariant sections of the lines of the principal bundles: the version of the proofs and the
official one.
-/
import Canon.Lemmas.FiniteGauge.SectionSpace
import Canon.Lemmas.Links2.Proofs.FiniteGauge.IsoClasses
import Canon.Lemmas.Links2.Proofs.FiniteGauge.TwistedState

/-!
# The invariant sections of the lines of the principal bundles

For a circle-valued cocycle of degree `d + 1` of a discrete group, the principal bundles over a
closed oriented manifold of dimension `d` have hermitian lines.  The families of elements of the
lines that are invariant under all isomorphisms of bundles are the same in the proofs and
officially.  For a finite group they form a hermitian space, the state space of the manifold, and
the two inner products agree.

## Main definitions

* `Published2.Links.FiniteGauge.officialSection`: a family of elements of the lines of the proofs as
  a family of elements of the official lines.

## Main results

* `Published2.Links.FiniteGauge.isInvariantSection_officialSection_iff`: the invariant families
  agree.
* `Published2.Links.FiniteGauge.inner_invariantSectionEquiv`: the inner products of invariant
  sections agree.
-/

open BordismB CategoryTheory groupCohomology

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G : Type} [Group G] {d : ℕ} {Y : ClosedOrientedManifold d}
  {α : (Fin (d + 1) → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)

/-- A family of elements of the lines of all bundles of the proofs, as a family of elements of the
lines of all official bundles. -/
def officialSection
    (s : ∀ P : Canon.FiniteGauge.PrincipalBundle G Y.carrier,
      (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1)
    (Q : PrincipalBundleB G Y.carrier) : (bundleLineFunctor α hα Y).obj Q :=
  lineEquiv hα (principalBundle.symm Q) (s (principalBundle.symm Q))

/-- **The invariant sections agree**: a family of elements of the lines is invariant under all
isomorphisms of bundles in the proofs exactly when it is an invariant section of the official line
bundle over the groupoid of the bundles, for every discrete group. -/
theorem isInvariantSection_officialSection_iff
    (s : ∀ P : Canon.FiniteGauge.PrincipalBundle G Y.carrier,
      (P.transgressionLine Y.orientation.toOther fun g => Additive.ofMul (α g)).1) :
    IsInvariantSection (bundleLineFunctor α hα Y) (officialSection hα s) ↔
      (fun P => (s P).1) ∈ Canon.FiniteGauge.sectionsSubmodule Y.orientation.toOther
        (fun g => Additive.ofMul (α g)) := by
  constructor
  · intro h
    refine ⟨fun P => (s P).2, fun P Q φ => (lineEquiv hα Q).injective ?_⟩
    exact (lineEquiv_lineMap hα φ (s P)).trans (h (isoHom φ))
  · rintro ⟨h, hs⟩ Q Q' f
    let φ : (principalBundle.symm Q).Iso (principalBundle.symm Q') := isoEquivHom.symm f
    exact (lineEquiv_lineMap hα φ (s _)).symm.trans (congrArg (lineEquiv hα _) (hs _ _ φ))

/-- **The inner products agree**: the official inner product of invariant sections is that of the
proofs, the sum over the isomorphism classes of bundles of the inner products of the values,
weighted by the masses of the classes. -/
theorem inner_invariantSectionEquiv [Finite G]
    (s s' : (Canon.FiniteGauge.invariantSections Y.orientation.toOther
      fun g => Additive.ofMul (α g)).1) :
    inner ℂ (invariantSectionEquiv hα Y s) (invariantSectionEquiv hα Y s') =
      (Canon.FiniteGauge.invariantSections Y.orientation.toOther
        fun g => Additive.ofMul (α g)).2 s.1 s'.1 := by
  have := finite_isoClass_closedOrientedManifold (Γ := G) Y
  have : Finite (Canon.FiniteGauge.IsoClasses G Y.carrier) := .of_equiv _ isoClassesEquiv.symm
  let r : Quotient (isIsomorphicSetoid (PrincipalBundleB G Y.carrier)) →
      PrincipalBundleB G Y.carrier := fun c => official (Quot.out (isoClassesEquiv.symm c))
  have hr : ∀ c, Quotient.mk (isIsomorphicSetoid (PrincipalBundleB G Y.carrier)) (r c) = c :=
    fun c => (congrArg isoClassesEquiv (Quot.out_eq (isoClassesEquiv.symm c))).trans
      (isoClassesEquiv.apply_symm_apply c)
  rw [Canon.FiniteGauge.invariantSections_form_apply,
    invariantSectionSpace.inner_eq_finsum_of_forall_mk_eq _ _ r hr,
    ← finsum_comp_equiv isoClassesEquiv]
  refine finsum_congr fun q => ?_
  have hq : r (isoClassesEquiv q) = official (Quot.out q) :=
    congrArg (fun q => official (Quot.out q)) (isoClassesEquiv.symm_apply_apply q)
  have hm : q.mass = (Nat.card (Aut (official (Quot.out q))) : ℚ)⁻¹ := by
    rw [← isoClassMeasure_isoClassesEquiv, ← one_div]
    exact congrArg isoClassMeasure (congrArg isoClassesEquiv (Quot.out_eq q)).symm
  rw [hq, hm]
  push_cast
  exact congrArg _ (inner_lineEquiv hα _ _)

end Published2.Links.FiniteGauge

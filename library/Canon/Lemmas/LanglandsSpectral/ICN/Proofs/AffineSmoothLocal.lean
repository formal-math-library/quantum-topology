import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.AffineDescent.EffectiveDescent
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocallyAffine
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothCoverDescent

/-!
# Affine smooth maps of derived stacks are recognised on the base change to a cover

Over a field of characteristic zero a left fibration of derived stacks is affine with smooth base
changes as soon as, after an étale covering, every point of the target lifts to a left fibration
over the target along which the base change of the map is affine with smooth base changes.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.1.

## Main results

* `LanglandsSpectral.isAffineMorphismWith_isSmooth_of_covering`: the criterion.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
open Prestack (isSmooth_δ_one)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- **Affine maps with smooth base changes are recognised on a cover of the target**: each point
of the target has an étale covering over whose end it lifts to a left fibration along which the
base change is affine with smooth base changes. -/
theorem isAffineMorphismWith_isSmooth_of_covering {V W : Over (animatedAlgebras k)} (f : V ⟶ W)
    (hf : leftFibrations f.left) (hV : IsDerivedStack V) (hW : IsDerivedStack W)
    (hloc : ∀ y : W.left _⦋0⦌, ∃ (y' : W.left _⦋0⦌) (e : SSet.Edge y y'),
      W.hom.app _ e.edge ∈ etaleCoverings k ∧ ∃ (T : SSet.{u + 1}) (π : T ⟶ W.left),
        leftFibrations π ∧ (∃ t : T _⦋0⦌, π.app _ t = y') ∧
          IsAffineMorphismWith (π ≫ W.hom) {e | animatedAlgebras.IsSmooth e}
            (pullback.fst π f.left)) :
    IsAffineMorphismWith W.hom {e | animatedAlgebras.IsSmooth e} f.left := by
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := hW.1.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  have hsq : ∀ {T : SSet.{u + 1}} (π : T ⟶ W.left),
      IsPullback (pullback.snd π f.left) (pullback.fst π f.left) f.left π := fun π =>
    (IsPullback.of_hasPullback π f.left).flip
  have hfa : IsAffineMorphism f.left := by
    refine isAffineMorphism_of_locally hT
      (fun p r => AffineDescent.exists_isStronglyInitial_of_etale hT p r) hW f.left hf
      (by rwa [Over.w f]) fun y => ?_
    obtain ⟨y', e, he, T, π, hπ, ⟨t, rfl⟩, ha⟩ := hloc y
    have : Quasicategory T := quasicategory_of_leftFibrations hπ
    have haff : IsAffineMorphism (pullback.fst π f.left) := by
      first
        | exact ha.isAffineMorphism
        | exact fun y => (ha.exists_initial y).imp fun _ h => h.1
        | exact ⟨fun y => (ha.exists_initial y).imp fun _ h => h.1⟩
        | refine isAffineMorphism_iff_forall_underObjects.2 fun a => ?_
          have : Quasicategory (pullback π f.left) :=
            quasicategory_of_leftFibrations
              (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π f.left hf)
          obtain ⟨s, hs, hst⟩ := exists_slice_vertex a
          obtain ⟨v, _, hv, _⟩ := ha.exists_edge_pullback isSmooth_δ_one
            animatedAlgebras.isSmooth_of_isInvertibleEdge
            (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ hW.1)
            (altSlice.leftFibrations_forget _) hs
          rw [← hst]
          exact (exists_isStronglyInitial_pullback_iff
            (altSlice.leftFibrations_forget _) hs _).1 ⟨v, hv⟩
    exact ⟨π.app _ t, e, he,
      (exists_isStronglyInitial_underObjects_iff_of_isPullback (hsq π) hπ t).1
        (isAffineMorphism_iff_forall_underObjects.1 haff t)⟩
  refine isAffineMorphismWith_of_locally_smooth hT hW.1 hf hfa fun y => ?_
  obtain ⟨y', e, he, T, π, hπ, ⟨t, rfl⟩, ha⟩ := hloc y
  have hπW : leftFibrations (π ≫ W.hom) :=
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hπ hW.1
  have : Quasicategory T := quasicategory_of_leftFibrations hπ
  have : Quasicategory (pullback π f.left) :=
    quasicategory_of_leftFibrations
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u + 1}.rlp) π f.left hf)
  let τ := altSlice.forget (SSet.const t : Δ[0] ⟶ T)
  have hτ : leftFibrations τ := altSlice.leftFibrations_forget _
  obtain ⟨s, hs, hst⟩ := exists_slice_vertex t
  obtain ⟨v, i, hv, hi⟩ := ha.exists_edge_pullback isSmooth_δ_one
    animatedAlgebras.isSmooth_of_isInvertibleEdge hπW hτ hs
  let n := (pullbackRightPullbackFstIso π f.left τ).hom
  have hn : (pullback.fst τ (pullback.fst π f.left)).app _ v =
      (pullback.fst (τ ≫ π) f.left).app _ (n.app _ v) := by
    rw [show (pullback.fst (τ ≫ π) f.left).app _ (n.app _ v) =
      (n ≫ pullback.fst (τ ≫ π) f.left).app _ v from rfl, pullbackRightPullbackFstIso_hom_fst]
  exact ⟨π.app _ t, e, he, _, τ ≫ π, s,
    MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _ hτ hπ, hs,
    congrArg (π.app _) hst, n.app _ v, i.ofEq rfl hn,
    (isStronglyInitial_app_iff_of_isIso n _).2 hv, hi⟩

end LanglandsSpectral

end

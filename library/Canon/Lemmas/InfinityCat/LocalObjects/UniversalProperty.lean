import Canon.Lemmas.InfinityCat.LocalObjects.CompactEnds
import Canon.Lemmas.InfinityCat.LocalObjects.LocalRestriction
import Canon.Lemmas.InfinityCat.LocalObjects.Ulift
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable

/-!
# The universal property of the localisation at a small set of edges

Let `S` be a small set of edges of a presentable quasicategory `C` and `L` a left adjoint of the
inclusion of the `S`-local objects.  In every larger universe, composition with `L` identifies
the functors out of the local objects that preserve small colimits with those out of `C` that
also invert `S` (Lurie, *Higher topos theory*, Proposition 5.5.4.20).

## Main results

* `InfinityCat.preservesSmallColimits_uliftMap`: the property in a larger universe.
* `InfinityCat.isInvertibleEdge_app_unit`: cocontinuous inverting functors invert the unit.
* `InfinityCat.exists_isEquivalence_uliftRestriction_localSubcategory`: the universal property.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- Preservation of small colimits passes to larger universes. -/
theorem preservesSmallColimits_uliftMap [UnivLE.{w, u}] {D : SSet.{u}} [Quasicategory D]
    {F : C ⟶ D} (hF : PreservesSmallColimits.{w} F) :
    PreservesSmallColimits.{w} (uliftFunctor.{v}.map F) := by
  intro A hA p' c' hc'
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_iso_ulift_of_small.{w} A
  obtain ⟨p, hp⟩ := Ulift.fullyFaithful.{v}.map_surjective (e.hom ≫ p')
  obtain ⟨c, hc, hx⟩ := exists_cocone_of_ulift e hp.symm c'
  exact (mapsToColimit_ulift_iff hc hx F).2
    (hF K hK p c ((isColimitCocone_sset_ulift_iff hc hx).1 hc'))

variable {S : Set (C _⦋1⦌)} {L : C ⟶ (localSubcategory S : SSet.{u})} {η : C ⊗ Δ[1] ⟶ C}

/-- A functor out of a larger copy of `C` that preserves small colimits and inverts `S` inverts
the unit at every object. -/
theorem isInvertibleEdge_app_unit [UnivLE.{w, u}] (hC : IsPresentable.{w} C) [Small.{w} S]
    (hη : IsUnitTransformation L (localSubcategory S).ι η) {E : SSet.{max u v}} [Quasicategory E]
    {F : uliftFunctor.{v}.obj C ⟶ E} (hF : PreservesSmallColimits.{w} F)
    (hS : ∀ s ∈ S, E.IsInvertibleEdge (F.app _ (ULift.up s))) (x : C _⦋0⦌) :
    E.IsInvertibleEdge (F.app _ (ULift.up (SSet.yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ η)))) := by
  let X := uliftFunctor.{v}.obj C
  let S' : Set (X _⦋1⦌) := ULift.down ⁻¹' S
  have hX : IsPresentable.{w} X := isPresentable_ulift_iff.2 hC
  have : Small.{w} S' := small_of_injective (β := S) (f := fun s => ⟨s.1.down, s.2⟩)
    fun s t h => Subtype.ext (ULift.ext _ _ (congrArg Subtype.val h))
  obtain ⟨κ, hκ, hκS⟩ := hX.exists_cardinal_compactEnds S'
  let P : Set (C _⦋0⦌) := {Z | IsLocalObject S Z}
  obtain ⟨e, he, hu⟩ := hη.2.2 x
  have hdP : IsLocalObject S ((localSubcategory S).ι.app _ (L.app _ x)) :=
    (vertex_mem_fullSubcomplex_iff (P := P) _).1 (L.app _ x).2
  have hf : IsReflectionEdge {Z | IsLocalObject S' Z} (SSet.Ulift.edgeUp.{v} e) := fun z hz =>
    (IsUniversalArrow.isReflectionEdge (P := P) hu).edgeUp z
      ((isLocalObject_ulift_iff S z.down).1 hz)
  rw [← he]
  exact isInvertibleEdge_app_reflectionEdge hκ hX.1 (hasSmallFillers_of_locallySmall hX.2.1) hκS
    hF (fun s hs => hS s.down hs) hf ((isLocalObject_ulift_iff S _).2 hdP)

/-- **The universal property of the localisation.**  In every larger universe, composition with a
left adjoint of the inclusion of the local objects identifies the functors out of the local
objects that preserve small colimits with those out of `C` that also invert `S`. -/
theorem exists_isEquivalence_uliftRestriction_localSubcategory [UnivLE.{w, u}]
    (hC : IsPresentable.{w} C) [Small.{w} S]
    (hL : IsLeftAdjoint L (localSubcategory S).ι) (E : SSet.{max u v}) [Quasicategory E] :
    ∃ h : Subcomplex.range
        ((cocontinuousFunctors.{w} (uliftFunctor.{v}.obj (localSubcategory S : SSet.{u})) E).ι ≫
          (pre (uliftFunctor.{v}.map L)).app E) ≤
        cocontinuousInvertingFunctors.{w} (ULift.down ⁻¹' S) E,
      IsEquivalence (Subcomplex.lift _ h) := by
  let P : Set (C _⦋0⦌) := {Z | IsLocalObject S Z}
  have : Quasicategory (localSubcategory S : SSet.{u}) := quasicategory_fullSubcomplex P
  obtain ⟨η, hη⟩ := id hL
  let i := (localSubcategory S).ι
  have hiL : AreNaturallyEquivalent (i ≫ L) (𝟙 _) :=
    (areNaturallyEquivalent_ι_comp (P := P) hL).symm
  refine exists_isEquivalence_restriction_of_reflection (η := uliftCylinder.{v} η)
    (i := uliftFunctor.{v}.map i) ?_ ?_ ?_ (hasSmallColimits_ulift_iff.2 hC.1)
    (preservesSmallColimits_uliftMap (preservesSmallColimits_reflector (P := P) hL)) _ ?_ ?_
  · rw [ι₀_uliftCylinder, hη.1, CategoryTheory.Functor.map_id]
  · rw [ι₁_uliftCylinder, hη.2.1, CategoryTheory.Functor.map_comp]
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact SSet.Ulift.areNaturallyEquivalent_map.{v} hiL
  · intro s hs
    obtain ⟨I⟩ := hL.isInvertibleEdge_app_of_mem hs
    exact (SSet.Ulift.isInvertibleEdge_edgeUp.{v}
      (⟨_, _, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩ :
        IsInvertibleEdge (Edge.mk (L.app _ s.down) rfl rfl))).nonempty_invStruct.map
      fun J => J.ofEq rfl
  · intro F hF hS x
    exact isInvertibleEdge_app_unit hC hη hF (fun s hs => hS ⟨s⟩ hs) x.down

end InfinityCat

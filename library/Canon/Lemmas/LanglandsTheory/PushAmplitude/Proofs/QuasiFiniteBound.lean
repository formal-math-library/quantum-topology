import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.AssemblySteps
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FiniteFibre
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
# Pushing crystals supported on a piece quasi-finite over the target

A quasi-finite piece of the source of a proper map meets every geometric fibre in finitely many
closed points, so crystals without values outside it keep their bound under the push.

## Main results

* `LanglandsTheory.finite_preimage_range_of_locallyQuasiFinite`: the points in a geometric fibre;
* `LanglandsTheory.pushBound_of_locallyQuasiFinite`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite AlgebraicGeometry InfinityCat
  InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

/-- Over a field-valued point, a piece quasi-finite over the target of a separated map has
finitely many points in the fibre, each of them closed. -/
theorem finite_preimage_range_of_locallyQuasiFinite {U X Y : Scheme.{u}} (i : U ⟶ X) (f : X ⟶ Y)
    [IsSeparated f] [QuasiCompact (i ≫ f)] [LocallyQuasiFinite (i ≫ f)] (K : Type u) [Field K]
    (y : Spec (CommRingCat.of K) ⟶ Y) :
    (pullback.fst f y ⁻¹' Set.range i).Finite ∧
      ∀ z ∈ pullback.fst f y ⁻¹' Set.range i, IsClosed {z} := by
  let g := pullback.snd i (pullback.fst f y)
  have hg : (pullbackRightPullbackFstIso f y i).hom ≫ pullback.snd (i ≫ f) y =
      g ≫ pullback.snd f y := pullbackRightPullbackFstIso_hom_snd ..
  have : QuasiCompact (g ≫ pullback.snd f y) := hg ▸ inferInstance
  have : LocallyQuasiFinite (g ≫ pullback.snd f y) := hg ▸ inferInstance
  have : IsFinite (g ≫ pullback.snd f y) := .of_locallyQuasiFinite _
  have : IsArtinianScheme ↑(pullback i (pullback.fst f y)) :=
    { toIsLocallyArtinian := .of_locallyQuasiFinite (g ≫ pullback.snd f y)
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (g ≫ pullback.snd f y) }
  have : IsProper g := .of_comp g (pullback.snd f y)
  rw [← Scheme.Pullback.range_snd]
  refine ⟨Set.finite_range g, ?_⟩
  rintro _ ⟨w, rfl⟩
  simpa using g.isClosedMap _ (isClosed_discrete {w})

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushing from a quasi-finite piece**: a crystal bounded at field points and without values
outside a piece quasi-finite over the target pushes along a proper map to a crystal bounded in the
same degree. -/
theorem pushBound_of_locallyQuasiFinite {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    [IsProper f.left] (hY : IsSeparatedFiniteType Y) {U : Scheme.{u}} (i : U ⟶ X.left)
    [IsImmersion i] [QuasiCompact i] [LocallyQuasiFinite (i ≫ f.left)] (m : ℤ) :
    pushBound f (Set.range i) m m := by
  obtain ⟨-, hft, -⟩ := IsSeparatedFiniteType.of_isProper f hY
  intro C hC hCm N η hη
  obtain ⟨F, rfl⟩ : ∃ F : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌,
      (SSet.hoObj F : SSet.hoFunctor.obj (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1})) = C :=
    SSet.Truncated.HomotopyCategory.mk_surjective C
  refine fieldBound_push_of_finite_fibres f (isUniversallyLeftAdjointable_schemeDeRham_of_isProper
    f hY) i.isLocallyClosed_range
    (fun K _ _ y => finite_preimage_range_of_locallyQuasiFinite i f.left K y)
    (fun R p hp hR hU n a => ?_) hCm hη
  have h := (vanishesOff_hoObj_iff F).1 hC R p hp hR hU n
  exact h a

end LanglandsTheory

end

import Canon.Bridge.Proofs.DerivedGeometry.Laft.TruncatedColimit
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DenseTransport
import Canon.Lemmas.LanglandsSpectral.ICN.PartLaft

/-!
# Prestacks with finitary points

A prestack preserves filtered colimits of `n`-truncated algebras when each of its points is
finitary: over such a colimit with value the algebra of the point, the paths that end at the point
are eventually trivial.

## Main results

* `FurtherNotions.LocallyFiniteScheme.preservesFilteredColimitsOfTruncated_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual
open DerivedGeometry DerivedGeometry.animatedAlgebras

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {k : Type u} [CommRing k]

/-- A point of a left fibration over the animated algebras is *finitary* for `n`-truncated
algebras if, for every filtered colimit of these that is its algebra, the paths ending at it are
eventually trivial. -/
def IsFinitaryAt (n : ℕ) {Y : SSet.{u + 1}} (p : Y ⟶ animatedAlgebras k) (y : Y _⦋0⦌) : Prop :=
  ∀ (J : Type u) [SmallCategory J] [IsFiltered J]
    (h : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ animatedAlgebras k),
    (∀ v, IsTruncated n ((ι₀ ≫ h).app _ v)) → InfinityCat.IsColimitCocone h (p.app _ y) →
      EventuallyTrivial (conePointsBase p h y) (𝟙 (nerve (AsSmall.{u + 1} J)))

/-- **A prestack preserves filtered colimits of `n`-truncated algebras when its points are
finitary.** -/
theorem preservesFilteredColimitsOfTruncated_iff {n : ℕ} {Y : Prestack k} :
    Prestack.PreservesFilteredColimitsOfTruncated n Y ↔ ∀ y, IsFinitaryAt n Y.proj y := by
  have hK : ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (A : SSet.{u + 1}) [A.Finite]
      (s : A ⟶ nerve (AsSmall.{u + 1} J)), ∃ (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)
        (H : A ⊗ Δ[1] ⟶ nerve (AsSmall.{u + 1} J)), ι₀ ≫ H = s ∧ ι₁ ≫ H = const v :=
    fun J _ _ A _ s => by
    have := IsFiltered.of_equivalence (AsSmall.equiv.{u, u, u + 1} (C := J))
    exact exists_homotopy_const_nerve_of_isFiltered A s
  have := animatedAlgebras.quasicategory k
  refine ⟨fun hY y J _ _ h hn hh => ?_, fun hY J _ _ h x hh => ?_⟩
  · have hy : IsTruncated n (Y.proj.app _ y) := isTruncated_of_isColimitCocone n hh hn
    let g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ (truncated (k := k) n : SSet.{u + 1}) :=
      SSet.Subcomplex.lift h (InfinityCat.range_le_fullSubcomplex _ fun ⟨v, i⟩ => by
        obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective i
        fin_cases i
        · exact hn v
        · change IsTruncated n ((ι₁ ≫ h).app _ v)
          rw [hh.1]
          exact (congrArg (IsTruncated n) (SSet.const_app_vertex _ v)).mpr hy)
    have hg : g ≫ (truncated n).ι = h := SSet.Subcomplex.lift_ι _ _
    have hg' : InfinityCat.IsColimitCocone g
        ⟨Y.proj.app _ y, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩ :=
      InfinityCat.IsColimitCocone.of_fullInclusion
        (SSet.isFullInclusion_infinityCat_fullSubcomplex _) (by rwa [hg])
    have hw := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (hY J g _ hg')
    rw [hg] at hw
    exact eventuallyTrivial_conePointsBase Y.property (hK J)
      (Prestack.isWeakEquivalence_fst_of_pointsAtStart Y h rfl hw) y hh.1
  · have hh' := isColimitCocone_comp_truncated_ι hh
    refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
      ((Prestack.isWeakEquivalence_fst_iff_pointsAtStart _ _ rfl).1 ?_)
    refine isWeakEquivalence_start_of_eventuallyTrivial Y.property hh'.1 (hK J) fun y hy => ?_
    refine hY y J _ (fun v => ?_) (by rwa [hy])
    exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ((ι₀ ≫ h).app _ v).2

end FurtherNotions.LocallyFiniteScheme

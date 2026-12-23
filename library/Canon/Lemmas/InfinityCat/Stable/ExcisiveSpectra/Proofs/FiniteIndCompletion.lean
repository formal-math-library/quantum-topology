import Canon.Bridge.Proofs.InfinityCat.Dualisable.RightExactRestriction
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SmallFillers
import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.ConservativeRestriction
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.PointedCompact
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.SphereDetection
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Stable
import Canon.Lemmas.FurtherTheorems.IntegralTransforms.FullInclusions
import Canon.Lemmas.FurtherNotions.Proofs.PerfectStack.CompactObjects

/-!
# Pointed spaces are the Ind-completion of pointed finite spaces

Pointed finite spaces are compact, closed under finite colimits, and detect equivalences of pointed
spaces.  So the pointed spaces are their Ind-completion, and a functor that preserves small colimits
on pointed spaces is the same as a right exact functor on pointed finite spaces.  Such a functor is
determined by its value at the pointed sphere of dimension zero.

See more: Lurie, *Higher algebra*, Notation 1.4.2.5 and Proposition 1.4.2.24.

## Main results

* `InfinityFoundations.isRightExact_pointedFiniteInclusion`
* `InfinityFoundations.isIndCompletion_pointedFiniteInclusion`
* `InfinityFoundations.isEquivalence_evalAt_rightExactFunctors`: evaluation at the sphere.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet
open scoped Cardinal

noncomputable section

namespace InfinityFoundations

open InfinityCat

/-- The inclusion of pointed finite spaces in pointed spaces preserves finite colimits. -/
theorem isRightExact_pointedFiniteInclusion : SSet.IsRightExact pointedFiniteInclusion.{w} := by
  have : Quasicategory (spaces.{w} : SSet.{w + 1}) := quasicategory_of_iso SpacesNerve.iso
  have := quasicategory_pointedFiniteSpaces.{w}
  have : Quasicategory (pointedSpaces.{w} : SSet.{w + 1}) := fullSubcomplex_isQuasicategory _
  have e := squareSpanIsoPushout.{w + 1} ≪≫ squareSpanIsoHorn
  refine isRightExact_of_pushouts (isStronglyInitial_of_isHomInitial isZeroVertex_pointedPoint.1)
    (isStronglyInitial_of_isHomInitial isZeroVertex_pointedFiniteInclusion_pointedPoint.1)
    (hasColimitsOfShape_of_iso_shape e ComplementaryLemmas.hasColimitsOfShape_pointedFiniteSpaces)
    (preservesColimitsOfShape_of_iso_shape e fun h x hh => ?_)
  exact isColimitCocone_of_comp_fullSubcomplex_ι (C := (ihom Δ[1]).obj spaces.{w})
    (P := {f | IsHomTerminal _ ((homOfVertex f).app _ (stdSimplex.obj₀Equiv.symm 0))})
    (h ≫ pointedFiniteInclusion)
    (pointedFiniteInclusion.app _ x) (preservesColimitsOfShape_fullSubcomplex_ι
      (hasColimitsOfShape_functors ComplementaryLemmas.hasColimitsOfShape_spaces)
      (fun _ _ => ComplementaryLemmas.mem_pointedFiniteArrows_of_isColimitCocone) h x hh)

variable {T : (pointedFiniteSpaces.{w} : SSet.{w + 1}) _⦋0⦌}

/-- Pointed finite spaces are compact among pointed spaces. -/
theorem isCardinalCompact_pointedFiniteInclusion
    (T : (pointedFiniteSpaces.{w} : SSet.{w + 1}) _⦋0⦌) :
    SSet.IsCardinalCompact.{w} ℵ₀ (pointedFiniteInclusion.app _ T) :=
  isCardinalCompact_pointed ((vertex_mem_fullSubcomplex_iff
    (P := ComplementaryLemmas.pointedFiniteArrows) T.1).1 T.2).2

/-- Pointed spaces are compactly generated. -/
theorem isCompactlyGenerated_pointedSpaces
    (hT : IsPointedSphere 0 (pointedFiniteInclusion.app _ T)) :
    InfinityCat.IsCompactlyGenerated.{w} (pointedSpaces.{w} : SSet.{w + 1}) := by
  obtain ⟨hq, hP⟩ := exists_isPresentable_pointed.{w}
  obtain ⟨i, -⟩ := exists_iso_pointedSpaces.{w}
  have : Quasicategory (pointedSpaces.{w} : SSet.{w + 1}) := quasicategory_of_iso i
  have h := (isEquivalence_of_isIso i.hom).isPresentable_iff.1 hP
  exact isCompactlyGenerated_of_detecting h.1 h.2.1 {_}
    (by rintro _ rfl; exact isCardinalCompact_pointedFiniteInclusion T)
    (detectsInvertible_of_isPointedSphere hT)

/-- **Pointed spaces are the Ind-completion of pointed finite spaces**, which are equivalent to a
small quasicategory. -/
theorem isIndCompletion_pointedFiniteInclusion
    (hT : IsPointedSphere 0 (pointedFiniteInclusion.app _ T)) :
    IsIndCompletion.{w} pointedFiniteInclusion.{w} ∧
      ∃ (A : SSet.{w + 1}) (_ : ∀ n, Small.{w} (A.obj n))
        (φ : A ⟶ (pointedFiniteSpaces.{w} : SSet.{w + 1})), IsEquivalence φ := by
  have hK := isCompactlyGenerated_pointedSpaces hT
  have := hK.1
  have := quasicategory_pointedFiniteSpaces.{w}
  obtain ⟨θ, hθ⟩ := FurtherTheorems.IntegralTransforms.exists_iso_fullSubcomplex
    isFullInclusion_pointedFiniteInclusion.{w} (P := Set.range (pointedFiniteInclusion.app _))
    fun x => Iff.rfl
  obtain ⟨A, hA, φ, hφ⟩ := FurtherNotions.PerfectStack.exists_small_model_of_isCardinalCompact hK
    (P := Set.range (pointedFiniteInclusion.app _)) (by
      rintro _ ⟨x, rfl⟩
      exact isCardinalCompact_pointedFiniteInclusion x)
  have hψ : IsEquivalence (φ ≫ θ.inv) :=
    have := hφ.2.1
    hφ.comp (isEquivalence_of_isIso θ.inv)
  refine ⟨?_, A, hA, _, hψ⟩
  let S := insert T (Set.range ((φ ≫ θ.inv).app (op ⦋0⦌)))
  have : Small.{w} S :=
    have := hA (op ⦋0⦌)
    have := small_range.{w} ((φ ≫ θ.inv).app (op ⦋0⦌))
    small_insert _ _
  have hfin : ∀ N : SSet.{w + 1}, HasCardinalLT (Σ n, N.nonDegenerate n) (ℵ₀ : Cardinal.{w}) →
      N.Finite := fun N hN =>
    have := (hasCardinalLT_aleph0_iff _).1 hN
    ⟨Finite.of_surjective (fun p : Σ n, N.nonDegenerate n => SSet.N.mk p.2.1 p.2.2)
      fun x => ⟨⟨x.dim, x.simplex, x.nonDegenerate⟩, rfl⟩⟩
  refine isIndCompletion_of_detecting
    (fun K hK' => hasColimitsOfShape_of_isCocomplete hK.2.1 hK')
    (hasSmallFillers_of_locallySmall hK.2.2.1)
    (FurtherTheorems.IntegralTransforms.isFullyFaithful_of_isFullInclusion
      isFullInclusion_pointedFiniteInclusion)
    isCardinalCompact_pointedFiniteInclusion S (fun a => ?_)
    (fun N hN => have := hfin N hN
      hasColimitsOfShape_of_hasFiniteColimits hasFiniteColimits_pointedFiniteSpaces N)
    (fun N hN => have := hfin N hN
      fun h x hh => (isRightExact_iff_isColimitCocone _).1 isRightExact_pointedFiniteInclusion
        N h x hh)
    fun a b e he => detectsInvertible_of_isPointedSphere hT e (by
      rintro _ rfl
      exact he _ ⟨T, Or.inl rfl, rfl⟩)
  obtain ⟨c, ⟨i⟩⟩ := hψ.exists_vertexIso_app a
  exact ⟨_, Or.inr ⟨c, rfl⟩, nonempty_hoIso_map pointedFiniteInclusion ⟨i.symm⟩⟩

variable {D : SSet.{w + 1}} [Quasicategory D]

/-- **Functors that preserve small colimits on pointed spaces** are the right exact functors on
pointed finite spaces. -/
theorem exists_isEquivalence_restriction_pointedFiniteInclusion
    (hT : IsPointedSphere 0 (pointedFiniteInclusion.app _ T))
    (hD : InfinityCat.IsPresentable.{w} D) :
    ∃ R : (cocontinuousFunctors.{w} (pointedSpaces.{w} : SSet.{w + 1}) D : SSet.{w + 1}) ⟶
        (rightExactFunctors (pointedFiniteSpaces.{w} : SSet.{w + 1}) D : SSet.{w + 1}),
      R ≫ (rightExactFunctors _ D).ι =
        (cocontinuousFunctors.{w} _ D).ι ≫ (pre pointedFiniteInclusion).app D ∧
        IsEquivalence R := by
  obtain ⟨hI, A, hA, φ, hφ⟩ := isIndCompletion_pointedFiniteInclusion hT
  have hK := isCompactlyGenerated_pointedSpaces hT
  have := hK.1
  have := hφ.1
  have := quasicategory_pointedFiniteSpaces.{w}
  have hr := isRightExact_pointedFiniteInclusion.{w}
  obtain ⟨-, -, ψ, h₁, h₂⟩ := id hφ
  have hψ : IsEquivalence ψ := ⟨inferInstance, inferInstance, φ, h₂.symm, h₁.symm⟩
  have hAf : SSet.HasFiniteColimits A := fun N _ p => by
    obtain ⟨h, x, hp, hh⟩ := hψ.hasColimitsOfShape
      (hasColimitsOfShape_of_hasFiniteColimits hasFiniteColimits_pointedFiniteSpaces N) p
    obtain ⟨c, hc, rfl⟩ := exists_coconeCylinder_eq h x hp hh.1
    exact ⟨c, IsColimitCocone.sset (hc.symm ▸ hh)⟩
  obtain ⟨R₀, hR₀, hR₀e⟩ : ∃ R₀ : (cocontinuousFunctors.{w} (pointedSpaces.{w} : SSet.{w + 1}) D :
      SSet.{w + 1}) ⟶ (rightExactFunctors A D : SSet.{w + 1}),
      R₀ ≫ (rightExactFunctors A D).ι = (cocontinuousFunctors.{w} _ D).ι ≫
        (pre (φ ≫ pointedFiniteInclusion)).app D ∧ IsEquivalence R₀ :=
    (hI.equivalence_comp hφ).exists_isEquivalence_rightExact hAf
      (isRightExact_comp hφ.isRightExact hr) (hI.hasSmallFillers hφ) hD
  obtain ⟨R, hR⟩ : ∃ R : (cocontinuousFunctors.{w} (pointedSpaces.{w} : SSet.{w + 1}) D : SSet) ⟶
      (rightExactFunctors (pointedFiniteSpaces.{w} : SSet.{w + 1}) D : SSet.{w + 1}),
      R ≫ (rightExactFunctors _ D).ι =
        (cocontinuousFunctors.{w} _ D).ι ≫ (pre pointedFiniteInclusion).app D :=
    exists_lift_fullSubcomplex _ fun G hG => by
      change SSet.IsRightExact _
      rw [homOfVertex_pre_app_vertex]
      exact isRightExact_comp hr fun K _ p c hc => hG K (fun _ => inferInstance) p c hc
  refine ⟨R, hR, (isEquivalence_rightExactPrecomp (E := D) hφ).of_comp_right ?_⟩
  have e : R ≫ rightExactPrecomp φ hφ.isRightExact = R₀ :=
    (cancel_mono (rightExactFunctors A D).ι).1 <| by
      rw [Category.assoc, rightExactPrecomp_ι, reassoc_of% hR, hR₀, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map]
  exact e ▸ hR₀e

/-- **Right exact functors on pointed finite spaces** are determined by their value at the pointed
sphere of dimension zero. -/
theorem isEquivalence_evalAt_rightExactFunctors
    (hT : IsPointedSphere 0 (pointedFiniteInclusion.app _ T))
    (hD : InfinityCat.IsPresentable.{w} D) (hz : ∃ z, IsZeroVertex D z) :
    IsEquivalence ((rightExactFunctors (pointedFiniteSpaces.{w} : SSet.{w + 1}) D).ι ≫
      SSet.evalAt D T) := by
  obtain ⟨R, hR, hRe⟩ := exists_isEquivalence_restriction_pointedFiniteInclusion hT hD
  refine hRe.of_comp_left ?_
  rw [reassoc_of% hR, pre_comp_evalAt]
  exact isEquivalence_evalAt_of_isPointedSphere hT hD.1 hz

end InfinityFoundations

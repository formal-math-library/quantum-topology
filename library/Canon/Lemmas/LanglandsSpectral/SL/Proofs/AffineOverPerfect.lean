import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransform.SliceDetection
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.PerfectEquivalences

/-!
# Sheaves on a prestack affine over a perfect stack

Pushforward along a map that is affine and a left fibration on dg points preserves small colimits
and is conservative.  So over a perfect Artin stack the pullbacks of dualisable generators
generate the source, whose compact sheaves are then the dualisable ones (Ben-Zvi, Francis and
Nadler, Proposition 3.21).

## Main results

* `LanglandsSpectral.qcoh_perfect_of_isAffineMorphism`: the criterion.
* `LanglandsSpectral.qcoh_perfect_of_isAffineMorphism_pathReplacement`: for any map with affine
  path replacement.
* `LanglandsSpectral.isPerfectArtinStack_of_isStronglyInitial`: a prestack with a strongly
  initial dg point is a perfect Artin stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack
open scoped Cardinal

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- **A prestack affine over a perfect Artin stack has perfect sheaves**: they are compactly
generated and the compact ones are the dualisable ones. -/
theorem qcoh_perfect_of_isAffineMorphism {W A : Prestack k} (j : W ⟶ A)
    (hj : SSet.leftFibrations (dgPointsMap j)) (haff : IsAffineMorphism (dgPointsMap j))
    (hA : IsPerfectArtinStack A) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh W : SSet.{u + 1}) ∧
      ∀ x : (QCoh W : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj W) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hW₀ : Quasicategory (QCoh W : SSet.{u + 1}) := quasicategory_qcoh W
  have hA₀ : Quasicategory (QCoh A : SSet.{u + 1}) := quasicategory_qcoh A
  obtain ⟨G, adj, -, -, hG, -⟩ := exists_affinePushforward j hj haff hA₀ hW₀
  have hcons : IsConservative G.hom := isConservative_affinePushforward j hj haff adj
  refine qcoh_perfect_of_projections hq (fun R => isSymmetricMonoidal_modProj R)
    (exists_isPresentable_moduleCategory (k := k)) (fun R => isStableCategory_moduleCategory R)
    (fun R K hK => isCompatibleWithColimitsOfShape_modProj R K hK)
    (exists_adjunction_baseChange (k := k)) j j hA hA adj hG ?_
  intro ι κ m n _ hn hmdet hndet Z hZ
  obtain ⟨r, ⟨a⟩, -⟩ := exists_adjunction_homotopyColours (C := qcohMonoidal hq A)
    (D := qcohMonoidal hq W) (isSymMonFunctor_pullback hq j) adj
  refine isZero_of_isZero_rightAdjoint_of_isConservative
    (isSymmetricMonoidalFunctor_pullback hq j) adj hcons (isStableCategory_qcoh W).exists_zero
    a Z (hndet _ fun i => ?_)
  obtain ⟨d, ⟨_⟩⟩ := hn i
  have hd : Limits.IsZero (r.obj Z ⊗ d) := hmdet _ fun l =>
    ((((Functor.Monoidal.μIso (colourPullback hq j) (m l) (n i)).homFromEquiv).trans
      (a.homEquiv _ _)).trans (tensorRightHomEquiv (m l) (n i) d (r.obj Z))).subsingleton_congr.1
      (hZ l i)
  exact (((λ_ (n i)).homFromEquiv.symm).trans
    (tensorRightHomEquiv _ (n i) d (r.obj Z))).subsingleton_congr.2
      ⟨fun f g => hd.eq_of_tgt f g⟩

/-- Pullback carries dualisable sheaves to dualisable sheaves. -/
theorem isDualisable_underlyingPullback {X Y : Prestack k} (f : X ⟶ Y)
    {x : (QCoh Y : SSet.{u + 1}) _⦋0⦌} (hx : InfinityCat.IsDualisable (qcohProj Y) x) :
    InfinityCat.IsDualisable (qcohProj X) ((underlyingPullback f).app _ x) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hf := isSymMonFunctor_pullback hq f
  have h := Operators.isDualisable_map (C := qcohMonoidal hq Y) (D := qcohMonoidal hq X) hf hx
  have e : InfinityCat.underlyingMap (pullback f) hf.1 = underlyingPullback f :=
    (cancel_mono (underlying (qcohProj X)).ι).1
      ((underlyingMap_ι _ _).trans (Subcomplex.lift_ι _ _).symm)
  rw [← e]
  exact h

/-- **A map with affine path replacement to a perfect Artin stack has a source with perfect
sheaves.** -/
theorem qcoh_perfect_of_isAffineMorphism_pathReplacement {W A : Prestack k} (f : W ⟶ A)
    (haff : IsAffineMorphism (dgPointsMap (pathReplacement.proj f)))
    (hA : IsPerfectArtinStack A) :
    InfinityCat.IsCompactlyGenerated.{u} (QCoh W : SSet.{u + 1}) ∧
      ∀ x : (QCoh W : SSet.{u + 1}) _⦋0⦌,
        SSet.IsCardinalCompact.{u} ℵ₀ x ↔ InfinityCat.IsDualisable (qcohProj W) x := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := hq.1.1
  have := quasicategory_moduleFamily k
  obtain ⟨hP, hPc⟩ := qcoh_perfect_of_isAffineMorphism (pathReplacement.proj f)
    (pathReplacement.leftFibrations_dgPoints f) haff hA
  have hi := pathReplacement.isEquivalence_underlyingPullback_incl f
  have hs := pathReplacement.isEquivalence_underlyingPullback_snd f
  obtain ⟨_, _, -⟩ := id hs
  refine ⟨⟨hs.1, (hs.isPresentableRelativeTo_iff ℵ₀).2 hP.2⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h := isDualisable_underlyingPullback (pathReplacement.incl f)
      ((hPc _).1 ((hs.isCardinalCompact_iff ℵ₀ x).2 hx))
    rw [← NatTrans.comp_app_apply, pathReplacement.underlyingPullback_snd_incl] at h
    exact h
  · exact (hs.isCardinalCompact_iff ℵ₀ x).1 ((hPc _).2
      (isDualisable_underlyingPullback (fibreProduct.snd (𝟙 A) f) hx))

/-- **A prestack with a strongly initial dg point is a perfect Artin stack**, being equivalent to
the spectrum of the algebra of that point. -/
theorem isPerfectArtinStack_of_isStronglyInitial {U : Prestack k}
    {y : (dgPoints U : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y) :
    IsPerfectArtinStack U := by
  have := animatedAlgebras.quasicategory k
  have hu : IsStronglyInitial y.1.1 :=
    (isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) U).isStronglyInitial_app hy
  let A := U.proj.app _ y.1.1
  obtain ⟨g, hg, hgu⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial U.property
    (Spec A).proj
    (AffineOpenPoints.isStronglyInitial_identityPoint A) y.1.1 (Spec.proj_identityPoint A).symm
  refine isPerfectArtinStack_of_equivalence
    (ObjectProperty.homMk (Over.homMk g hg) : Spec A ⟶ U) ?_ (isPerfectArtinStack_spec A)
  exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec A).property U.property g hg
    (AffineOpenPoints.isStronglyInitial_identityPoint A) (hgu ▸ hu)

end LanglandsSpectral

end

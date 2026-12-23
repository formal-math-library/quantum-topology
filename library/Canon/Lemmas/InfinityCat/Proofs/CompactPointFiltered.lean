import Canon.Lemmas.InfinityCat.Proofs.ClosurePresentable
import Canon.Lemmas.InfinityCat.Proofs.CompactPoint
import Canon.Lemmas.InfinityCat.Proofs.DualityPairing
import Canon.Lemmas.InfinityCat.Stable.ClosureStable

/-!
# A universal point generates

Let evaluation at an object `s` of a presentable stable `∞`-category `X` identify the colimit
preserving functors from `X` to each presentable stable `∞`-category with their target, as it does
for spectra and the sphere.  The colimit closure of a small set containing `s` and its
desuspensions spans a presentable stable subcategory through which the identity then factors, so
the closure is everything.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.2 and Corollary 1.4.4.6.

## Main result

* `InfinityCat.Generation.mem_smallColimitClosure_of_isEquivalence_evalAt`: generation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}} {s : X _⦋0⦌}

/-- **A universal point generates.**  The colimit closure of a small set that contains the
universal point and its own desuspensions is everything. -/
theorem Generation.mem_smallColimitClosure_of_isEquivalence_evalAt [Quasicategory X]
    (hXp : IsPresentable.{w} X) (hX : IsStableCategory X)
    (hev : ∀ (E : SSet.{u}) (_ : E.Quasicategory), IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} X E).ι ≫ SSet.evalAt E s))
    (G : Set (X _⦋0⦌)) [Small.{w} G] (hs : s ∈ G)
    (hG : ∀ g ∈ G, ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
      diagramVertex z ∈ (suspensionDiagrams X).obj (op ⦋0⦌) ∧
      z.app _ (unitSquareVertex 0 0) ∈ smallColimitClosure.{w} X G ∧
      Nonempty (hoObj (z.app _ (unitSquareVertex 1 1)) ≅ hoObj g))
    (x : X _⦋0⦌) : x ∈ smallColimitClosure.{w} X G := by
  let Q := smallColimitClosure.{w} X G
  have hQ := isClosedUnderSmallColimits_smallColimitClosure.{w} (C := X) (G := G)
  have := quasicategory_fullSubcomplex (X := X) Q
  obtain ⟨j, hj, e, he⟩ := exists_cocontinuous_of_isEquivalence_evalAt s
    (hev _ this (isPresentable_fullSubcomplex_of_isPresentable hXp G)
      (isStableCategory_fullSubcomplex hX hG))
    ⟨s, (vertex_mem_fullSubcomplex_iff _).2 (subset_smallColimitClosure hs)⟩
  have hι := (preservesSmallColimits_iff _).1 (hQ.preservesSmallColimits_ι hXp.1)
  have hjι : SSet.PreservesSmallColimits.{w} (j ≫ (fullSubcomplex X Q).ι) :=
    (preservesSmallColimits_iff _).2 fun K hK h a ha => by
      rw [← Category.assoc]
      exact hι K hK _ _ ((preservesSmallColimits_iff _).1 hj K hK h a ha)
  have : IsIso (Truncated.HomotopyCategory.homMk
      (e.map (fullSubcomplex X Q).ι).toTruncated) :=
    (isInvertibleEdge_iff_isIso_class _).1 (he.map (fullSubcomplex X Q).ι)
  have h := areNaturallyEquivalent_of_evalAt (hev X inferInstance hXp hX) hjι
    (PresentableObj.preservesSmallColimits_id X)
    ⟨@asIso _ _ _ _ (Truncated.HomotopyCategory.homMk
      (e.map (fullSubcomplex X Q).ι).toTruncated) this⟩
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent h x
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq i.hom
  exact isReplete_smallColimitClosure f ((isInvertibleEdge_iff_isIso_class f).2
    (hf ▸ i.isIso_hom)) ((vertex_mem_fullSubcomplex_iff _).1 (j.app _ x).2)

end InfinityCat

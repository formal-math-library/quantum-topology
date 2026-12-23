import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.FullInclusionEdges
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.FiniteSpaces
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.Proofs.SphereDetection

/-!
# The pointed sphere of dimension zero

Any two pointed spaces of the homotopy type of the `0`-sphere are equivalent, being free on the
point, and the two-point space is one of them.  So evaluation at such a pointed finite space does
not depend on its choice.

## Main results

* `InfinityFoundations.isPointedSphere_pointedTwoPoints`
* `InfinityFoundations.areNaturallyEquivalent_evalAt_of_isPointedSphere`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace InfinityFoundations

/-- The two-point space is a pointed sphere of dimension zero. -/
theorem isPointedSphere_pointedTwoPoints :
    IsPointedSphere 0 (pointedFiniteInclusion.{w}.app _ ComplementaryLemmas.pointedTwoPoints) := by
  obtain ⟨s⟩ := FoundationalLemmas.SigmaInfinity.nonempty_boundary_iso_twoKan.{w}
  exact (congrArg (fun v : (spaces.{w} : SSet.{w + 1}) _⦋0⦌ =>
    ∃ f : (∂Δ[1] : SSet.{w}) ⟶ v.1.obj ⟨⟨0⟩⟩, IsWeakEquivalence f)
      (SpacesExamples.diagramVertex_arrow_one _)).mpr ⟨_, isWeakEquivalence_of_isIso s.hom⟩

/-- **Two pointed spheres of dimension zero** are equivalent. -/
theorem exists_isInvertibleEdge_of_isPointedSphere
    {x y : (pointedSpaces.{w} : SSet.{w + 1}) _⦋0⦌} (hx : IsPointedSphere 0 x)
    (hy : IsPointedSphere 0 y) : ∃ e : Edge x y, IsInvertibleEdge e := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory (pointedObjectCategory kanComplexNerve.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  obtain ⟨i, hi⟩ := exists_iso_pointedSpaces.{w}
  have hs (T) : ∃ x, i.hom.app (op ⦋0⦌) x = T := ⟨i.inv.app _ T,
    ConcreteCategory.congr_hom (NatTrans.congr_app i.inv_hom_id _) T⟩
  obtain ⟨x, rfl⟩ := hs x
  obtain ⟨y, rfl⟩ := hs y
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_of_isPointedSphere hi hx
  obtain ⟨g, hg⟩ := exists_isWeakEquivalence_of_isPointedSphere hi hy
  obtain ⟨c, hc⟩ := exists_isUniversalArrow_of_isWeakEquivalence hf
  obtain ⟨d, hd⟩ := exists_isUniversalArrow_of_isWeakEquivalence hg
  obtain ⟨e, he⟩ := hc.exists_isInvertibleEdge hd
  exact ⟨_, he.map i.hom⟩

/-- **Evaluation at a pointed finite sphere of dimension zero** does not depend on its choice. -/
theorem areNaturallyEquivalent_evalAt_of_isPointedSphere {D : SSet.{w + 1}} [Quasicategory D]
    {K L : (pointedFiniteSpaces.{w} : SSet.{w + 1}) _⦋0⦌}
    (hK : IsPointedSphere 0 (pointedFiniteInclusion.app _ K))
    (hL : IsPointedSphere 0 (pointedFiniteInclusion.app _ L)) :
    AreNaturallyEquivalent (evalAt D K) (evalAt D L) := by
  have := quasicategory_pointedFiniteSpaces.{w}
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_isPointedSphere hK hL
  obtain ⟨e, rfl⟩ := isFullInclusion_pointedFiniteInclusion.exists_edge_map_eq e
  exact areNaturallyEquivalent_evalAt_of_edge e ((isInvertibleEdge_iff_edge e).1
    (Generation.isInvertibleEdge_of_isFullInclusion isFullInclusion_pointedFiniteInclusion e he))

end InfinityFoundations

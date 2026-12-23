import Canon.Lemmas.InfinityCat.DiagramCoreflection.Coreflector
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.RightComplete.CoverSystem

/-!
# The coreflectors onto the connective parts

For a t-structure the covers `τ_{≥ -k} x → x` are coreflections, so they make up a coreflector onto
the objects of degree at least `-k`.  An edge out of such an object is a truncation edge exactly
when the coreflector inverts it.

## Main results

* `InfinityCat.exists_isCoreflector_connectiveFrom`: the coreflectors.
* `InfinityCat.IsCoreflector.isTruncationEdge_iff`: the truncation edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- Truncation edges are coreflections. -/
theorem IsTruncationEdge.isCoreflectionArrow (h : IsTStructure C P Q) {k : ℤ} {e : Δ[1] ⟶ C}
    (he : IsTruncationEdge C P Q k e) : IsCoreflectionArrow (connectiveFrom C P (-k)) e :=
  (he.isTruncationArrow h).exists_coreflection (FurtherTheory.isTStructure_degree h (-k))

/-- **The covers of all objects form a coreflector.** -/
theorem exists_isCoreflector_connectiveFrom (h : IsTStructure C P Q) (k : ℤ) :
    ∃ R : C ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u}), IsCoreflector R := by
  have := h.isStableCategory.quasicategory
  refine exists_isCoreflector fun y => ?_
  obtain ⟨x, e, he⟩ := exists_isTruncationEdge h k y
  refine ⟨_, he.isCoreflectionArrow h, ?_⟩
  rw [yonedaEquiv_symm_app_vertex_one, e.tgt_eq]

/-- **The coreflector detects the truncation edges.** -/
theorem IsCoreflector.isTruncationEdge_iff {k : ℤ}
    {R : C ⟶ (fullSubcomplex C (connectiveFrom C P (-k)) : SSet.{u})} (hR : IsCoreflector R)
    (h : IsTStructure C P Q) {x y : C _⦋0⦌} (e : Edge x y) :
    IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm e.edge) ↔
      x ∈ connectiveFrom C P (-k) ∧ IsInvertibleEdge (e.map R) := by
  rw [isTruncationEdge_iff_bijective h, hR.isInvertibleEdge_map_iff]

end InfinityCat

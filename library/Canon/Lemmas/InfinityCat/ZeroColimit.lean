import Canon.Lemmas.InfinityCat.ConstantCechNerve
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# Colimits of zero objects

A colimit of a diagram whose objects are zero is zero: the diagram is naturally equivalent to the
constant one at a zero object, which has that object as colimit.

## Main results

* `InfinityCat.isZeroVertex_of_isColimitCocone`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K X : SSet.{u}} [Quasicategory X]

/-- **A colimit of zero objects is a zero object.** -/
theorem isZeroVertex_of_isColimitCocone {h : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (hh : IsColimitCocone h x) (hz : ∃ z, IsZeroVertex X z)
    (hv : ∀ k, IsZeroVertex X ((ι₀ ≫ h).app _ k)) : IsZeroVertex X x := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨H, hH₀, hH₁⟩ := exists_transformation_of_isHomInitial (ι₀ ≫ h) (SSet.const z : K ⟶ X)
    fun k => (hv k).1
  have hp : AreNaturallyEquivalent (ι₀ ≫ h) (SSet.const z : K ⟶ X) := by
    refine ⟨H, hH₀, hH₁, fun k => isInvertibleEdge_of_edge_eq (f := MapEdge.component H hH₀ hH₁ k)
      rfl (IsStronglyInitial.isInvertibleEdge (isStronglyInitial_of_isHomInitial (hv k).1) ?_ _)⟩
    rw [const_app_vertex]
    exact isStronglyInitial_of_isHomInitial hz.1
  obtain ⟨h', h₀', hh'⟩ := hh.exists_of_areNaturallyEquivalent_of_apex hp
  obtain ⟨e, he⟩ := hh'.exists_isInvertibleEdge (isColimitCocone_const_of_isHomInitial hz.1 K)
    (h₀'.trans (comp_const _ _).symm)
  have := (isInvertibleEdge_iff_isIso_class e).1 he
  exact isZeroVertex_of_iso (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)).symm hz

end InfinityCat

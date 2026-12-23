import Canon.InfinityCat.CompactlyGenerated
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Proofs.GeneratedTransformations

/-!
# Compactly generated infinity-categories are generated under colimits

Every object of a compactly generated infinity-category is a small filtered colimit of objects of
a small set of compact ones, so this set generates under small colimits.

## Main results

* `InfinityCat.IsCompactlyGenerated.exists_generatesUnderColimits`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

/-- **Compact objects generate.**  A compactly generated infinity-category has a small set of
compact objects that generates it under small colimits. -/
theorem IsCompactlyGenerated.exists_generatesUnderColimits {D : SSet.{u}} [Quasicategory D]
    (hD : IsCompactlyGenerated.{w} D) :
    ∃ S : Set (D _⦋0⦌), Small.{w} S ∧ (∀ s ∈ S, SSet.IsCardinalCompact.{w} Cardinal.aleph0 s) ∧
      GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S := by
  obtain ⟨-, -, -, S, hSsmall, hS, hgen⟩ := hD
  refine ⟨S, hSsmall, hS, fun P hP hcol _ x => ?_⟩
  obtain ⟨K, hK, q, c, -, hq, hc, rfl⟩ := hgen x
  refine hcol K (coconeCylinder c) _ hK (isColimitCocone_of_sset hc) fun k => ?_
  rw [ι₀_coconeCylinder]
  exact hP _ (hq k)

end InfinityCat

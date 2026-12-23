import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison

/-!
# Fibres of base changes

The map of fibres of a base change of a map over a base, over a vertex, is the map of fibres over
the image of the vertex.

## Main results

* `SSet.isWeakEquivalence_pullbackFibreMap_of_isPullback`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet

/-- The map of fibres of a base change is a weak equivalence over a vertex when that of the map is
one over its image. -/
theorem isWeakEquivalence_pullbackFibreMap_of_isPullback {Y Y' Y₀ Y₀' S T : SSet.{u}}
    {p : Y ⟶ S} {p' : Y' ⟶ S} {φ : Y ⟶ Y'} (hφ : φ ≫ p' = p) {c : T ⟶ S} {q : Y₀ ⟶ T}
    {a : Y₀ ⟶ Y} (sq : IsPullback a q p c) {q' : Y₀' ⟶ T} {a' : Y₀' ⟶ Y'}
    (sq' : IsPullback a' q' p' c) {φ₀ : Y₀ ⟶ Y₀'} (hφ₀ : φ₀ ≫ q' = q) (ha : φ₀ ≫ a' = a ≫ φ)
    (t : T _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence
      (pullbackFibreMap φ hφ (const (X := Δ[0]) (c.app _ t)))) :
    HigherCat.IsWeakEquivalence (pullbackFibreMap φ₀ hφ₀ (const (X := Δ[0]) t)) := by
  let ct : (Δ[0] : SSet.{u}) ⟶ T := const t
  let s := (IsPullback.of_hasPullback q ct).paste_horiz sq
  let s' := (IsPullback.of_hasPullback q' ct).paste_horiz sq'
  have e : pullbackFibreMap φ₀ hφ₀ ct =
      s.isoPullback.hom ≫ pullbackFibreMap φ hφ (ct ≫ c) ≫ s'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullbackFibreMap_fst, s'.isoPullback_hom_fst,
        s.isoPullback_hom_fst_assoc, pullbackFibreMap_fst_assoc, ha, Category.assoc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have key : ∀ d, d = ct ≫ c → HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ d) →
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (ct ≫ c)) := by
    rintro d rfl hd
    exact hd
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    ((key _ (const_comp t c).symm h).comp (HigherCat.isWeakEquivalence_of_isIso _))

end SSet

end

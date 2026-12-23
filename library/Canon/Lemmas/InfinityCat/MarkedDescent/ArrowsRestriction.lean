import Canon.Lemmas.InfinityCat.MarkedDescent.ArrowsLocality

/-!
# Locality of arrows and maps between restricted sections

The left fibration of arrows between two coCartesian sections is local along `r` over a diagram
`c` exactly when restriction along `r` is a homotopy equivalence on the maps between the
restrictions of the two sections to the diagram.

## Main results

* `InfinityCat.MarkedPair.isLocalAlong_sectionArrows_iff`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K D L : SSet.{u}} {q : E ⟶ S}

/-- **Locality of arrows is bijectivity on maps.** -/
theorem isLocalAlong_sectionArrows_iff [Quasicategory S] (hq : IsCoCartesianFibration q)
    {A A' : L ⟶ E} (hA : A ≫ q = A' ≫ q) (hc : ∀ e, IsCoCartesianEdge q (A.app _ e))
    (hc' : ∀ e, IsCoCartesianEdge q (A'.app _ e)) (r : K ⟶ D) (c : D ⟶ L) {v : D ⟶ S} {w : K ⟶ S}
    (h : r ≫ v = w) {a b : (sectionsOver q v) _⦋0⦌}
    (ha : InfinityCat.sectionsAt.value q (fst D (Δ[0] : SSet.{u}) ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) a = c ≫ A)
    (hb : InfinityCat.sectionsAt.value q (fst D (Δ[0] : SSet.{u}) ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) b = c ≫ A') :
    IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ c) ⟶ Over.mk c)
        (Over.mk (sectionArrows.proj q A A')) ↔
      InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (restriction q r h) a b) := by
  let R := restriction q r h
  have := quasicategory_sectionsOver hq.1 v
  have := quasicategory_sectionsOver hq.1 w
  obtain ⟨φ, hφ⟩ := InfinityCat.sectionsAt.exists_mapSpaceIso c A A' ha hb
  obtain ⟨ψ, hψ⟩ := InfinityCat.sectionsAt.exists_mapSpaceIso (r ≫ c) A A'
    (a := R.app _ a) (b := R.app _ b)
    (by rw [value_restriction, ha, Category.assoc])
    (by rw [value_restriction, hb, Category.assoc])
  have hp : SSet.leftFibrations (sectionArrows.proj q A A') :=
    sectionArrows.leftFibrations_proj hq hA hc hc'
  have : KanComplex (mapOver (Over.mk c).hom (Over.mk (sectionArrows.proj q A A')).hom) :=
    hp.kanComplex_mapOver c
  have : KanComplex (mapOver (Over.mk (r ≫ c)).hom (Over.mk (sectionArrows.proj q A A')).hom) :=
    hp.kanComplex_mapOver (r ≫ c)
  have hsq := InfinityCat.sectionsAt.mapSpaceMap_comp_precomp (hj := (rfl : r ≫ c = r ≫ c))
    (R := R) (by simpa only [sectionFamily_eq_family] using restriction_family (q := q) r h) φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence]
  refine ⟨fun hw => ?_, fun hff => IsHomotopyEquivalence.isWeakEquivalence
    (IsHomotopyEquivalence.of_arrow_iso hff φ ψ hsq)⟩
  have hw' := isHomotopyEquivalence_of_isWeakEquivalence hw
  exact IsHomotopyEquivalence.of_arrow_iso hw' φ.symm ψ.symm
    (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hsq, φ.inv_hom_id_assoc]; rfl)

end InfinityCat.MarkedPair

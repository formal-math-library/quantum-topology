import Canon.Lemmas.InfinityCat.CoCartesianSectionsDescent
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections

/-!
# Descent of sections gives descent of the arrows between them

Where coCartesian sections descend along a map `r` over a diagram `c` in the base of two sections,
restriction along `r` is in particular fully faithful on the sections obtained by restricting
these two to the diagram.  So the left fibration of arrows between them is local along `r`.

## Main results

* `InfinityCat.MarkedPair.isLocalAlong_sectionArrows_of_descends`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K D L : SSet.{u}} {q : E ⟶ S}

/-- A map to the total space over a map to the base, with coCartesian edges, is the value of a
section. -/
theorem exists_value_eq {v : D ⟶ S} (B : D ⟶ E) (hB : B ≫ q = v)
    (hc : ∀ e, IsCoCartesianEdge q (B.app _ e)) :
    ∃ a : (sectionsOver q v) _⦋0⦌, InfinityCat.sectionsAt.value q (fst D (Δ[0] : SSet.{u}) ≫ v)
      (stdSimplex.obj₀Equiv.symm 0) a = B := by
  obtain ⟨h, hh⟩ := InfinityCat.sectionsAt.exists_lift (q := q)
    (G := fst D (Δ[0] : SSet.{u}) ≫ v) (t := stdSimplex.obj₀Equiv.symm 0) (L := (Δ[0] : SSet.{u}))
    (fst D (Δ[0] : SSet.{u}) ≫ B)
    (by rw [Category.assoc, hB, InfinityCat.sectionsAt.base, lift_fst_assoc, Category.id_comp])
    (fun y e => by rw [lift_fst_assoc, Category.id_comp]; exact hc e)
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  have e : lift (𝟙 D) (SSet.const (h.app _ (stdSimplex.obj₀Equiv.symm 0))) =
      lift (𝟙 D) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ D ◁ h := by
    rw [lift_whiskerLeft, const_comp]
  rw [InfinityCat.sectionsAt.value, e, Category.assoc, hh, lift_fst_assoc, Category.id_comp]

/-- **Descent of sections gives descent of arrows.**  If sections descend along `r` over the
restriction of the base of two coCartesian sections to a diagram `c`, then the left fibration of
arrows between the two sections is local along `r` over `c`. -/
theorem isLocalAlong_sectionArrows_of_descends [Quasicategory S] (hq : IsCoCartesianFibration q)
    {A A' : L ⟶ E} (hA : A ≫ q = A' ≫ q) (hc : ∀ e, IsCoCartesianEdge q (A.app _ e))
    (hc' : ∀ e, IsCoCartesianEdge q (A'.app _ e)) (r : K ⟶ D) (c : D ⟶ L)
    (h : Descends q (c ≫ A ≫ q) r) :
    IsLocalAlong (Over.homMk r rfl : Over.mk (r ≫ c) ⟶ Over.mk c)
      (Over.mk (sectionArrows.proj q A A')) := by
  let R := restriction q r (rfl : r ≫ c ≫ A ≫ q = r ≫ c ≫ A ≫ q)
  have hR : IsEquivalence R := h
  obtain ⟨a, ha⟩ := exists_value_eq (q := q) (v := c ≫ A ≫ q) (c ≫ A) (Category.assoc _ _ _)
    (fun e => hc _)
  obtain ⟨b, hb⟩ := exists_value_eq (q := q) (v := c ≫ A ≫ q) (c ≫ A')
    (by rw [Category.assoc, hA]) (fun e => hc' _)
  have := quasicategory_sectionsOver hq.1 (c ≫ A ≫ q)
  have := quasicategory_sectionsOver hq.1 (r ≫ c ≫ A ≫ q)
  have hff : InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap R a b) :=
    isFullyFaithful_iff.1 hR.isFullyFaithful_mapSpace a b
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
    (R := R) (by simpa only [sectionFamily_eq_family] using restriction_family (q := q) r rfl) φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  exact (isLocalAlong_iff_isEquivalence_precomp _ _).2
    ((isEquivalence_iff_isWeakEquivalence _).2
      (IsHomotopyEquivalence.isWeakEquivalence (IsHomotopyEquivalence.of_arrow_iso hff φ ψ hsq)))

end InfinityCat.MarkedPair

end

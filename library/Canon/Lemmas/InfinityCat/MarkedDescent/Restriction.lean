import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.MarkedDescent.Equivalence

/-!
# Maps along which coCartesian sections descend

For a map `v : K ⟶ S` the coCartesian sections of `q` over `v` form a simplicial set, functorial
in maps over `S`.  Sections descend along `r : C ⟶ K` if restriction along `r` is an equivalence.
This is independent of the parameters with which the sections are formed, passes to composites
and cancels, and for a monomorphism it is the extension property from its image.

## Main definitions and results

* `InfinityCat.MarkedPair.sectionsOver`, `InfinityCat.MarkedPair.restriction`,
  `InfinityCat.MarkedPair.Descends`.
* `InfinityCat.MarkedPair.Descends.isEquivalence`: the form with parameters.
* `InfinityCat.MarkedPair.Descends.comp`, `.of_comp_left`, `.of_comp_right`.
* `InfinityCat.MarkedPair.descends_iff_extends`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MorphismProperty

namespace InfinityCat.MarkedPair

variable {X S T T' C D K L : SSet.{u}} {q : X ⟶ S}

/-- The coCartesian sections over a map to the base. -/
abbrev sectionsOver (q : X ⟶ S) (v : K ⟶ S) : SSet.{u} :=
  sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)

/-- At the point of the trivial parameters the map to the base is the given one. -/
theorem baseAt_fst (v : K ⟶ S) :
    baseAt (fst K (Δ[0] : SSet.{u}) ≫ v) (stdSimplex.obj₀Equiv.symm 0) = v := by
  rw [baseAt, lift_fst_assoc, Category.id_comp]

/-- Sections at a vertex map to those at another vertex, of other parameters, along a map over
the bases. -/
theorem exists_restrict {g : K ⊗ T ⟶ S} {t : T _⦋0⦌} {g' : C ⊗ T' ⟶ S} {t' : T' _⦋0⦌}
    (r : C ⟶ K) (h : r ≫ baseAt g t = baseAt g' t') :
    ∃ F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u}),
      C ◁ F ≫ sectionFamily q g' t' = r ▷ _ ≫ sectionFamily q g t := by
  refine exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [Category.assoc, sectionFamily_comp, whiskerRight_fst_assoc, h]
  · exact isCoCartesianEdge_sectionFamily (q := q) (r.app _ e) y

/-- Restriction of sections along a map over the base. -/
noncomputable def restriction (q : X ⟶ S) {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) (h : r ≫ v = u) :
    sectionsOver q v ⟶ sectionsOver q u :=
  (exists_restrict (q := q) (g := fst K Δ[0] ≫ v) (g' := fst C Δ[0] ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0) (t' := stdSimplex.obj₀Equiv.symm 0) r
    (by rw [baseAt_fst, baseAt_fst, h])).choose

/-- The family of a restriction. -/
theorem restriction_family {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) (h : r ≫ v = u) :
    C ◁ restriction q r h ≫ sectionFamily q (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0) =
      r ▷ _ ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) :=
  (exists_restrict (q := q) (g := fst K Δ[0] ≫ v) (g' := fst C Δ[0] ≫ u)
    (t := stdSimplex.obj₀Equiv.symm 0) (t' := stdSimplex.obj₀Equiv.symm 0) r
    (by rw [baseAt_fst, baseAt_fst, h])).choose_spec

/-- Composites of maps that restrict families restrict along the composite. -/
theorem whiskerLeft_comp_sectionFamily {g : K ⊗ T ⟶ S} {t : T _⦋0⦌} {T'' : SSet.{u}}
    {g' : C ⊗ T' ⟶ S} {t' : T' _⦋0⦌} {g'' : D ⊗ T'' ⟶ S} {t'' : T'' _⦋0⦌} {r : C ⟶ K}
    {r' : D ⟶ C} {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    {G : (sectionsAt q g' t' : SSet.{u}) ⟶ (sectionsAt q g'' t'' : SSet.{u})}
    (hF : C ◁ F ≫ sectionFamily q g' t' = r ▷ _ ≫ sectionFamily q g t)
    (hG : D ◁ G ≫ sectionFamily q g'' t'' = r' ▷ _ ≫ sectionFamily q g' t') :
    D ◁ (F ≫ G) ≫ sectionFamily q g'' t'' = (r' ≫ r) ▷ _ ≫ sectionFamily q g t := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hG, whisker_exchange_assoc, hF,
    comp_whiskerRight, Category.assoc]

/-- A map that restricts families along the identity is an isomorphism. -/
theorem isIso_of_restrict_id {g : K ⊗ T ⟶ S} {t : T _⦋0⦌} {g' : K ⊗ T' ⟶ S} {t' : T' _⦋0⦌}
    (h : baseAt g t = baseAt g' t')
    {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    (hF : K ◁ F ≫ sectionFamily q g' t' = 𝟙 K ▷ _ ≫ sectionFamily q g t) : IsIso F := by
  obtain ⟨G, hG⟩ := exists_restrict (q := q) (g := g') (t := t') (g' := g) (t' := t) (𝟙 K)
    (by rw [Category.id_comp, h])
  refine ⟨G, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
  · rw [whiskerLeft_comp_sectionFamily hF hG, Category.id_comp, id_whiskerRight,
      Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [whiskerLeft_comp_sectionFamily hG hF, Category.id_comp, id_whiskerRight,
      Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Restrictions compose. -/
theorem restriction_comp {u : D ⟶ S} {w : C ⟶ S} {v : K ⟶ S} {r : C ⟶ K} {r' : D ⟶ C}
    (h : r ≫ v = w) (h' : r' ≫ w = u) :
    restriction q r h ≫ restriction q r' h' =
      restriction q (r' ≫ r) (by rw [Category.assoc, h, h']) := by
  refine sectionsAt_hom_ext ?_
  rw [whiskerLeft_comp_sectionFamily (restriction_family r h) (restriction_family r' h'),
    restriction_family]

/-- CoCartesian sections over `v` *descend* along `r`: restriction along `r` is an equivalence. -/
def Descends (q : X ⟶ S) (v : K ⟶ S) (r : C ⟶ K) : Prop :=
  IsEquivalence (restriction q r (rfl : r ≫ v = r ≫ v))

variable {v : K ⟶ S} {r : C ⟶ K}

/-- The sections over a map form a quasicategory. -/
theorem quasicategory_sectionsOver (hq : InnerFibration q) (v : K ⟶ S) :
    Quasicategory (sectionsOver q v) :=
  quasicategory_sectionsAt hq

theorem descends_iff_isEquivalence {u : C ⟶ S} (h : r ≫ v = u) :
    Descends q v r ↔ IsEquivalence (restriction q r h) := by
  subst h
  rfl

namespace Descends

/-- Descent along a composite. -/
theorem comp {r' : D ⟶ C} (h : Descends q v r) (h' : Descends q (r ≫ v) r') :
    Descends q v (r' ≫ r) := by
  rw [descends_iff_isEquivalence (Category.assoc r' r v),
    ← restriction_comp (rfl : r ≫ v = r ≫ v) (rfl : r' ≫ r ≫ v = r' ≫ r ≫ v)]
  exact IsEquivalence.comp h h'

/-- Cancellation of descent on the side of the base. -/
theorem of_comp_left {r' : D ⟶ C} (h : Descends q v r) (h' : Descends q v (r' ≫ r)) :
    Descends q (r ≫ v) r' := by
  rw [descends_iff_isEquivalence (Category.assoc r' r v),
    ← restriction_comp (rfl : r ≫ v = r ≫ v) (rfl : r' ≫ r ≫ v = r' ≫ r ≫ v)] at h'
  exact IsEquivalence.of_comp_left h h'

/-- Cancellation of descent on the side of the source. -/
theorem of_comp_right {r' : D ⟶ C} (h' : Descends q (r ≫ v) r') (h : Descends q v (r' ≫ r)) :
    Descends q v r := by
  rw [descends_iff_isEquivalence (Category.assoc r' r v),
    ← restriction_comp (rfl : r ≫ v = r ≫ v) (rfl : r' ≫ r ≫ v = r' ≫ r ≫ v)] at h
  exact IsEquivalence.of_comp_right h' h

/-- **Descent with parameters.** A map of sections at vertices of parameters that restricts
families along `r` is an equivalence exactly when sections descend along `r`. -/
theorem iff_isEquivalence (hq : InnerFibration q) {g : K ⊗ T ⟶ S} {t : T _⦋0⦌} {g' : C ⊗ T' ⟶ S}
    {t' : T' _⦋0⦌} (hg : baseAt g t = v) (hg' : baseAt g' t' = r ≫ v)
    {F : (sectionsAt q g t : SSet.{u}) ⟶ (sectionsAt q g' t' : SSet.{u})}
    (hF : C ◁ F ≫ sectionFamily q g' t' = r ▷ _ ≫ sectionFamily q g t) :
    IsEquivalence F ↔ Descends q v r := by
  obtain ⟨Φ, hΦ⟩ := exists_restrict (q := q) (g := g) (t := t) (g' := fst K Δ[0] ≫ v)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 K) (by rw [Category.id_comp, hg, baseAt_fst])
  obtain ⟨Ψ, hΨ⟩ := exists_restrict (q := q) (g := g') (t := t') (g' := fst C Δ[0] ≫ r ≫ v)
    (t' := stdSimplex.obj₀Equiv.symm 0) (𝟙 C) (by rw [Category.id_comp, hg', baseAt_fst])
  have := isIso_of_restrict_id (by rw [hg, baseAt_fst]) hΦ
  have := isIso_of_restrict_id (by rw [hg', baseAt_fst]) hΨ
  have := quasicategory_sectionsAt (g := g) (t := t) hq
  have := quasicategory_sectionsAt (g := g') (t := t') hq
  have := quasicategory_sectionsOver hq v
  have := quasicategory_sectionsOver hq (r ≫ v)
  have e : F ≫ Ψ = Φ ≫ restriction q r (rfl : r ≫ v = r ≫ v) := by
    refine sectionsAt_hom_ext ?_
    rw [whiskerLeft_comp_sectionFamily hF hΨ,
      whiskerLeft_comp_sectionFamily hΦ (restriction_family r rfl), Category.id_comp,
      Category.comp_id]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := IsEquivalence.comp h (isEquivalence_of_isIso Ψ)
    rw [e] at h'
    exact IsEquivalence.of_comp_left (isEquivalence_of_isIso Φ) h'
  · have h' := IsEquivalence.comp (isEquivalence_of_isIso Φ) h
    rw [← e] at h'
    exact IsEquivalence.of_comp_right (isEquivalence_of_isIso Ψ) h'

end Descends

/-- **Descent along a monomorphism is extension from its image.** -/
theorem descends_iff_extends [Quasicategory S] (hq : IsCoCartesianFibration q) [Mono r] :
    Descends q v r ↔ Extends q v (Subcomplex.range r) ⊤ := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have h := isEquivalence_restrict_iff_extends (g := fst K (Δ[0] : SSet.{u}) ≫ v)
    (g' := fst C (Δ[0] : SSet.{u}) ≫ r ≫ v) (t := stdSimplex.obj₀Equiv.symm 0) hq
    (whiskerRight_fst_assoc _ _ _) (restriction_family r rfl)
  rw [baseAt_fst] at h
  exact h

end InfinityCat.MarkedPair

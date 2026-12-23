import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.SectionsRestrictionReflects

/-!
# Descent for equivalent coCartesian fibrations

CoCartesian fibrations that are equivalent over the base have equivalent coCartesian sections over
every map to the base, compatibly with restriction.  So sections descend along the same maps.

## Main results

* `InfinityCat.MarkedPair.descends_iff_of_isEquivalenceOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {C K L S X Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}

/-- Maps over the base that keep coCartesian edges act on coCartesian sections. -/
theorem exists_sectionsOver_map {F : X ⟶ Y} (hF : F ≫ q = p)
    (hFc : ∀ a, IsCoCartesianEdge p a → IsCoCartesianEdge q (F.app _ a)) (v : K ⟶ S) :
    ∃ Φ : sectionsOver p v ⟶ sectionsOver q v, K ◁ Φ ≫ familyOver q v = familyOver p v ≫ F :=
  exists_hom_sectionsAt (familyOver p v ≫ F) (by rw [Category.assoc, hF, sectionFamily_comp])
    fun e y => hFc _ (isCoCartesianEdge_sectionFamily e y)

/-- Maps to the sections over a map are naturally equivalent when their families are so over the
base. -/
theorem areNaturallyEquivalent_of_familyOver [Quasicategory S] [InnerFibration q] {v : K ⟶ S}
    {f f' : L ⟶ sectionsOver q v}
    (h : AreNaturallyEquivalentOver q (K ◁ f ≫ familyOver q v) (K ◁ f' ≫ familyOver q v)) :
    AreNaturallyEquivalent f f' := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ v
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) pt
  rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left] at h
  have he := areNaturallyEquivalentOver_of_familyOf (f := f ≫ (sectionsAt q g pt).ι)
    (f' := f' ≫ (sectionsAt q g pt).ι)
    (by simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]) h
  obtain ⟨H, h₀, h₁, -, hH⟩ := he.exists_invertibleTransformation
  have hc := AreNaturallyEquivalent.comp_right ⟨H, h₀, h₁, hH⟩ (inv (sectionsAt q g pt).ι)
  simpa only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] using hc

/-- A natural equivalence over the base, at a family. -/
theorem areNaturallyEquivalentOver_precomp {F G : X ⟶ Y} (h : AreNaturallyEquivalentOver q F G)
    (a : K ⟶ X) : AreNaturallyEquivalentOver q (a ≫ F) (a ≫ G) := by
  obtain ⟨hq, H, h₀, h₁, hH, hi⟩ := h
  refine ⟨hq, a ▷ Δ[1] ≫ H, by rw [ι₀_comp_assoc, h₀], by rw [ι₁_comp_assoc, h₁],
    by rw [Category.assoc, hH, whiskerRight_fst_assoc, Category.assoc], fun k => ?_⟩
  rw [lift_whiskerRight_assoc, SSet.const_comp]
  exact hi _

variable [Quasicategory S]

/-- **Sections of equivalent coCartesian fibrations descend along the same maps.** -/
theorem descends_iff_of_isEquivalenceOver (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {e : X ⟶ Y} (h : IsEquivalenceOver p q e) {v : K ⟶ S}
    (r : C ⟶ K) : Descends p v r ↔ Descends q v r := by
  have := hp.1
  have := hq.1
  obtain ⟨he, hec, g, hg, hgc, hX, hY⟩ := CatTransfer.exists_inverse_preserving hp hq h
  have key : ∀ {K : SSet.{u}} (v : K ⟶ S), ∃ Φ : sectionsOver p v ⟶ sectionsOver q v,
      K ◁ Φ ≫ familyOver q v = familyOver p v ≫ e ∧ IsEquivalence Φ := fun {K} v => by
    obtain ⟨Φ, hΦ⟩ := exists_sectionsOver_map he hec v
    obtain ⟨Ψ, hΨ⟩ := exists_sectionsOver_map hg hgc v
    refine ⟨Φ, hΦ, quasicategory_sectionsOver hp.1 v, quasicategory_sectionsOver hq.1 v, Ψ,
      areNaturallyEquivalent_of_familyOver ?_, areNaturallyEquivalent_of_familyOver ?_⟩
    · have := areNaturallyEquivalentOver_precomp hX (familyOver p v)
      rwa [Category.comp_id, ← reassoc_of% hΦ, ← hΨ, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.id_comp (familyOver p v), ← MonoidalCategory.whiskerLeft_id] at this
    · have := areNaturallyEquivalentOver_precomp hY (familyOver q v)
      rwa [Category.comp_id, ← reassoc_of% hΨ, ← hΦ, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Category.id_comp (familyOver q v), ← MonoidalCategory.whiskerLeft_id] at this
  obtain ⟨Φ, hΦ, hΦe⟩ := key v
  obtain ⟨Φ', hΦ', hΦe'⟩ := key (r ≫ v)
  have sq : restriction p r rfl ≫ Φ' = Φ ≫ restriction q r rfl := sectionsAt_hom_ext (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, hΦ', reassoc_of% restriction_family r rfl,
      MonoidalCategory.whiskerLeft_comp_assoc, restriction_family r rfl, whisker_exchange_assoc,
      hΦ])
  rw [descends_iff_isEquivalence rfl, descends_iff_isEquivalence rfl]
  exact ⟨fun hr => hΦe.of_comp_left (sq ▸ hr.comp hΦe'),
    fun hr => hΦe'.of_comp_right (sq.symm ▸ hΦe.comp hr)⟩

end InfinityCat.MarkedPair

end

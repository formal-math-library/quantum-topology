import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Restrictions along homotopic maps

A homotopy between maps into `K` along which the map to the base is constant gives naturally
equivalent restrictions of coCartesian sections.  In particular sections descend along a map with
a section that is a homotopy inverse over the base, which is the case of a split cover.

## Main results

* `InfinityCat.MarkedPair.areNaturallyEquivalent_restriction`.
* `InfinityCat.MarkedPair.descends_iff_of_homotopy`.
* `InfinityCat.MarkedPair.descends_of_section`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.TwoCells (timesHomotopy lift_const_timesHomotopy)

namespace InfinityCat.MarkedPair

variable {X S B C K : SSet.{u}} {q : X ⟶ S} {u : C ⟶ S} {v : K ⟶ S}
  [Quasicategory S]

omit [Quasicategory S] in
/-- The inclusion of the sections over a map in all families of trivial parameters is an
isomorphism. -/
theorem isIso_sectionsOver_ι (q : X ⟶ S) (v : K ⟶ S) :
    IsIso (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι := by
  refine ⟨Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)),
    ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι,
    Category.assoc, Subcomplex.lift_ι, Category.comp_id, Category.id_comp]

/-- **Restrictions along homotopic maps are equivalent**, if the map to the base is constant
along the homotopy. -/
theorem areNaturallyEquivalent_restriction (hq : InnerFibration q) (H : C ⊗ Δ[1] ⟶ K)
    (hH : H ≫ v = fst _ _ ≫ u) {a b : C ⟶ K} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b)
    (ha : a ≫ v = u) (hb : b ≫ v = u) :
    AreNaturallyEquivalent (restriction q a ha) (restriction q b hb) := by
  have := hq
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  have := isIso_sectionsOver_ι q u
  let t₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let Y := sectionsOver q v
  obtain ⟨φ, hφ⟩ : ∃ φ : K ⊗ Y ⟶ X, sectionFamily q (fst K Δ[0] ≫ v) t₀ = φ := ⟨_, rfl⟩
  have hφq : φ ≫ q = fst _ _ ≫ v := by rw [← hφ, sectionFamily_comp, baseAt_fst]
  have hφe : ∀ (e : K _⦋1⦌) (y : Y _⦋0⦌), IsCoCartesianEdge q (φ.app _ (e, Y.σ 0 y)) :=
    fun e y => hφ ▸ isCoCartesianEdge_sectionFamily e y
  have hfam : ∀ (d : C ⟶ K) (hd : d ≫ v = u),
      d ▷ Y ≫ φ = MonoidalClosed.uncurry ((restriction q d hd ≫
        (sectionsAt q (fst C Δ[0] ≫ u) t₀).ι) ≫
          (coCartesianSections q (fst C Δ[0] ≫ u)).ι ≫ fst _ _) := fun d hd => by
    rw [← hφ, ← restriction_family d hd, Category.assoc]
    exact (MonoidalClosed.uncurry_natural_left _ _).symm
  have key : AreNaturallyEquivalent (restriction q a ha ≫ (sectionsAt q (fst C Δ[0] ≫ u) t₀).ι)
      (restriction q b hb ≫ (sectionsAt q (fst C Δ[0] ≫ u) t₀).ι) := by
    refine areNaturallyEquivalent_coCartesianSections (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (timesHomotopy H Y ≫ φ) ?_ ?_ ?_ fun y => ?_
    · refine Eq.trans ?_ (hfam a ha)
      rw [← Category.assoc, ← h₀]
      exact congrArg (· ≫ φ) (lift_const_timesHomotopy _ _ _)
    · refine Eq.trans ?_ (hfam b hb)
      rw [← Category.assoc, ← h₁]
      exact congrArg (· ≫ φ) (lift_const_timesHomotopy _ _ _)
    · rw [Category.assoc, hφq, timesHomotopy, lift_fst_assoc, Category.assoc, hH, lift_fst_assoc,
        Category.assoc, whiskerLeft_fst_assoc]
    · have hc := isCoCartesianEdge_component_timesHomotopy (q := q) φ H hφe y
      have hcq : (lift (SSet.const y) (𝟙 Δ[1]) ≫ timesHomotopy H Y ≫ φ) ≫ q =
          SSet.const (u.app _ y.1) := by
        rw [Category.assoc, Category.assoc, hφq, timesHomotopy, lift_fst_assoc, Category.assoc,
          hH, lift_fst_assoc]
        ext Δ x
        exact NatTrans.naturality_apply u _ y.1
      obtain ⟨J⟩ := hc.invStruct_of_degenerate (s := u.app _ y.1)
        ((SSet.yonedaEquiv_comp _ _).symm.trans
          ((congrArg (fun f => SSet.yonedaEquiv f) hcq).trans
            (const_app_one (A := (Δ[1] : SSet.{u})) _ (stdSimplex.objEquiv.symm (𝟙 _)))))
      exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  have h := key.comp_right (inv (sectionsAt q (fst C Δ[0] ≫ u) t₀).ι)
  rwa [Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.comp_id] at h

/-- Descent is invariant under homotopies along which the map to the base is constant. -/
theorem descends_iff_of_homotopy (hq : InnerFibration q) (H : C ⊗ Δ[1] ⟶ K)
    (hH : H ≫ v = fst _ _ ≫ u) {a b : C ⟶ K} (h₀ : ι₀ ≫ H = a) (h₁ : ι₁ ≫ H = b)
    (ha : a ≫ v = u) (hb : b ≫ v = u) : Descends q v a ↔ Descends q v b := by
  have := quasicategory_sectionsOver hq u
  rw [descends_iff_isEquivalence ha, descends_iff_isEquivalence hb]
  have h := areNaturallyEquivalent_restriction hq H hH h₀ h₁ ha hb
  exact ⟨fun hF => hF.of_areNaturallyEquivalent h, fun hF => hF.of_areNaturallyEquivalent h.symm⟩

omit [Quasicategory S] in
/-- Restriction along the identity is the identity. -/
theorem restriction_id (q : X ⟶ S) (v : K ⟶ S) : restriction q (𝟙 K) (Category.id_comp v) = 𝟙 _ := by
  refine sectionsAt_hom_ext ?_
  rw [restriction_family, id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id,
    Category.id_comp]

omit [Quasicategory S] in
/-- Sections descend along the identity. -/
theorem descends_id (hq : InnerFibration q) (v : K ⟶ S) : Descends q v (𝟙 K) := by
  have := quasicategory_sectionsOver hq v
  rw [descends_iff_isEquivalence (Category.id_comp v), restriction_id]
  exact isEquivalence_of_isIso _

omit [Quasicategory S] in
/-- Sections descend along an isomorphism. -/
theorem descends_of_isIso (hq : InnerFibration q) (r : C ⟶ K) [IsIso r] : Descends q v r := by
  have hr : inv r ≫ r ≫ v = v := by rw [IsIso.inv_hom_id_assoc]
  have := quasicategory_sectionsOver hq v
  have : IsIso (restriction q r (rfl : r ≫ v = r ≫ v)) := by
    refine ⟨restriction q (inv r) hr, ?_, ?_⟩
    · rw [restriction_comp]
      simp only [IsIso.inv_hom_id]
      exact restriction_id q v
    · rw [restriction_comp hr rfl]
      simp only [IsIso.hom_inv_id]
      exact restriction_id q (r ≫ v)
  exact isEquivalence_of_isIso _

omit [Quasicategory S] in
/-- Sections descend along a map `r` with a section `s` if restriction along `r ≫ s` is
equivalent to the identity. -/
theorem descends_of_section_of_equivalent (hq : InnerFibration q) (r : B ⟶ K) (s : K ⟶ B)
    (hsr : s ≫ r = 𝟙 K) (hrs : (r ≫ s) ≫ r ≫ v = r ≫ v)
    (h : AreNaturallyEquivalent (restriction q (r ≫ s) hrs) (𝟙 (sectionsOver q (r ≫ v)))) :
    Descends q v r := by
  have := quasicategory_sectionsOver hq v
  have := quasicategory_sectionsOver hq (r ≫ v)
  have hsv : s ≫ r ≫ v = v := by rw [← Category.assoc, hsr, Category.id_comp]
  refine ⟨inferInstance, inferInstance, restriction q s hsv, ?_, ?_⟩
  · rw [restriction_comp]
    convert areNaturallyEquivalent_refl (𝟙 (sectionsOver q v)) using 1
    exact (restriction_id q v) ▸ (by congr 1)
  · rw [restriction_comp hsv rfl]
    exact h

/-- **The split case.** Sections descend along a map `r` with a section `s` such that `r ≫ s` is
linked to the identity by homotopies `id ⟶ m ⟵ r ≫ s` along which the map to the base is
constant. -/
theorem descends_of_section (hq : InnerFibration q) (r : B ⟶ K) (s : K ⟶ B) (hsr : s ≫ r = 𝟙 K)
    (m : B ⟶ B) (H H' : B ⊗ Δ[1] ⟶ B) (hH : H ≫ r ≫ v = fst _ _ ≫ r ≫ v)
    (hH' : H' ≫ r ≫ v = fst _ _ ≫ r ≫ v) (h₀ : ι₀ ≫ H = 𝟙 B) (h₁ : ι₁ ≫ H = m)
    (h₀' : ι₀ ≫ H' = r ≫ s) (h₁' : ι₁ ≫ H' = m) : Descends q v r := by
  have hm : m ≫ r ≫ v = r ≫ v := by rw [← h₁, Category.assoc, hH, ι₁_fst_assoc]
  have hrs : (r ≫ s) ≫ r ≫ v = r ≫ v := by
    rw [Category.assoc, ← Category.assoc s, hsr, Category.id_comp]
  have := quasicategory_sectionsOver hq (r ≫ v)
  refine descends_of_section_of_equivalent hq r s hsr hrs ?_
  have h := (areNaturallyEquivalent_restriction hq H' hH' h₀' h₁' hrs hm).trans
    (areNaturallyEquivalent_restriction hq H hH h₀ h₁ (Category.id_comp _) hm).symm
  rwa [restriction_id] at h

/-- The split case with homotopies `id ⟵ m ⟶ r ≫ s`. -/
theorem descends_of_section_of_span (hq : InnerFibration q) (r : B ⟶ K) (s : K ⟶ B)
    (hsr : s ≫ r = 𝟙 K) (m : B ⟶ B) (H H' : B ⊗ Δ[1] ⟶ B)
    (hH : H ≫ r ≫ v = fst _ _ ≫ r ≫ v) (hH' : H' ≫ r ≫ v = fst _ _ ≫ r ≫ v)
    (h₀ : ι₀ ≫ H = m) (h₁ : ι₁ ≫ H = 𝟙 B) (h₀' : ι₀ ≫ H' = m) (h₁' : ι₁ ≫ H' = r ≫ s) :
    Descends q v r := by
  have hm : m ≫ r ≫ v = r ≫ v := by rw [← h₀, Category.assoc, hH, ι₀_fst_assoc]
  have hrs : (r ≫ s) ≫ r ≫ v = r ≫ v := by
    rw [Category.assoc, ← Category.assoc s, hsr, Category.id_comp]
  have := quasicategory_sectionsOver hq (r ≫ v)
  refine descends_of_section_of_equivalent hq r s hsr hrs ?_
  have h := (areNaturallyEquivalent_restriction hq H' hH' h₀' h₁' hm hrs).symm.trans
    (areNaturallyEquivalent_restriction hq H hH h₀ h₁ hm (Category.id_comp _))
  rwa [restriction_id] at h

end InfinityCat.MarkedPair

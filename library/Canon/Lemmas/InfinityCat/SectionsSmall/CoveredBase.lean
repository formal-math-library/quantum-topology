import Canon.Lemmas.InfinityCat.AugmentedSections
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.LeftSectionsUnion
import Canon.Lemmas.InfinityCat.MarkedDescent.Restriction
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackSmall
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance

/-!
# Small fillers of coCartesian sections over a covered base

The coCartesian sections of a coCartesian fibration over a base with a strongly initial vertex
have small fillers when the fibre there has.  Over the union of two simplicial subsets they form
the pullback of those over the two parts along those over the intersection, with restrictions
inner fibrations, so they have small fillers when these three have; and small fillers pass to
the base along maps along which sections descend.  So a base covered, up to descent, by finitely
many parts with initial vertices and good intersections has sections with small fillers.

## Main results

* `InfinityCat.MarkedPair.hasSmallFillers_sectionsOver_of_isStronglyInitial`
* `InfinityCat.MarkedPair.hasSmallFillers_sectionsOver_of_sup_eq_top`
* `InfinityCat.MarkedPair.Descends.hasSmallFillers_sectionsOver`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.MarkedPair

variable {X S K C : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

/-- Small fillers of sections pass back along a map along which sections descend. -/
theorem Descends.hasSmallFillers_sectionsOver {r : C ⟶ K} (h : Descends q v r)
    (hC : HasSmallFillers.{w} (sectionsOver q (r ≫ v))) :
    HasSmallFillers.{w} (sectionsOver q v) :=
  hC.of_isEquivalence h

variable [Quasicategory S]

/-- The coCartesian sections over a base with a strongly initial vertex have small fillers when
the fibre over its image has. -/
theorem hasSmallFillers_sectionsOver_of_isStronglyInitial (hq : IsCoCartesianFibration q)
    {x : K _⦋0⦌} (hx : IsStronglyInitial x)
    (hfib : HasSmallFillers.{w} (fibre q (v.app _ x) : SSet.{u})) :
    HasSmallFillers.{w} (sectionsOver q v) := by
  have := hq.1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ v
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have : Quasicategory (fibre q (v.app _ x) : SSet.{u}) := inferInstance
  have hb : lift (SSet.const x) (𝟙 (Δ[0] : SSet.{u})) ≫ g = SSet.const (v.app _ x) := by
    rw [lift_fst_assoc, const_comp]
  obtain ⟨e, -, -, he⟩ := hq.exists_evaluation_trivialFibration_of_isStronglyInitial hx
    (g := g) (t := (fibre q (v.app _ x)).ι)
    (π := stdSimplex.isTerminalObj₀.from (fibre q (v.app _ x) : SSet.{u}))
    (by
      rw [hb]
      exact isPullback_fibre_point q _)
  have hsec : HasSmallFillers.{w} (coCartesianSections q g : SSet.{u}) :=
    hfib.of_isEquivalence (isEquivalence_of_trivialFibration e fun n =>
      he _ (MorphismProperty.monomorphisms.infer_property _))
  have := isIso_fibre_ι_point (coCartesianSectionsProj q g) (stdSimplex.obj₀Equiv.symm 0)
  exact HasSmallFillers.of_iso (asIso (sectionsAt q g (stdSimplex.obj₀Equiv.symm 0)).ι) hsec

omit [Quasicategory S] in
/-- **Sections over a union are pairs of sections over the parts that agree on the
intersection.** -/
theorem isPullback_restriction_of_sup_eq_top {A B : K.Subcomplex} (hAB : A ⊔ B = ⊤) :
    IsPullback (restriction q A.ι (rfl : A.ι ≫ v = _)) (restriction q B.ι (rfl : B.ι ≫ v = _))
      (restriction q (Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (show _ ≫ A.ι ≫ v = (A ⊓ B).ι ≫ v by rw [← Category.assoc, Subcomplex.homOfLE_ι]))
      (restriction q (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
        (show _ ≫ B.ι ≫ v = (A ⊓ B).ι ≫ v by rw [← Category.assoc, Subcomplex.homOfLE_ι])) := by
  refine IsPullback.mk' ?_ (fun L a b h₁ h₂ => ?_) fun L a b hab => ?_
  · refine sectionsAt_hom_ext ?_
    rw [whiskerLeft_comp_sectionFamily (restriction_family A.ι rfl) (restriction_family _ _),
      whiskerLeft_comp_sectionFamily (restriction_family B.ι rfl) (restriction_family _ _),
      Subcomplex.homOfLE_ι, Subcomplex.homOfLE_ι]
  · refine sectionsAt_hom_ext ((SSet.Subcomplex.isPushout_whiskerRight_union hAB L).hom_ext ?_ ?_)
    · have h := congrArg (fun φ => (A : SSet.{u}) ◁ φ ≫ sectionFamily q _ _) h₁
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family] at h
      rw [whisker_exchange_assoc, whisker_exchange_assoc] at h
      exact h
    · have h := congrArg (fun φ => (B : SSet.{u}) ◁ φ ≫ sectionFamily q _ _) h₂
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family] at h
      rw [whisker_exchange_assoc, whisker_exchange_assoc] at h
      exact h
  · have h := congrArg (fun φ => ((A ⊓ B : K.Subcomplex) : SSet.{u}) ◁ φ ≫ sectionFamily q _ _) hab
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family] at h
    rw [whisker_exchange_assoc, whisker_exchange_assoc] at h
    have sq := SSet.Subcomplex.isPushout_whiskerRight_union hAB L
    let l := sq.desc ((A : SSet.{u}) ◁ a ≫ sectionFamily q _ _)
      ((B : SSet.{u}) ◁ b ≫ sectionFamily q _ _) h
    obtain ⟨z, hz⟩ := exists_hom_sectionsAt (q := q) (g := fst K (Δ[0] : SSet.{u}) ≫ v)
      (t := stdSimplex.obj₀Equiv.symm 0) l
      (sq.hom_ext (by
          rw [sq.inl_desc_assoc, Category.assoc, sectionFamily_comp, baseAt_fst,
            baseAt_fst, whiskerLeft_fst_assoc, whiskerRight_fst_assoc])
        (by
          rw [sq.inr_desc_assoc, Category.assoc, sectionFamily_comp, baseAt_fst,
            baseAt_fst, whiskerLeft_fst_assoc, whiskerRight_fst_assoc]))
      (fun e y => by
        have he : e ∈ (A ⊔ B).obj (op ⦋1⦌) := hAB ▸ Set.mem_univ _
        rcases he with he | he
        · exact (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sq.inl_desc _ _ h) (op ⦋1⦌))
            ((⟨e, he⟩, L.σ 0 y) : ((A : SSet.{u}) ⊗ L) _⦋1⦌))).mpr
              (by
                have h' := isCoCartesianEdge_sectionFamily (q := q)
                  (g := fst (A : SSet.{u}) (Δ[0] : SSet.{u}) ≫ A.ι ≫ v)
                  (t := stdSimplex.obj₀Equiv.symm 0) ⟨e, he⟩ (a.app _ y)
                rw [← σ_naturality_apply] at h'
                exact h')
        · exact (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom
            (NatTrans.congr_app (sq.inr_desc _ _ h) (op ⦋1⦌))
            ((⟨e, he⟩, L.σ 0 y) : ((B : SSet.{u}) ⊗ L) _⦋1⦌))).mpr
              (by
                have h' := isCoCartesianEdge_sectionFamily (q := q)
                  (g := fst (B : SSet.{u}) (Δ[0] : SSet.{u}) ≫ B.ι ≫ v)
                  (t := stdSimplex.obj₀Equiv.symm 0) ⟨e, he⟩ (b.app _ y)
                rw [← σ_naturality_apply] at h'
                exact h'))
    refine ⟨z, sectionsAt_hom_ext ?_, sectionsAt_hom_ext ?_⟩
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family,
        whisker_exchange_assoc, hz, sq.inl_desc]
    · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, restriction_family,
        whisker_exchange_assoc, hz, sq.inr_desc]

omit [Quasicategory S] in
/-- **Small fillers of sections over a union of two parts**, from those of the sections over the
parts and over their intersection. -/
theorem hasSmallFillers_sectionsOver_of_sup_eq_top [InnerFibration q]
    {A B : K.Subcomplex} (hAB : A ⊔ B = ⊤)
    (hA : HasSmallFillers.{w} (sectionsOver q (A.ι ≫ v)))
    (hB : HasSmallFillers.{w} (sectionsOver q (B.ι ≫ v)))
    (hI : HasSmallFillers.{w} (sectionsOver q ((A ⊓ B).ι ≫ v))) :
    HasSmallFillers.{w} (sectionsOver q v) := by
  have := quasicategory_sectionsOver (q := q) inferInstance (A.ι ≫ v)
  have := quasicategory_sectionsOver (q := q) inferInstance (B.ι ≫ v)
  have := quasicategory_sectionsOver (q := q) inferInstance ((A ⊓ B).ι ≫ v)
  have : Mono (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) :=
    mono_of_mono_fac (Subcomplex.homOfLE_ι _)
  have := innerFibration_restrict (q := q) (g := fst (B : SSet.{u}) (Δ[0] : SSet.{u}) ≫ B.ι ≫ v)
    (g' := fst ((A ⊓ B : K.Subcomplex) : SSet.{u}) (Δ[0] : SSet.{u}) ≫ (A ⊓ B).ι ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0)
    (by rw [whiskerRight_fst_assoc, ← Category.assoc (Subcomplex.homOfLE _),
      Subcomplex.homOfLE_ι])
    (restriction_family (Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (by rw [← Category.assoc, Subcomplex.homOfLE_ι]))
  exact HasSmallFillers.of_isPullback (isPullback_restriction_of_sup_eq_top hAB) hA hB hI

end InfinityCat.MarkedPair

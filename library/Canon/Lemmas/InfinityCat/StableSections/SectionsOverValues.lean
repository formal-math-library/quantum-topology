import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Colimits and equivalences of sections over a map to the base, by values

For a coCartesian fibration with colimits of a shape in the fibres, kept by transports, the
coCartesian sections over a map to the base have these colimits, computed value by value, so that
restriction preserves them and conditions on values closed under colimits in the fibres are closed
under colimits.  A morphism of sections with invertible values is invertible.

## Main definitions and results

* `InfinityCat.MarkedPair.sectionsOverValue`: the value at a vertex.
* `InfinityCat.MarkedPair.hasColimitsOfShape_sectionsOver`,
  `InfinityCat.MarkedPair.isColimitCocone_sectionsOver_iff`: colimits.
* `InfinityCat.MarkedPair.isInvertibleEdge_sectionsOver`: values detect invertibility.
* `InfinityCat.MarkedPair.preservesColimitsOfShape_restriction`: restriction preserves colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K C L : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S}

variable (q v) in
/-- The value of sections over `v` at a vertex. -/
def sectionsOverValue (c : K _⦋0⦌) :
    sectionsOver q v ⟶ (fibre q (v.app _ c) : SSet.{u}) :=
  Subcomplex.lift
    (lift (SSet.const c) (𝟙 _) ≫
      sectionsAt.family q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0))
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, InfinityCat.sectionsAt.family_comp, lift_fst_assoc, const_comp]
      exact congrArg SSet.const (congrArg (fun φ : K ⟶ S => φ.app (op ⦋0⦌) c) (baseAt_fst v))))

/-- The value of a section, as a vertex. -/
theorem sectionsOverValue_app_val (c : K _⦋0⦌) (a : (sectionsOver q v) _⦋0⦌) :
    ((sectionsOverValue q v c).app _ a).1 =
      (sectionsAt.value q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) a).app _ c :=
  congrArg ((sectionsAt.family q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).app (op ⦋0⦌))
    (Prod.ext (const_app_vertex c a) (const_app_vertex a c).symm)

/-- The values are those of the coCartesian sections. -/
theorem sectionsOverValue_comp_ι (c : K _⦋0⦌) :
    sectionsOverValue q v c ≫ (fibre q (v.app _ c)).ι =
      (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι ≫
        coCartesianSectionsEval q (fst K Δ[0] ≫ v) c := by
  rw [sectionsOverValue, Subcomplex.lift_ι, coCartesianSectionsEval, comp_lift_assoc,
    Category.comp_id, comp_const, sectionsAt.family, lift_whiskerLeft_assoc, Category.id_comp]

/-- The values of restrictions. -/
theorem restriction_comp_sectionsOverValue_ι (r : C ⟶ K) (c : C _⦋0⦌) :
    restriction q r (rfl : r ≫ v = r ≫ v) ≫ sectionsOverValue q (r ≫ v) c ≫ (fibre q _).ι =
      sectionsOverValue q v (r.app _ c) ≫ (fibre q _).ι := by
  simp only [sectionsOverValue, Subcomplex.lift_ι]
  have h : ∀ {A B : SSet.{u}} (F : A ⟶ B), F ≫ lift (SSet.const c) (𝟙 B) =
      lift (SSet.const c : A ⟶ C) (𝟙 A) ≫ C ◁ F := fun F => by
    rw [comp_lift, comp_const, lift_whiskerLeft, Category.id_comp, Category.comp_id]
  rw [reassoc_of% h (restriction q r (rfl : r ≫ v = r ≫ v))]
  have hr : C ◁ restriction q r (rfl : r ≫ v = r ≫ v) ≫
      sectionsAt.family q (fst C Δ[0] ≫ r ≫ v) (stdSimplex.obj₀Equiv.symm 0) =
        r ▷ _ ≫ sectionsAt.family q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0) := by
    simp only [sectionsAt.family, InfinityCat.sectionFamily, ← MonoidalClosed.uncurry_natural_left]
    exact restriction_family r rfl
  rw [hr, lift_whiskerRight_assoc, const_comp]

variable [Quasicategory S]

/-- **Values detect invertibility of morphisms of sections.** -/
theorem isInvertibleEdge_sectionsOver (hq : InnerFibration q) {a b : (sectionsOver q v) _⦋0⦌}
    (e : Edge a b) (he : ∀ c, IsInvertibleEdge (e.map (sectionsOverValue q v c))) :
    IsInvertibleEdge e := by
  have := isIso_sectionsOver_ι q v
  let ψ : sectionsOver q v ≅ (fullSections q v {s | ∀ e : K _⦋1⦌,
      IsCoCartesianEdge q (((homVertexEquiv K X).symm s).app _ e)} : SSet.{u}) :=
    asIso (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι ≪≫
      (fullSectionsIsoCoCartesianSections q v).symm
  have hv : ∀ c, ψ.hom ≫ fullSectionsValue q v _ c = sectionsOverValue q v c := fun c => by
    rw [← cancel_mono (fibre q (v.app _ c)).ι, sectionsOverValue_comp_ι]
    rfl
  have h : IsInvertibleEdge (e.map ψ.hom) := isInvertibleEdge_fullSections _ fun c =>
    isInvertibleEdge_of_edge_eq (f := e.map (sectionsOverValue q v c))
      (congrArg (fun φ : sectionsOver q v ⟶ _ => φ.app (op ⦋1⦌) e.edge) (hv c).symm) (he c)
  exact isInvertibleEdge_of_edge_eq (f := (e.map ψ.hom).map ψ.inv)
    (Iso.hom_inv_id_app_apply ψ (op ⦋1⦌) e.edge) (h.map ψ.inv)

variable (hq : IsCoCartesianFibration q)
  (hcol : ∀ s, HasColimitsOfShape L (fibre q s : SSet.{u}))
  (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
    PreservesColimitsOfShape L F)

include hq hcol hF

/-- **Sections over a map have the colimits of the fibres.** -/
theorem hasColimitsOfShape_sectionsOver (v : K ⟶ S) :
    HasColimitsOfShape L (sectionsOver q v) :=
  have := isIso_sectionsOver_ι q v
  HasColimitsOfShape.of_iso
    (asIso (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι).symm
    (hasColimitsOfShape_coCartesianSections hq rfl hcol hF)

/-- **Colimits of sections are detected by values.** -/
theorem isColimitCocone_sectionsOver_iff {h : L ⊗ Δ[1] ⟶ sectionsOver q v}
    {x : (sectionsOver q v) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x) :
    IsColimitCocone h x ↔ ∀ c, IsColimitCocone (h ≫ sectionsOverValue q v c)
      ((sectionsOverValue q v c).app _ x) := by
  have := isIso_sectionsOver_ι q v
  let j := (sectionsAt q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)).ι
  have hev : ∀ c, j ≫ (inv j ≫ sectionsOverValue q v c) = sectionsOverValue q v c :=
    fun c => IsIso.hom_inv_id_assoc j _
  rw [← isColimitCocone_comp_iso_iff j h x,
    isColimitCocone_coCartesianSections_iff hq rfl hcol hF
      (fun c => inv j ≫ sectionsOverValue q v c)
      (fun c => by rw [Category.assoc, sectionsOverValue_comp_ι, IsIso.inv_hom_id_assoc])
      (ι₁_comp_comp_eq_const j hx)]
  refine forall_congr' fun c => ?_
  rw [← NatTrans.comp_app_apply, Category.assoc, hev]

/-- **Restriction preserves colimits.** -/
theorem preservesColimitsOfShape_restriction {u : C ⟶ S} (r : C ⟶ K) (h : r ≫ v = u) :
    PreservesColimitsOfShape L (restriction q r h) := by
  subst h
  intro g x hg
  refine (isColimitCocone_sectionsOver_iff hq hcol hF (ι₁_comp_comp_eq_const _ hg.1)).2 fun c => ?_
  rw [Category.assoc, ← NatTrans.comp_app_apply,
    show restriction q r (rfl : r ≫ v = r ≫ v) ≫ sectionsOverValue q (r ≫ v) c =
      sectionsOverValue q v (r.app _ c) from by
        exact (cancel_mono (fibre q ((r ≫ v).app _ c)).ι).1
          ((Category.assoc _ _ _).trans (restriction_comp_sectionsOverValue_ι r c))]
  exact (isColimitCocone_sectionsOver_iff hq hcol hF hg.1).1 hg (r.app _ c)

/-- **Conditions on values closed under colimits of the fibres** are closed under colimits. -/
theorem value_mem_of_isColimitCocone (P : K _⦋0⦌ → Set (X _⦋0⦌))
    (hP : ∀ (c : K _⦋0⦌) (h : L ⊗ Δ[1] ⟶ (fibre q (v.app _ c) : SSet.{u}))
      (x : (fibre q (v.app _ c) : SSet.{u}) _⦋0⦌), IsColimitCocone h x →
      (∀ l, ((ι₀ ≫ h).app _ l).1 ∈ P c) → x.1 ∈ P c)
    {h : L ⊗ Δ[1] ⟶ sectionsOver q v} {x : (sectionsOver q v) _⦋0⦌} (hh : IsColimitCocone h x)
    (hl : ∀ l c, (sectionsAt.value q _ _ ((ι₀ ≫ h).app _ l)).app _ c ∈ P c) (c : K _⦋0⦌) :
    (sectionsAt.value q _ _ x).app _ c ∈ P c := by
  rw [← sectionsOverValue_app_val]
  refine hP c _ _ ((isColimitCocone_sectionsOver_iff hq hcol hF hh.1).1 hh c) fun l => ?_
  rw [← Category.assoc, NatTrans.comp_app_apply, sectionsOverValue_app_val]
  exact hl l c

end InfinityCat.MarkedPair

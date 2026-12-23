import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.MarkedDescent.ValuedSections
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionMappingSpaces
import Canon.Lemmas.InfinityCat.StableSections.SectionsOverValues

/-!
# Sections over a map, given by maps and cylinders

A map over `v` that sends all edges to coCartesian ones is the value of a section over `v`, and a
vertical cylinder between two of them gives an edge of sections.  Restriction composes values
of simplices.

## Main results

* `InfinityCat.MarkedPair.exists_section_of_value`,
  `InfinityCat.MarkedPair.exists_edge_of_cylinder`;
* `InfinityCat.MarkedPair.sectionsOverValue_restriction`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.MarkedPair

variable {E S K C L : SSet.{u}} {q : E ⟶ S} {v : K ⟶ S} {u : C ⟶ S}

/-- A section is determined by its value. -/
theorem eq_of_value_eq {a b : (sectionsOver q v) _⦋0⦌}
    (h : sectionsAt.value q _ _ a = sectionsAt.value q _ _ b) : a = b := by
  have hs : (SSet.const a : Δ[0] ⟶ sectionsOver q v) = SSet.const b :=
    sectionsAt.hom_ext (by
      rw [sectionsAt.whiskerLeft_const_family, sectionsAt.whiskerLeft_const_family, h])
  have := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ sectionsOver q v =>
    f.app _ (stdSimplex.obj₀Equiv.symm 0)) hs
  exact (const_app_vertex a _).symm.trans (this.trans (const_app_vertex _ _))

/-- A map over `v` with coCartesian edges is the value of a section. -/
theorem exists_section_of_value (l : K ⟶ E) (hl : l ≫ q = v)
    (hle : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (l.app _ e)) :
    ∃ a : (sectionsOver q v) _⦋0⦌, sectionsAt.value q _ _ a = l := by
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := q) (G := fst K (Δ[0] : SSet.{u}) ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) (fst K (Δ[0] : SSet.{u}) ≫ l)
    (by rw [Category.assoc, hl, sectionsAt.base, lift_fst_assoc, Category.id_comp])
    (fun y e => by rw [lift_fst_assoc, Category.id_comp]; exact hle e)
  refine ⟨h.app _ (stdSimplex.obj₀Equiv.symm 0), ?_⟩
  have e := congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) hh
  rw [lift_whiskerLeft_assoc, const_comp, lift_fst_assoc, Category.id_comp] at e
  exact e

/-- A vertical cylinder between values is the cylinder of an edge of sections. -/
theorem exists_edge_of_cylinder (l : K ⊗ Δ[1] ⟶ E) (hl : l ≫ q = fst _ _ ≫ v)
    {a b : (sectionsOver q v) _⦋0⦌} (ha : ι₀ ≫ l = sectionsAt.value q _ _ a)
    (hb : ι₁ ≫ l = sectionsAt.value q _ _ b) :
    ∃ e : Edge a b, sectionsAt.cylinder e = l := by
  obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := q) (G := fst K (Δ[0] : SSet.{u}) ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) l
    (by rw [hl, sectionsAt.base, lift_fst_assoc, Category.id_comp])
    (fun y e => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases i
      · exact cast (congrArg (fun f : K ⟶ E => IsCoCartesianEdge q (f.app (op ⦋1⦌) e)) ha.symm)
          (sectionsAt.isCoCartesianEdge_value a e)
      · exact cast (congrArg (fun f : K ⟶ E => IsCoCartesianEdge q (f.app (op ⦋1⦌) e)) hb.symm)
          (sectionsAt.isCoCartesianEdge_value b e))
  have hv : ∀ i, sectionsAt.value q _ _ (h.app _ (stdSimplex.obj₀Equiv.symm i)) =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l := fun i => by
    refine Eq.symm ((congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ ·)
      hh.symm).trans ?_)
    rw [lift_whiskerLeft_assoc, const_comp]
  have h₀ : h.app _ (stdSimplex.obj₀Equiv.symm 0) = a := eq_of_value_eq ((hv 0).trans ha)
  have h₁ : h.app _ (stdSimplex.obj₀Equiv.symm 1) = b := eq_of_value_eq ((hv 1).trans hb)
  have he : ∀ i, h.app _ (stdSimplex.obj₀Equiv.symm i) =
      (SSet.yonedaEquiv.symm (SSet.yonedaEquiv h)).app _ (stdSimplex.obj₀Equiv.symm i) :=
    fun i => by
    rw [Equiv.symm_apply_apply]
  refine ⟨Edge.mk (SSet.yonedaEquiv h)
    ((yonedaEquiv_symm_app_zero _).symm.trans ((he 0).symm.trans h₀))
    ((yonedaEquiv_symm_app_one _).symm.trans ((he 1).symm.trans h₁)), ?_⟩
  exact Eq.trans (congrArg (fun f => K ◁ f ≫ sectionsAt.family q _ _)
    (Equiv.symm_apply_apply SSet.yonedaEquiv h)) hh

/-- The values of a restriction of simplices. -/
theorem sectionsOverValue_restriction (r : C ⟶ K) (h : r ≫ v = u) (c : C _⦋0⦌)
    {d : SimplexCategoryᵒᵖ} (z : (sectionsOver q v).obj d) :
    ((sectionsOverValue q u c).app d ((restriction q r h).app d z)).1 =
      ((sectionsOverValue q v (r.app _ c)).app d z).1 := by
  subst h
  have e := ConcreteCategory.congr_hom
    (NatTrans.congr_app (restriction_comp_sectionsOverValue_ι (q := q) (v := v) r c) d) z
  generalize restriction q r (rfl : r ≫ v = r ≫ v) = F at e ⊢
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
  exact e

/-- The value of an edge at a vertex is the component of its cylinder. -/
theorem sectionsOverValue_app_edge {a b : (sectionsOver q v) _⦋0⦌} (e : Edge a b) (c : K _⦋0⦌) :
    ((sectionsOverValue q v c).app _ e.edge).1 =
      SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ sectionsAt.cylinder e) := by
  rw [sectionsAt.cylinder, lift_whiskerLeft_assoc, Category.id_comp]
  have h : (lift (SSet.const c) (SSet.yonedaEquiv.symm e.edge) : (Δ[1] : SSet.{u}) ⟶ _) =
      SSet.yonedaEquiv.symm e.edge ≫ lift (SSet.const c) (𝟙 _) := by
    rw [comp_lift, comp_const, Category.comp_id]
  rw [h, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

end InfinityCat.MarkedPair

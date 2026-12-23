import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.SectionPrecomposition
import Canon.Lemmas.InfinityCat.VerticalPrecomposition

/-!
# Composition of sections of arrows is composition of morphisms of sections

For coCartesian sections, a composite of two sections of vertical arrows is a composite of the
morphisms of sections they give, in the homotopy category.

## Main results

* `InfinityCat.sectionsAt.homMk_comp_of_isComposite`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.sectionsAt

variable {K B E T : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}
  {x y w : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- The cylinder of a section of arrows is that of its edge. -/
theorem cylinder_eq_of_isSectionOf {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}
    {m : K ⟶ sectionArrows q (value q G t a) (value q G t b)} {e : Edge a b}
    (hm : IsSectionOf m e) : sectionArrows.cylinder m = cylinder e := by
  rw [sectionArrows.cylinder, hm.2, SymmetricCategory.symmetry_assoc]

/-- **A composite of sections of arrows is a composite in the homotopy category.** -/
theorem homMk_comp_of_isComposite {e : Edge x y} {e' : Edge y w} {d : Edge x w}
    {m : K ⟶ sectionArrows q (value q G t x) (value q G t y)}
    {m' : K ⟶ sectionArrows q (value q G t y) (value q G t w)}
    {r : K ⟶ sectionArrows q (value q G t x) (value q G t w)} (hm : IsSectionOf m e)
    (hm' : IsSectionOf m' e') (hr : IsSectionOf r d) (h : sectionArrows.IsComposite m m' r) :
    Truncated.HomotopyCategory.homMk e.toTruncated ≫
        Truncated.HomotopyCategory.homMk e'.toTruncated =
      Truncated.HomotopyCategory.homMk d.toTruncated := by
  obtain ⟨l, hlq, h₂, h₀, h₁⟩ := h.exists_prism
  rw [cylinder_eq_of_isSectionOf hm] at h₂
  rw [cylinder_eq_of_isSectionOf hm'] at h₀
  rw [cylinder_eq_of_isSectionOf hr] at h₁
  obtain ⟨φ, hφ⟩ := exists_lift (q := q) (G := G) (t := t) l
    (by rw [hlq, reassoc_of% hm.1, value_comp])
    (fun v e'' => by
      obtain ⟨z, hz⟩ := forall_lift_const_two (R := fun g => ∃ z, g = value q G t z) l
        ⟨x, by rw [h₁, ι₀_cylinder]⟩ ⟨y, by rw [h₂, ι₁_cylinder]⟩ ⟨w, by rw [h₁, ι₁_cylinder]⟩ v
      rw [hz]
      exact isCoCartesianEdge_value z e'')
  have hface : ∀ (i : Fin 3) {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌} (d' : Edge a b),
      (K ◁ stdSimplex.δ i) ≫ l = cylinder d' →
      (sectionsAt q G t : SSet.{u}).δ i (SSet.yonedaEquiv φ) = d'.edge := fun i a b d' hd => by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    exact edge_eq d' (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, hd])
  exact Truncated.HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := e') (e₀₂ := d) (SSet.yonedaEquiv φ)
      (hface 2 _ h₂) (hface 0 _ h₀) (hface 1 _ h₁)).toTruncated

end InfinityCat.sectionsAt

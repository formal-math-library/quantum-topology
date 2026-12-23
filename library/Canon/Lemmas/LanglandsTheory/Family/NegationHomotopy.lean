import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.NegationTransport

/-!
# Negation by loops along homotopic maps

A section of the modules over a map to algebras has values at the points of any space over it.  A
loop of such a space negates the values along one map exactly when it negates those along a map
homotopic to it over the base.

## Main results

* `LanglandsTheory.sectionValue`, `LanglandsTheory.sectionValue_restriction`: the values of a section.
* `LanglandsTheory.isNegationEdge_iff_of_homotopy`: negation along homotopic maps.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.MarkedPair
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory

section Values

variable {X S C K : SSet.{u}} {q : X ⟶ S}

/-- The values of a section over a map at the points of its source. -/
abbrev sectionValue {v : K ⟶ S} (y : (sectionsOver q v) _⦋0⦌) : K ⟶ X :=
  lift (𝟙 K) (SSet.const y) ≫ sectionFamily q (fst K Δ[0] ≫ v) (stdSimplex.obj₀Equiv.symm 0)

/-- The values of a restriction are the values along the map. -/
theorem sectionValue_restriction {u : C ⟶ S} {v : K ⟶ S} (r : C ⟶ K) (h : r ≫ v = u)
    (y : (sectionsOver q v) _⦋0⦌) :
    sectionValue ((restriction q r h).app _ y) = r ≫ sectionValue y := by
  rw [sectionValue, sectionValue, comp_lift_assoc, Category.comp_id, SSet.comp_const,
    ← SSet.const_comp, ← lift_whiskerLeft_assoc, restriction_family, lift_whiskerRight_assoc,
    Category.id_comp]

end Values

section Negation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {C K : SSet.{u + 1}}
  {u : C ⟶ DGAlgebra k ⊗ NFin.{u + 1}} {v : K ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
  [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})]

omit [Quasicategory (DGAlgebra k ⊗ NFin.{u + 1})] in
/-- Negation of the values of equivalent sections. -/
theorem isNegationEdge_sectionValue_of_edge {y y' : (sectionsOver (moduleFamilyProj k) u) _⦋0⦌}
    (hq : InnerFibration (moduleFamilyProj k))
    (hone : ∀ c : C _⦋0⦌, (u ≫ snd _ _).app _ c = NFin.pt.{u + 1} 1)
    (g : Edge y y') (hg : InfinityCat.IsInvertibleEdge g) {e : C _⦋1⦌} (he : C.δ 0 e = C.δ 1 e)
    (h : IsNegationEdge ((u ≫ fst _ _).app _ (C.δ 1 e)) ((sectionValue y).app _ (C.δ 1 e))
      ((sectionValue y).app _ e)) :
    IsNegationEdge ((u ≫ fst _ _).app _ (C.δ 1 e)) ((sectionValue y').app _ (C.δ 1 e))
      ((sectionValue y').app _ e) := by
  have := quasicategory_sectionsOver hq u
  let φ : C ⊗ sectionsOver (moduleFamilyProj k) u ⟶ moduleFamily k :=
    sectionFamily (moduleFamilyProj k) (fst C Δ[0] ≫ u) (stdSimplex.obj₀Equiv.symm 0)
  have hφ : φ ≫ moduleFamilyProj k = fst _ _ ≫ u := by rw [sectionFamily_comp, baseAt_fst]
  refine LanglandsSpectral.isNegationEdge_lift_const φ (u ≫ fst _ _) ?_ he g
    (InfinityCat.IsInvertibleEdge.nonempty_invStruct hg |>.elim fun I => ⟨I.ofEq rfl⟩) ?_ h
  · refine Eq.trans ?_ ((congrArg (· ≫ fst _ _) hφ).trans (Category.assoc _ _ _))
    exact ((Category.assoc _ _ _).trans (φ ≫= lift_fst _ _)).symm
  · have hn : φ ≫ moduleFamilyToNFin k = fst _ _ ≫ u ≫ snd _ _ := by
      refine Eq.trans ?_ ((congrArg (· ≫ snd _ _) hφ).trans (Category.assoc _ _ _))
      exact ((Category.assoc _ _ _).trans (φ ≫= lift_snd _ _)).symm
    refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app hn (op ⦋1⦌))
      ((C.σ 0 (C.δ 1 e), g.edge) : (C ⊗ sectionsOver (moduleFamilyProj k) u) _⦋1⦌)).trans ?_)
    · exact (NatTrans.comp_app_apply φ (moduleFamilyToNFin k) (op ⦋1⦌) _).symm
    exact (σ_naturality_apply (u ≫ snd _ _) 0 (C.δ 1 e)).trans
      (congrArg (fun c => NFin.{u + 1}.σ 0 c) (hone (C.δ 1 e)))

/-- **Negation along homotopic maps**: a loop negates the values of a section along one of two
maps that are homotopic over the base exactly when it negates those along the other. -/
theorem isNegationEdge_iff_of_homotopy (hq : InnerFibration (moduleFamilyProj k))
    (hone : ∀ c : C _⦋0⦌, (u ≫ snd _ _).app _ c = NFin.pt.{u + 1} 1)
    (H : C ⊗ Δ[1] ⟶ K) (hH : H ≫ v = fst _ _ ≫ u) (y : (sectionsOver (moduleFamilyProj k) v) _⦋0⦌)
    {e : C _⦋1⦌} (he : C.δ 0 e = C.δ 1 e) :
    IsNegationEdge ((u ≫ fst _ _).app _ (C.δ 1 e))
        ((ι₀ ≫ H ≫ sectionValue y).app _ (C.δ 1 e)) ((ι₀ ≫ H ≫ sectionValue y).app _ e) ↔
      IsNegationEdge ((u ≫ fst _ _).app _ (C.δ 1 e))
        ((ι₁ ≫ H ≫ sectionValue y).app _ (C.δ 1 e)) ((ι₁ ≫ H ≫ sectionValue y).app _ e) := by
  have ha : (ι₀ ≫ H) ≫ v = u := by rw [Category.assoc, hH, ι₀_fst_assoc]
  have hb : (ι₁ ≫ H) ≫ v = u := by rw [Category.assoc, hH, ι₁_fst_assoc]
  have hR := areNaturallyEquivalent_restriction hq H hH rfl rfl ha hb
  have := quasicategory_sectionsOver hq u
  rw [← Category.assoc ι₀ H, ← Category.assoc ι₁ H, ← sectionValue_restriction _ ha,
    ← sectionValue_restriction _ hb]
  obtain ⟨g, hg⟩ := hR.exists_edge y
  obtain ⟨g', hg'⟩ := hR.symm.exists_edge y
  exact ⟨isNegationEdge_sectionValue_of_edge hq hone g hg he,
    isNegationEdge_sectionValue_of_edge hq hone g' hg' he⟩

end Negation

end LanglandsTheory

end

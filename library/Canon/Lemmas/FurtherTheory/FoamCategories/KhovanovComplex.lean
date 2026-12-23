/-
The complex of an oriented closed composite is the Khovanov complex of its diagram.
-/
import Canon.Khovanov.KhovanovComplex
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.ClosedComposites
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeFoams

/-!
# The Khovanov complex from the foamation

The foams from a shifted identity web to any sum of closed webs form a free abelian group of
finite rank.  So the complex `Kh₂` of an oriented closed composite is determined by its homology,
which is Khovanov homology, and is homotopy equivalent to the Khovanov complex of the diagram.

* `FurtherTheory.SkewHowe.nonempty_homology_khovanovComplex`: the homology of the Khovanov complex.
* `FurtherTheory.SkewHowe.nonempty_khComplex_homotopyEquiv`: the complex of a closed composite.
-/

open CategoryTheory Bicategory PresentedBicategory
open FoamCat FoamCat.Sl2 KhovanovB

noncomputable section

namespace FurtherTheory.SkewHowe

variable {m : ℕ} {ℓ : Labels m}

/-- The homology of the Khovanov complex is Khovanov homology. -/
theorem nonempty_homology_khovanovComplex (D : Diagram.PD) (o : D.Orientation) (i j : ℤ) :
    Nonempty ((khovanovComplex D o j).homology i ≃ₗ[ℤ] khovanovHomology D o i j) := by
  have key : ∀ a b b' : ℤ, b = b' → Nonempty ((ModuleComplex.ofPieces (differential ℤ D)
      (fun i => bracketPiece ℤ D (i + a) b) (bracketPiece_condition ℤ D.isPlanar a b).1
      (bracketPiece_condition ℤ D.isPlanar a b).2).homology i ≃ₗ[ℤ]
        bracketHomology ℤ D (i + a) b') := by
    rintro a b _ rfl
    obtain ⟨-, -, h⟩ := exists_ofPieces_bracketPiece_equiv (D := D) ℤ a b _ _
    exact h i
  exact key _ _ _ (by ring)

/-- **The complex of an oriented closed composite is the Khovanov complex of its diagram**, up to
homotopy and in every degree. -/
theorem nonempty_khComplex_homotopyEquiv (hℓ : IsClosedLabels ℓ) (w : List (Letter m))
    (hw : wordAct Letter.act w (some ℓ) = some ℓ) (o : (linkDiagram ℓ w).Orientation) (k : ℤ) :
    Nonempty (HomotopyEquiv (khComplex hℓ w hw o k)
      (((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (khovanovComplex (linkDiagram ℓ w) o k))) := by
  have hb : (khComplex hℓ w hw o k).IsBounded :=
    (linkComplex hℓ w hw o).2.subset fun i hi h => hi ((homDegree ℓ _).map_isZero h)
  refine FreeComplex.nonempty_homotopyEquiv (fun i => Sl2Foam.free_hom hℓ _ _) (fun i => ?_)
    hb.bddAbove (Set.Finite.bddAbove ?_) fun i => ?_
  · exact (FreeComplex.free_of_injective (H := EnhancedState (linkDiagram ℓ w) → ℤ)
      (Submodule.subtype _).toAddMonoidHom Subtype.val_injective).1
  · refine (Set.finite_range fun x : EnhancedState (linkDiagram ℓ w) => x.height -
      (Finset.univ.filter fun c : (linkDiagram ℓ w).Crossing =>
        (linkDiagram ℓ w).sign o c = -1).card).subset fun i hi => ?_
    by_contra h
    refine hi (@AddCommGrpCat.isZero_of_subsingleton _
      (subsingleton_bracketPiece_of_degrees ℤ _ _ _ fun x hx => h ⟨x, ?_⟩))
    exact sub_eq_of_eq_add hx.1
  · obtain ⟨e⟩ := Sl2Homology.nonempty_equiv_khovanov hℓ w hw o i k
    obtain ⟨f⟩ := nonempty_homology_khovanovComplex (linkDiagram ℓ w) o i k
    exact ⟨(e.trans f.symm.toAddEquiv).toAddCommGrpIso ≪≫
      (((khovanovComplex (linkDiagram ℓ w) o k).sc i).mapHomologyIso
        (forget₂ (ModuleCat ℤ) AddCommGrpCat)).symm⟩

end FurtherTheory.SkewHowe

end

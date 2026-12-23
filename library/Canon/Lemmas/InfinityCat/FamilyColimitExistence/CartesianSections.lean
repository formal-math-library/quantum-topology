import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.SectionEdges
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Cartesian sections of a family

For a map `p : R ⟶ S` the Cartesian sections are the sections that send every edge to a
`p`-Cartesian edge.  When `p` is a family of presentable infinity-categories with colimit
preserving transport, they are the limit of the right adjoints of the transport, hence the
colimit of the family in `Pr^L` (Lurie, *Higher topos theory*, Corollary 3.3.3.2 and
Theorem 5.5.3.18).

## Main definitions

* `InfinityCat.cartesianSectionsQCat p`: the infinity-category of Cartesian sections.
* `InfinityCat.cartesianSectionsEval p`: its evaluation, a map over the base.
* `InfinityCat.cartesianSectionsValue p s`: evaluation at one vertex, a map to the fibre.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {R S : SSet.{u}} (p : R ⟶ S)

/-- The vertices of the sections of `p` that send every edge to a Cartesian edge. -/
def IsCartesianSection (x : (sectionsWith p (𝟙 S) fun _ => True : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ e : S _⦋1⦌, SSet.IsCartesianEdge p (((homVertexEquiv S R).symm x.1).app _ e)

/-- The infinity-category of all sections of an inner fibration. -/
noncomputable abbrev allSectionsQCat [InnerFibration p] : SSet.QCat.{u} :=
  sectionsWithQCat p (𝟙 S) fun _ => True

/-- The sections of `p` that send every edge to a Cartesian edge, as a full simplicial subset of
all sections. -/
noncomputable abbrev cartesianSections :
    (sectionsWith p (𝟙 S) fun _ => True : SSet.{u}).Subcomplex :=
  fullSubcomplex _ {x | IsCartesianSection p x}

/-- The infinity-category of Cartesian sections of an inner fibration. -/
noncomputable abbrev cartesianSectionsQCat [InnerFibration p] : SSet.QCat.{u} :=
  fullQCat (allSectionsQCat p) {x | IsCartesianSection p x}

/-- Evaluation of Cartesian sections, with the section first. -/
noncomputable def cartesianSectionsEval :
    (cartesianSections p : SSet.{u}) ⊗ S ⟶ R :=
  lift (snd _ _) (fst _ _) ≫
    MonoidalClosed.uncurry ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S) fun _ => True).ι)

/-- Evaluation lies over the base. -/
theorem cartesianSectionsEval_comp :
    cartesianSectionsEval p ≫ p = snd (cartesianSections p : SSet.{u}) S := by
  have h : MonoidalClosed.uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S) fun _ => True).ι) ≫ p =
        fst S _ ≫ 𝟙 S :=
    uncurry_sections_comp ((cartesianSections p).ι ≫ Subcomplex.homOfLE
      (inf_le_left : (sectionsWith p (𝟙 S) fun _ => True) ≤ sections p (𝟙 S)))
  rw [cartesianSectionsEval, Category.assoc, h, lift_fst_assoc, Category.comp_id]

/-- Evaluation of Cartesian sections at a vertex of the base, with values in the fibre. -/
noncomputable def cartesianSectionsValue (s : S _⦋0⦌) :
    (cartesianSections p : SSet.{u}) ⟶ (fibre p s : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const s) ≫ cartesianSectionsEval p)
    (range_le_fibre p s _ (by rw [Category.assoc, cartesianSectionsEval_comp, lift_snd]))

/-- Evaluation at a vertex is a restriction of evaluation. -/
@[simp]
theorem cartesianSectionsValue_ι (s : S _⦋0⦌) :
    cartesianSectionsValue p s ≫ (fibre p s).ι =
      lift (𝟙 _) (SSet.const s) ≫ cartesianSectionsEval p :=
  Subcomplex.lift_ι _ _

end InfinityCat

import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.ClassicalLanglands.GraphsIdeal
import Canon.Lemmas.ClassicalLanglands.PuncturedDiscBaseChange

/-!
# Values of the functions on a disc

A function on the disc of a tuple of points has a value at each of the points, its restriction to
the graph.  The functions with value zero are those in the ideal of the graph.

## Main definitions

* `LanglandsTheory.GraphUnion.discValue x i`: the value at the point of index `i`.

## Main results

* `LanglandsTheory.GraphUnion.ker_discValue`
* `LanglandsTheory.GraphUnion.exists_discValue_eq`
-/

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands
open Scheme (IdealSheafData)

noncomputable section

namespace LanglandsTheory.GraphUnion

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι] [IsProper X.hom]
  [IsAffine S.left] (x : ι → (S ⟶ X)) (i : ι)

/-- The graph of a point lies in the first neighbourhood of all graphs. -/
def graphToNeighbourhood : S.left ⟶ (graphsIdeal x ^ (0 + 1)).subscheme :=
  (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom).toImage ≫
    IdealSheafData.inclusion (by
      rw [zero_add, pow_one]
      exact graphsIdeal_le_ker x i)

omit [IsProper X.hom] [IsAffine S.left] in
theorem graphToNeighbourhood_subschemeι :
    graphToNeighbourhood x i ≫ (graphsIdeal x ^ (0 + 1)).subschemeι =
      (pullback.lift (x i).left (𝟙 S.left) (by simp) : S.left ⟶ pullback X.hom S.hom) := by
  rw [graphToNeighbourhood, Category.assoc, IdealSheafData.inclusion_subschemeι]
  exact Scheme.Hom.toImage_imageι _

/-- The value of a function on the disc at one of its points. -/
def discValue : discRing x →+* Γ(S.left, ⊤) :=
  (Scheme.Hom.appTop (Y := (graphsNeighbourhood x).obj 0) (graphToNeighbourhood x i)).hom.comp
    (discRestrict x 0)

/-- **The functions with value zero at a point are those in the ideal of its graph.** -/
theorem ker_discValue : RingHom.ker (discValue x i) = pointDiscIdeal x i := by
  have := isClosedImmersion_graph (x i)
  let Z : Scheme.{u} := (graphsIdeal x ^ (0 + 1)).subscheme
  have : IsAffine Z := inferInstanceAs (IsAffine ((graphsNeighbourhood x).obj 0))
  let g : S.left ⟶ Z := graphToNeighbourhood x i
  let σ : S.left ⟶ pullback X.hom S.hom := pullback.lift (x i).left (𝟙 S.left) (by simp)
  have hpb : IsPullback g (𝟙 _) (graphsIdeal x ^ (0 + 1)).subschemeι σ :=
    IsPullback.of_vert_isIso_mono ⟨(graphToNeighbourhood_subschemeι x i).trans
      (Category.id_comp _).symm⟩
  have hker : σ.ker.comap (graphsIdeal x ^ (0 + 1)).subschemeι = g.ker :=
    (IdealSheafData.ker_fst_of_isClosedImmersion _ _).symm.trans
      ((congrArg Scheme.Hom.ker hpb.isoPullback_inv_fst).symm.trans
        (Scheme.Hom.ker_comp_of_isIso _ _))
  have hg : g.ker.ideal ⟨⊤, isAffineOpen_top Z⟩ = RingHom.ker g.appTop.hom := by
    rw [Scheme.ker_of_isAffine]
    exact IdealSheafData.equivOfIsAffine.apply_symm_apply _
  refine (RingHom.comap_ker _ _).symm.trans (congrArg (Ideal.comap (discRestrict x 0)) ?_)
  exact hg.symm.trans (congrArg (fun I => IdealSheafData.ideal I ⟨⊤, isAffineOpen_top Z⟩) hker.symm)

/-- A function on the curve gives a function on the disc with its values at the points. -/
theorem exists_discValue_eq (f : Γ(X.left, ⊤)) :
    ∃ g : discRing x, ∀ i, discValue x i g = (x i).left.appTop.hom f := by
  let Z : Scheme.{u} := (graphsIdeal x ^ (0 + 1)).subscheme
  let p : Z ⟶ X.left := (graphsIdeal x ^ (0 + 1)).subschemeι ≫ pullback.fst X.hom S.hom
  obtain ⟨g, hg⟩ := surjective_discRestrict x 0 (p.appTop.hom f)
  refine ⟨g, fun i => ?_⟩
  have hp : graphToNeighbourhood x i ≫ p = (x i).left := by
    rw [← Category.assoc, graphToNeighbourhood_subschemeι, pullback.lift_fst]
  change (Scheme.Hom.appTop (graphToNeighbourhood x i)).hom (discRestrict x 0 g) = _
  rw [hg, ← hp, Scheme.Hom.comp_appTop]
  rfl

end LanglandsTheory.GraphUnion

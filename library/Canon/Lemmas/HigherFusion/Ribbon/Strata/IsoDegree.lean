import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.HigherFusion.Ribbon.Clock
import Canon.Lemmas.HigherFusion.Ribbon.Strata.IsoSlide
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve

/-!
# The nerve of the groupoid of bundles over the simplex

The isomorphisms of bundles over the `n`-simplex that are the identity over the vertices slide to
identities.  So the nerve of the simplicial groupoid of these bundles does not depend on the degree,
up to weak equivalence.

## Main results

* `HigherFusion.Region.isWeakEquivalence_rigidBundles_map`
-/

open CategoryTheory Simplicial Opposite HigherBord

noncomputable section

namespace HigherFusion.Region

variable {O : SSet.{0}} {V : O ⟶ regions} {a n : ℕ} {L L' : SimplexCategoryᵒᵖ}

namespace LabelledChain

/-- A chain after the slide by the clock. -/
def slide (c : LabelledChain V a n L) (β : (Δ[1] : SSet.{0}).obj L) : LabelledChain V a n L where
  label := c.label
  chain := c.chain.slide (κ := clock β) (contDiff_clock β) (clock_nonneg β) (clock_le_one β)
  fibre := c.fibre

/-- Slides are natural in operators. -/
theorem slide_restrict (c : LabelledChain V a n L) (β : (Δ[1] : SSet.{0}).obj L) (α : L ⟶ L') :
    (c.restrict α).slide ((Δ[1] : SSet.{0}).map α β) = (c.slide β).restrict α :=
  LabelledChain.ext rfl (((c.chain.pull _ (isSmooth_simplexMap _)).slide_congr
    (funext fun s => clock_map α.unop.toOrderHom β s)).trans (c.chain.slide_pull _ _ _ _).symm)

/-- Slides of rigid chains are rigid. -/
theorem IsRigid.slide {c : LabelledChain V a n L} (hc : c.IsRigid) (β : (Δ[1] : SSet.{0}).obj L) :
    (c.slide β).IsRigid :=
  ⟨hc.1, hc.2.slide _ _ _⟩

end LabelledChain

variable (V)

/-- **The nerve of the groupoid of bundles over the `n`-simplex does not depend on the degree**, up
to weak equivalence. -/
theorem isWeakEquivalence_rigidBundles_map (N : SimplexCategoryᵒᵖ) (a : ℕ) :
    HigherCat.IsWeakEquivalence
      (((rigidBundles V).obj N).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ 0).op) := by
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (((rigidBundles V).obj N).map (SimplexCategory.const ⦋a⦌ ⦋0⦌ 0).op) ?_ ?_
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy (HigherCat.homotopyOfEnds {
      app L := TypeCat.ofHom fun z =>
        (⟨_, LabelledChain.IsRigid.slide (Subtype.property z.1) z.2⟩ : Subtype _)
      naturality L L' f := ?_ } ?_ ?_)).symm
    · ext z : 3
      exact Subtype.ext (LabelledChain.slide_restrict z.1.1 z.2 f)
    · ext L c : 5
      exact Subtype.ext (LabelledChain.ext rfl
        (c.1.chain.slide_of_eq_zero _ _ _ fun s => clock_const_zero s))
    · ext L c : 5
      exact Subtype.ext (LabelledChain.ext (funext fun d => c.2.1 d 0)
        (c.1.chain.slide_of_eq_one _ _ _ (fun s => clock_const_one s) c.2.2))
  · rw [← Functor.map_comp, ← op_comp, SimplexCategory.isTerminalZero.hom_ext (_ ≫ _) (𝟙 _),
      op_id, CategoryTheory.Functor.map_id]

end HigherFusion.Region

end

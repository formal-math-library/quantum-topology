import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# The underlying infinity-category of a symmetric monoidal infinity-category over itself

Over the empty set, a symmetric monoidal infinity-category as a module over itself is its
underlying infinity-category.  The cut functor sends the two ends of an interval to forgetting its
step and to letting it act.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `InfinityCat.selfModule.exists_isEquivalence_underlying`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The edge of the marked sets that lets the one point act on the marked point. -/
def NMarked.actEdge : Edge (NMarked.pt.{u} (ι := Unit) 1) (NMarked.pt 0) :=
  nerve.edgeMk (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)

/-- The end of an interval goes to forgetting its step. -/
theorem map_cut_endEdge :
    NMarked.cut.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge =
      (NMarked.forgetEdge Unit 1).edge := by
  have h : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1) := by
    ext i; fin_cases i; rfl
  rw [h]
  exact map_cut_lastVertexEdge 1

/-- The start of an interval goes to letting its step act. -/
theorem map_cut_startEdge :
    NMarked.cut.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge =
      NMarked.actEdge.edge := by
  let f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌ :=
    fun _ => SimplexCategory.δ (1 : Fin 2)
  refine (nerveMap_app_mk₁ MarkedFin.cut f.op).trans ?_
  refine congrArg ComposableArrows.mk₁ ?_
  funext i
  change MarkedFin.cutPos f _ = MarkedPos.marked ()
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · rw [if_pos]
    exact (Fin.zero_le _ : (0 : Fin 2) ≤ _)

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The fibre of a symmetric monoidal infinity-category over the base point alone is
contractible: any two maps into it are naturally equivalent. -/
theorem IsSymmetricMonoidal.areNaturallyEquivalent_fibre_zero (hq : IsSymmetricMonoidal q)
    {X : SSet.{u}} (f g : X ⟶ (fibre q (NFin.pt 0) : SSet.{u})) :
    AreNaturallyEquivalent f g := by
  obtain ⟨F, -, hC, -, G, h, -⟩ := hq.segal 0
  have hfg : f ≫ Pi.lift F ≫ G = g ≫ Pi.lift F ≫ G := by
    simp only [← Category.assoc]
    exact congrArg (· ≫ G) (Pi.hom_ext _ _ fun i => i.elim0)
  have hf : AreNaturallyEquivalent f (f ≫ Pi.lift F ≫ G) := by
    simpa only [Category.comp_id] using h.comp_left f
  have hg : AreNaturallyEquivalent g (g ≫ Pi.lift F ≫ G) := by
    simpa only [Category.comp_id] using h.comp_left g
  exact (hfg ▸ hf).trans hg.symm

/-- The fibre of `q` over itself over the empty set is the underlying infinity-category, by the
source of the edge. -/
theorem selfModule.exists_isEquivalence_underlying (hq : IsSymmetricMonoidal q) :
    ∃ S : (fibre (toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q,
      IsEquivalence S ∧ S ≫ (underlying q).ι =
        (fibre (toBase q) (NMarked.pt 0)).ι ≫ arrow q ≫ arrowEnd V 0 := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : InnerFibration (toBase q) :=
    (TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc).1
  have : Quasicategory (nerve (MarkedFin.{u} Unit)) := inferInstance
  have := quasicategory_fibre q (NFin.pt 1)
  have := quasicategory_fibre (toBase q) (NMarked.pt.{u} (ι := Unit) 0)
  have hw : (nerveMap MarkedFin.withMarked.{u}).app _ (NMarked.pt 0) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  exact ⟨TransformationArrows.fibreStart (p := q) (α := MarkedFin.forgetMarked) _ _ hw,
    isEquivalence_of_trivialFibration _ fun n =>
      TransformationArrows.rlp_fibreStart hc _ _ hw _ (inferInstance : Mono _),
    TransformationArrows.fibreStart_ι _ _ _⟩

end InfinityCat

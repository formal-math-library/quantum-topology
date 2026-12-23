import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.RelativeTensor
import Canon.InfinityCat.TensorColimits
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianDescent
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesCut

/-!
# Good relative tensor products from compatibility with geometric realizations

A symmetric monoidal infinity-category whose underlying infinity-category has colimits of
simplicial objects, preserved by the tensor product in each variable, has good relative tensor
products: the two-sided bar constructions have colimits, and tensoring with an object on
either side, a binary tensor product in one variable, preserves them.

The tensor products of the pullback along the cut functor are compared with those of the
symmetric monoidal infinity-category, which needs the top map of the pullback to carry
coCartesian edges to coCartesian edges.  This holds when the symmetric monoidal
infinity-category is the nerve of a functor.

## Main results

* `InfinityCat.hasGoodRelativeTensorProducts_of_isCompatible`: the general statement.
* `InfinityCat.hasGoodRelativeTensorProducts_of_isCompatible_nerveMap`: the case of the nerve
  of a functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {D V : SSet.{u}} {q : V ⟶ NFin.{u}} {t : D ⟶ V} {r : D ⟶ NDelta.{u} 1}

/-- The numbering of the two cells of `[2]` keeps their order. -/
theorem DeltaN.cellEquiv_two_apply (j : Fin 2) :
    DeltaN.cellEquiv DeltaN.two (fun _ => j) = (j : Fin (DeltaN.numCells DeltaN.two)) :=
  Fin.ext ((DeltaN.cellEquiv_val _ _).trans (by simp))

/-- A symmetric monoidal infinity-category compatible with colimits of simplicial objects has
good relative tensor products, if the pullback along the cut functor carries coCartesian edges
to coCartesian edges. -/
theorem hasGoodRelativeTensorProducts_of_isCompatible
    (sq : IsPullback t r q (NDelta.cut.{u} 1)) (hq : IsSymmetricMonoidal q)
    (hdesc : ∀ e : D _⦋1⦌, IsCoCartesianEdge r e → IsCoCartesianEdge q (t.app _ e))
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    HasGoodRelativeTensorProducts r := by
  let e := fibreIsoOfIsPullback sq (NDelta.corolla.{u} 1)
  let ψ := fibreIsoOfIsPullback sq (NDelta.pt.{u} DeltaN.two)
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq hq, fun A d G _ _ _ _ => ⟨?_, ?_⟩⟩
  · exact (HasColimitsOfShape.of_iso e.symm (h.1 _ (NDelta.cut_corolla 1))) d
  · rintro hh x y T - hcol hT
    suffices hP : PreservesColimitsOfShape (NDelta.{u} 1) (e.inv ≫ T ≫ e.hom) by
      have := hP.iso_comp_iso e e.symm
      simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
        Iso.hom_inv_id_assoc] at this
      exact this hh x hcol
    have aux : ∀ (i : Fin 2) (A : Fin 2 → ((deltaUnderlying 1 r : SSet.{u}) ⟶
        deltaUnderlying 1 r)), A i = 𝟙 _ → (∀ j, j ≠ i → A j = SSet.const y) →
        IsBinaryTensor r (A 0) (A 1) T →
        PreservesColimitsOfShape (NDelta.{u} 1) (e.inv ≫ T ≫ e.hom) := by
      rintro i A hi hj ⟨F, M, L, hF, hM, rfl, h₀, h₁⟩
      have hLF : ∀ j, AreNaturallyEquivalent (L ≫ F j) (A j) := fun j => by
        fin_cases j
        · exact h₀
        · exact h₁
      have hLF' : ∀ j, AreNaturallyEquivalent ((e.inv ≫ L ≫ ψ.hom) ≫ ψ.inv ≫ F j ≫ e.hom)
          (e.inv ≫ A j ≫ e.hom) := fun j => by
        have := ((hLF j).comp_right e.hom).comp_left e.inv
        simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
      refine h.2 2 ((NDelta.cut.{u} 1).app _ (NDelta.pt DeltaN.two))
        ((NDelta.cut.{u} 1).app _ (NDelta.corolla 1))
        (fun _ => (NDelta.cut.{u} 1).app _ (NDelta.corolla 1))
        (fun j => (NDelta.cellEdge DeltaN.two fun _ => j).map (NDelta.cut.{u} 1))
        (NDelta.mulEdge.map (NDelta.cut.{u} 1)) (fun j => ⟨?_, isCoCartesianEdge_id _⟩)
        NDelta.cut_edgeMk_δ_one i (fun _ => e.hom.app _ y) (e.inv ≫ (L ≫ M) ≫ e.hom)
        ⟨fun j => ψ.inv ≫ F j ≫ e.hom, ψ.inv ≫ M ≫ e.hom, e.inv ≫ L ≫ ψ.hom,
          fun j => (hF j).of_isPullback_of_forall sq hdesc _,
          hM.of_isPullback_of_forall sq hdesc _, ?_, ?_, fun j => ?_⟩
      · exact (NDelta.cut_cellEdge_edge DeltaN.two fun _ => j).trans
          (congrArg (fun c => (NFin.rho.{u} 2 c).edge) (DeltaN.cellEquiv_two_apply j))
      · simp only [Category.assoc, Iso.hom_inv_id_assoc]
      · have := hLF' i
        rwa [hi, Category.id_comp, Iso.inv_hom_id] at this
      · have := hLF' j
        rwa [hj j j.2, const_comp, comp_const] at this
    rcases hT with hT | hT
    · exact aux 0 ![𝟙 _, SSet.const y] rfl (fun j hj => by fin_cases j <;> simp_all) hT
    · exact aux 1 ![SSet.const y, 𝟙 _] rfl (fun j hj => by fin_cases j <;> simp_all) hT

/-- The nerve of a functor to pointed finite sets that is a symmetric monoidal
infinity-category compatible with colimits of simplicial objects has good relative tensor
products. -/
theorem hasGoodRelativeTensorProducts_of_isCompatible_nerveMap {E : Type u} [Category.{0} E]
    {P : E ⥤ FinPtd.{u}} {t : D ⟶ nerve E} (sq : IsPullback t r (nerveMap P) (NDelta.cut.{u} 1))
    (hq : IsSymmetricMonoidal (nerveMap P))
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (nerveMap P)) :
    HasGoodRelativeTensorProducts r :=
  hasGoodRelativeTensorProducts_of_isCompatible sq hq
    (fun _ he => isCoCartesianEdge_app_of_isPullback P sq hq.isCoCartesianFibration he) h

end InfinityCat

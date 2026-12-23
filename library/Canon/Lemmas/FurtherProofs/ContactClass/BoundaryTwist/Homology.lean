/-
The first homology after one more twist along the boundary of the page.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Keep.Patch
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.TwistedBook

/-!
# The first homology of the twisted open book

The two manifolds fill one complement of a knot, along slopes on which the angle of the pages turns
once.  So they have first homology of the same order.

## Main results

* `FurtherProofs.ContactClass.firstHomologyOrder_eq_of_fillings`: two fillings of this kind.
* `FurtherProofs.ContactClass.firstHomologyOrder_backTurn`: the twisted open book.
-/

open Set Function FloerAnalysis HeegaardFloer Knot.Tube Manifold3 Topology
open FloerTheory.NegativeDefinite SingularHomology AddSubgroup
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- Two fillings of one space have first homology of the same order if some map to the circle turns
once along both meridians. -/
theorem firstHomologyOrder_eq_of_fillings {A A' Z : Type} [TopologicalSpace A]
    [TopologicalSpace A'] [TopologicalSpace Z] [PathConnectedSpace Z] (F : TubeFilling A Z)
    (F' : TubeFilling A' Z) (p : C(Z, Circle)) (h : p.comp F.meridian = ContinuousMap.id Circle)
    (h' : p.comp F'.meridian = ContinuousMap.id Circle) :
    firstHomologyOrder A = firstHomologyOrder A' := by
  let e := Hurewicz.circleHomologyOneEquiv (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  let ψ : integralH1 Z →+ ℤ := (e.toLinearMap ∘ₗ integralH1.map p).toAddMonoidHom
  have hψ : ∀ {B : Type} [TopologicalSpace B] (G : TubeFilling B Z),
      p.comp G.meridian = ContinuousMap.id Circle → ψ G.meridianClass = 1 := fun G hG => by
    show e (integralH1.map p (integralH1.map G.meridian windingOne)) = 1
    rw [← integralH1.map_comp_apply, hG, integralH1.map_id, LinearMap.id_apply]
    exact e.apply_symm_apply 1
  have hs : Surjective ψ := fun k => ⟨k • F.meridianClass, by rw [map_zsmul, hψ F h]; simp⟩
  rw [F.firstHomologyOrder_eq_index, F'.firstHomologyOrder_eq_index,
    index_zmultiples_of_finite_ker hs (by rw [hψ F h]; exact one_ne_zero),
    index_zmultiples_of_finite_ker hs (by rw [hψ F' h']; exact one_ne_zero), hψ F h, hψ F' h']

/-- A manifold as a filling of the complement of a knot. -/
def tubeFilling {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {K : Knot.Link (𝓡 3) M 1} [T2Space M] (T : Knot.Tube K) {Z : Type} [TopologicalSpace Z]
    (e : Z ≃ₜ ↥((⋃ i, range (K i))ᶜ)) : TubeFilling M Z where
  tube := ⟨_, T.isOpenEmbedding_apply_arg.continuous⟩
  incl := ⟨fun z => e z, continuous_subtype_val.comp e.continuous⟩
  isOpenEmbedding_tube := T.isOpenEmbedding_apply_arg
  isOpenEmbedding_incl := by
    show IsOpenEmbedding (Subtype.val ∘ e)
    refine IsOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal ?_) e.isOpenEmbedding
    rw [iUnion_range_knot]
    exact isOpen_compl_range K 0
  range_incl := by
    show range (Subtype.val ∘ e) = _
    rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe, iUnion_range_knot]
    congr 1
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp t, by
        show T 0 (Complex.arg (Circle.exp t : ℂ), (0 : ℂ)) = _
        rw [T.apply_arg_exp, T.core]⟩
    · rintro ⟨z, rfl⟩
      exact ⟨_, (T.core 0 _).symm⟩
  meridian := ⟨fun θ => e.symm ⟨T 0 (0, θ), by
    rw [iUnion_range_knot, mem_compl_iff, T.apply_mem_range_core_iff]
    exact Circle.coe_ne_zero θ⟩, by
      refine e.symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact (T.contMDiff 0).continuous.comp (by fun_prop)⟩
  incl_meridian θ := by
    show (e (e.symm _) : M) = T 0 (Complex.arg ((1 : Circle) : ℂ), (θ : ℂ))
    rw [e.apply_symm_apply]
    simp

variable {N X : BasedThreeManifold} {K : Knot.Link (𝓡 3) N.carrier 1} {T : Knot.Tube K}
  {π : N.carrier → ℂ}

/-- The twisted open book has first homology of the order of that of the old one. -/
theorem firstHomologyOrder_backTurn (D : DualTube N X (backTurn T)) (hπ : IsPageFramed K π T)
    (hB : IsSupportingOpenBook.IsOpenBook N.orientation K π) :
    firstHomologyOrder X.carrier = firstHomologyOrder N.carrier := by
  have hK : ⋃ i, range (K.reverse i) = ⋃ i, range (K i) := iUnion_congr range_reverse
  let e := (complementHomeomorph D).trans (Homeomorph.setCongr (congrArg compl hK))
  let F := tubeFilling T (Homeomorph.refl _)
  let F' := tubeFilling D.tube e.symm
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N.carrier
  have : PathConnectedSpace ↥((⋃ i, range (K i))ᶜ) := F.pathConnectedSpace
  have hc : Continuous fun x : ↥((⋃ i, range (K i))ᶜ) => π x :=
    continuous_iff_continuousAt.2 fun x =>
      (hB.1 x x.2).1.continuousAt.comp continuous_subtype_val.continuousAt
  let p : C(↥((⋃ i, range (K i))ᶜ), Circle) :=
    ⟨fun x => ⟨π x, mem_sphere_zero_iff_norm.2 (hB.1 x x.2).2.1⟩, hc.subtype_mk _⟩
  refine firstHomologyOrder_eq_of_fillings F' F p ?_ ?_
  · refine ContinuousMap.ext fun θ => Subtype.ext ?_
    show (π ∘ D.toBase) (D.tube 0 (0, θ)) = θ
    rw [isPageFramed_backTurn D hπ 0 _ _ (Circle.coe_ne_zero θ), Circle.norm_coe]
    simp
  · refine ContinuousMap.ext fun θ => Subtype.ext ?_
    show π (T 0 (0, θ)) = θ
    rw [hπ 0 _ _ (Circle.coe_ne_zero θ), Circle.norm_coe]
    simp

end FurtherProofs.ContactClass

end

import Canon.InfinityCat.IntegralTransform
import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.OverSliceLifting
import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# Values of a right adjoint are final among arrows

A value at an object of a right adjoint of a monoidal functor, together with its counit edge, is
final over the underlying infinity-category of the target among the arrows out of values of the
functor.

## Main results

* `InfinityCat.IsRightAdjointValue.exists_isFinalOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {C D E : SSet.{u}}

/-- A strongly final object of the fat slice pulled back along `F` gives a final arrow out of a
value of `F`. -/
theorem arrowsFrom.exists_isFinalOver_of_altSliceOver [Quasicategory D] {F : C ⟶ D}
    {t : Δ[0] ⟶ D} {d : D _⦋0⦌} (ht : t = SSet.yonedaEquiv.symm d)
    (z : (pullback (altSliceOver.forget t) F : SSet.{u}) _⦋0⦌) (hz : IsStronglyFinal z) :
    ∃ m : (arrowsFrom F) _⦋0⦌,
      (base F).app _ m = (pullback.snd (altSliceOver.forget t) F).app _ z ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          homotopy (SSet.const (X := Δ[0]) m) =
        lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          ((pullback.fst (altSliceOver.forget t) F).app _ z).1.1 ∧
      IsFinalOver (π F) m := by
  subst ht
  let e := pullbackSymmetry (altSliceOver.forget (SSet.yonedaEquiv.symm d)) F
  let u : (overObjects F d) _⦋0⦌ := e.hom.app _ z
  have hu : IsStronglyFinal u := hz.app_of_isIso
  have hfst : ∀ x, (pullback.fst F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).app _
      (e.hom.app _ x) = (pullback.snd (altSliceOver.forget _) F).app (op ⦋0⦌) x := fun x => by
    rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_fst]
  have hsnd : ∀ x, (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).app _
      (e.hom.app _ x) = (pullback.fst (altSliceOver.forget _) F).app (op ⦋0⦌) x := fun x => by
    rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_snd]
  let f := SSet.yonedaEquiv.symm u
  let g := mk (f ≫ overObjects.base F d) (overObjects.homotopy f) (overObjects.ι₀_homotopy f)
  have hg : SSet.const (X := Δ[0]) (SSet.yonedaEquiv g) = g := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hm : (π F).app _ (SSet.yonedaEquiv g) = d := by
    rw [← SSet.yonedaEquiv_comp, ← ι₁_homotopy, homotopy_mk, overObjects.ι₁_homotopy,
      ← Equiv.eq_symm_apply, SSet.yonedaEquiv_symm_zero]
  refine ⟨SSet.yonedaEquiv g, ?_, ?_, isFinalOver_of_isStronglyFinal u _ hm hu ?_ ?_⟩
  · rw [← SSet.yonedaEquiv_comp, mk_base, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hfst z
  · rw [hg, homotopy_mk, overObjects.homotopy, SSet.yonedaEquiv_symm_comp,
      altSliceOver.yonedaEquiv_symm_whiskerRight_cocone, hsnd, lift_whiskerRight_assoc, comp_lift,
      Category.comp_id]
  · rw [Equiv.symm_apply_apply, mk_base]
  · rw [Equiv.symm_apply_apply, homotopy_mk]

variable {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ E} {h : hC ≫ qE = qC}

/-- **Values of a right adjoint are final.** A value with its counit edge is final among the arrows
out of values of the map of underlying infinity-categories. -/
theorem IsRightAdjointValue.exists_isFinalOver [InnerFibration qE] [InnerFibration qC]
    {c : C _⦋0⦌} {e : E _⦋1⦌} (hv : IsRightAdjointValue hC h c e) :
    ∃ m : (arrowsFrom (fibreMap hC h (NDelta.corolla 1))) _⦋0⦌,
      ((arrowsFrom.base _).app _ m).1 = c ∧
      SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
          arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (deltaUnderlying 1 qE).ι) = e ∧
      IsFinalOver (arrowsFrom.π (fibreMap hC h (NDelta.corolla 1))) m := by
  obtain ⟨y, z, hz, hc, he⟩ := hv
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre qC (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre _ _
  have hy : (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u})) =
      SSet.yonedaEquiv.symm y := (SSet.yonedaEquiv_symm_zero y).symm
  have hlift : LiftsHomotopiesFromOne
      (altSliceOver.forget (SSet.const y : Δ[0] ⟶ (deltaUnderlying 1 qE : SSet.{u}))) := by
    rw [hy]
    exact LiftsHomotopiesFromOne.altSliceOver_forget y
  have := (hlift.of_isPullback
    (IsPullback.of_hasPullback (altSliceOver.forget (SSet.const y : Δ[0] ⟶ _))
      (fibreMap hC h (NDelta.corolla 1)))).quasicategory
  obtain ⟨m, hm, hme, hfin⟩ := arrowsFrom.exists_isFinalOver_of_altSliceOver hy z
    ((isStronglyFinal_iff_isHomTerminal z).2 hz)
  refine ⟨m, by rw [hm, hc], ?_, hfin⟩
  rw [← he]
  exact congrArg SSet.yonedaEquiv (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) hme)).trans (Category.assoc _ _ _))

end InfinityCat

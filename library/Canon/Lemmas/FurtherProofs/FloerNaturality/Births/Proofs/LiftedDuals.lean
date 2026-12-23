/-
Dual circles of a capped surface come from the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CarriedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedCurves

/-!
# Dual circles before surgery

A circle of a capped surface off the two new points is a circle of the surface off the circle of the
cut. So a dual circle after surgery on another circle that misses the new points comes from a dual
circle before it.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.exists_isCarried_of_disjoint`.
-/

noncomputable section

open Set Canon

namespace FurtherProofs.FloerNaturality

/-- **Dual circles after surgery on another circle** come from the surface, off the new points. -/
theorem Cut.Dual.exists_isCarried_of_disjoint {F : BasedSurface} {K K' : Cut F} {L : Cut K'.base}
    (hd : Disjoint K.curve.range K'.curve.range)
    (hL : L.curve.range = K'.cap.toFun '' K.curve.range) (d : L.Dual)
    (h : Disjoint K'.cap.centres d.curve.range) : ∃ e : K.Dual, e.IsCarried d := by
  obtain ⟨ε, hε, hεt⟩ := exists_curve_invFun K'.cap d.curve h
  have hr : K'.cap.toFun '' ε.range = d.curve.range :=
    (range_comp K'.cap.toFun _).symm.trans (congrArg Set.range (funext hεt).symm)
  have hε' : ε.range ⊆ K'.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 hε hx hx'
  have hK' : K.curve.range ⊆ K'.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 hd hx hx'
  obtain ⟨κ, hκ, hκr⟩ := K'.cap.exists_curve_toFun K.curve hK'
  have ht : K.curve.IsTransverse ε := isTransverse_of_toFun
    (d.isTransverse.of_range_eq (hκr.trans hL.symm) rfl) hK' hε' hκ hεt
  obtain ⟨y, hy⟩ := d.crossing
  have hy' : K'.cap.toFun '' (K.curve.range ∩ ε.range) = {y} :=
    (K'.cap.leftInvOn.injOn.image_inter hK' hε').trans ((congrArg₂ (· ∩ ·) hL.symm hr).trans hy)
  obtain ⟨x, hx, hxy⟩ := hy'.ge (mem_singleton y)
  refine ⟨⟨ε, ?_, ht, x, Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 hx)⟩, hε, hr⟩
  · rintro ⟨t, ht⟩
    exact d.notMem ⟨t, (hεt t).trans (congrArg K'.cap.toFun ht)⟩
  · exact K'.cap.leftInvOn.injOn (hK' hz.1) (hK' hx.1)
      ((hy'.le (mem_image_of_mem _ hz)).trans hxy.symm)

end FurtherProofs.FloerNaturality

end

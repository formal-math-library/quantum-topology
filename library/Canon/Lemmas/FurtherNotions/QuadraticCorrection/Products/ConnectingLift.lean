/-
Complex lifts of the coboundary of a class of the boundary.
-/
import Canon.Lemmas.Duality.RelativeRationalClasses
import Canon.Lemmas.Manifold.RelativeVanishing
import Canon.Lemmas.FurtherNotions.QuadraticCorrection.Products.Linking
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Lifts of the coboundary of a class of the boundary

Let `W` be a simply connected compact oriented 4-manifold with boundary `j : M → W`.  The integral
cohomology of `W` modulo its boundary vanishes in degree three.  So the coboundary in
`H²(W, M; ℂ/aℤ)` of a class of `H¹(M; ℂ/aℤ)` lifts to a complex class.

## Main results

* `FurtherNotions.QuadraticCorrection.coe_discValue_eq_evalLoop`: the values of a lift.
* `FurtherNotions.QuadraticCorrection.exists_connectingLift`: lifts exist.
-/

open Set Metric AlgebraicTopology
open FloerTheory.NegativeDefinite FloerTheory.NegativeDefinite.SpinC
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.QuadraticCorrection

variable {W M : Type} [TopologicalSpace W] [TopologicalSpace M]

/-- **The values of a lift.**  On a disc with rim in the boundary a lift of the coboundary of a
class of the boundary takes, modulo `a`, the value of the class on the rim. -/
theorem coe_discValue_eq_evalLoop {j : C(M, W)} {a : ℂ} {x : singularCochain W ℂ 2}
    {b : singularCochain W (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    {v : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1}
    (hv : singularCochainMap ℤ _ 1 j b = v)
    (hb : ∀ s, singularCoboundary ℤ W _ 1 b s = ((x s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a))
    {D : C(closedBall (0 : ℂ) 1, W)} {μ : C(Circle, M)} (hμ : ∀ z, D (discRim z) = j (μ z)) :
    ((discValue x D : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) =
      singularCohomologyB.evalLoop ℤ _ (FundamentalGroup.circleLoop μ)
        (Submodule.Quotient.mk v) := by
  refine (discValue_comp (QuotientAddGroup.mk' (AddSubgroup.zmultiples a)) x D).symm.trans ?_
  rw [show (fun s => QuotientAddGroup.mk' (AddSubgroup.zmultiples a) (x s)) =
    singularCoboundary ℤ W _ 1 b from funext fun s => (hb s).symm, discValue_coboundary ℤ,
    evalLoop_circleLoop_mk, ← hv, loopValue_map]
  exact congrArg (loopValue b) (ContinuousMap.ext hμ)

/-- **Lifts of the coboundary of a class of the boundary.** -/
theorem exists_connectingLift [T2Space W] [CompactSpace W] [SimplyConnectedSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) {j : C(M, W)}
    (hj : Topology.IsEmbedding j) (hr : range j = (𝓡∂ 4).boundary W) {a : ℂ}
    (u : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1) :
    ∃ (x : relativeCocycles ℂ W ℂ ((𝓡∂ 4).boundary W) 2)
      (b : singularCochain W (ℂ ⧸ AddSubgroup.zmultiples a) 1)
      (v : singularCocyclesB ℤ M (ℂ ⧸ AddSubgroup.zmultiples a) 1),
      singularCochainMap ℤ _ 1 j b = v ∧ Submodule.Quotient.mk v = u ∧
        ∀ s, singularCoboundary ℤ W _ 1 b s = ((x.1 s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) := by
  classical
  have := Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace (X := W)
    (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  set b := singularCochainExtend ℤ _ 1 j v.1
  have hb : singularCochainMap ℤ _ 1 j b = v.1 :=
    singularCochainMap_singularCochainExtend 1 j hj.injective v.1
  have hδb : IsVanishingOn (singularCoboundary ℤ W _ 1 b) ((𝓡∂ 4).boundary W) := by
    rw [← hr]
    refine mem_relativeCochains_iff_isVanishingOn.1
      (mem_relativeCochains_range_of_singularCochainMap_eq_zero (R := ℤ) hj ?_)
    rw [singularCochainMap_singularCoboundary, hb]
    exact v.2
  -- a complex lift, and the integral cocycle of its coboundary
  let c : singularCochain W ℂ 2 := fun s =>
    if singularCoboundary ℤ W _ 1 b s = 0 then 0 else (singularCoboundary ℤ W _ 1 b s).out
  have hc : ∀ s, ((c s : ℂ) : ℂ ⧸ AddSubgroup.zmultiples a) = singularCoboundary ℤ W _ 1 b s :=
    fun s => by
      simp only [c]
      split_ifs with h
      · exact h.symm
      · exact Quotient.out_eq' _
  have hcb : IsVanishingOn c ((𝓡∂ 4).boundary W) := fun s hs => if_pos (hδb s hs)
  let π : ℂ →+ ℂ ⧸ AddSubgroup.zmultiples a := QuotientAddGroup.mk' (AddSubgroup.zmultiples a)
  have hδc : ∀ s, ∃ k : ℤ, k • a = singularCoboundary ℂ W ℂ 2 c s := fun s => by
    refine AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 ?_)
    have h := singularCoboundary_comp_addMonoidHom_ringChange ℂ ℤ π c
    rw [show π ∘ c = _ from funext hc, singularCoboundary_singularCoboundary] at h
    exact (congrFun h s).symm
  choose n hn using hδc
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨⟨c, mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 hcb,
      funext fun s => ?_⟩⟩, b, v, hb, rfl, fun s => (hc s).symm⟩
    rw [← hn, smul_zero]
    rfl
  let f : ℤ →+ ℂ := (zmultiplesHom ℂ) a
  have hfn : f ∘ n = singularCoboundary ℂ W ℂ 2 c := funext hn
  have hf : Function.Injective f := fun k l h => by
    simpa [f, ha] using h
  have hnr : n ∈ relativeCocycles ℤ W ℤ ((𝓡∂ 4).boundary W) 3 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 fun s hs => hf ?_, ?_⟩
    · exact ((hn s).trans (hcb.singularCoboundary ℂ s hs)).trans (map_zero f).symm
    · have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ f n
      rw [hfn, singularCoboundary_singularCoboundary] at h
      exact funext fun s => hf ((congrFun h s).symm.trans (map_zero f).symm)
  obtain ⟨e, he, hen⟩ := mem_relativeCoboundaries_succ_iff.1
    (Manifold.relativeCocycles_le_relativeCoboundaries oW (p := 0) rfl hnr)
  have h := singularCoboundary_comp_addMonoidHom_ringChange ℤ ℂ f e
  refine ⟨⟨c - f ∘ e, mem_relativeCocycles_iff.2 ⟨Submodule.sub_mem _
    (mem_relativeCochains_iff_isVanishingOn.2 hcb) ?_, ?_⟩⟩, b, v, hb, rfl, fun s => ?_⟩
  · exact mem_relativeCochains_iff_isVanishingOn.2 fun s hs =>
      (congrArg f (mem_relativeCochains_iff_isVanishingOn.1 he s hs)).trans (map_zero f)
  · rw [map_sub, h, hen, hfn, sub_self]
  · have h0 : π (f (e s)) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨e s, rfl⟩
    exact (hc s).symm.trans ((sub_zero _).symm.trans (congrArg _ h0.symm))

end FurtherNotions.QuadraticCorrection

end

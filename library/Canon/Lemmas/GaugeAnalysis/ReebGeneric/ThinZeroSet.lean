/-
Projections of regular zero sets to a parameter space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Thin projections of zero sets

If a map `F : A × C → J` has surjective derivative at its zeros and `J` has larger dimension than
`A`, the parameters `c` for which some `(a, c)` is a zero form a set of Hausdorff dimension less
than that of `C`.  Only the implicit function theorem is used.

## Main result

* `GaugeAnalysis.ReebGeneric.dense_compl_image_snd_zeros`.
-/

open Set Filter Topology Module
open scoped ContDiff ENNReal

namespace GaugeAnalysis.ReebGeneric

variable {A C J : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
  [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]

/-- The parameters of regular zeros fill a set with dense complement. -/
theorem dense_compl_image_snd_zeros (hdim : finrank ℝ A < finrank ℝ J) {F : A × C → J}
    {Z : Set (A × C)} (hF : ∀ q ∈ Z, ContDiffAt ℝ ∞ F q)
    (hsurj : ∀ q ∈ Z, Function.Surjective (fderiv ℝ F q)) (hzero : ∀ q ∈ Z, F q = 0) :
    Dense (Prod.snd '' Z)ᶜ := by
  have := FiniteDimensional.proper ℝ (A × C)
  rcases (finrank ℝ C).eq_zero_or_pos with hn | hpos
  · -- without parameters there are no regular zeros
    suffices Z = ∅ by simp [this, dense_univ]
    refine eq_empty_of_forall_notMem fun q hq => ?_
    have h := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ F q).toLinearMap)
      (hsurj q hq)
    rw [finrank_prod, hn] at h
    omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  refine dense_compl_of_dimH_lt_finrank ?_
  have hloc : ∀ q ∈ Z, ∃ U ∈ 𝓝[Z] q, dimH (Prod.snd '' U) ≤ n := by
    intro q hq
    set f' := fderiv ℝ F q
    have hs : HasStrictFDerivAt F f' q := (hF q hq).hasStrictFDerivAt (by simp)
    have hr : f'.range = ⊤ := LinearMap.range_eq_top.2 (hsurj q hq)
    have hker : f'.ker.ClosedComplemented :=
      f'.ker_closedComplemented_of_finiteDimensional_range
    set ψ := hs.implicitFunctionOfComplemented F f' hr hker (F q)
    obtain ⟨K, s, hs0, hlip⟩ :=
      (hs.to_implicitFunctionOfComplemented hr hker).exists_lipschitzOnWith
    set pr := fun x => (hs.implicitToOpenPartialHomeomorphOfComplemented F f' hr hker x).snd
    have hpr : Tendsto pr (𝓝 q) (𝓝 0) := by
      have hc := (hs.implicitToOpenPartialHomeomorphOfComplemented F f' hr hker).continuousAt
        (hs.mem_implicitToOpenPartialHomeomorphOfComplemented_source hr hker)
      have h := (continuous_snd.tendsto _).comp hc.tendsto
      rw [hs.implicitToOpenPartialHomeomorphOfComplemented_self hr hker] at h
      exact h
    refine ⟨Z ∩ {x | hs.implicitFunctionOfComplemented F f' hr hker (F x) (pr x) = x ∧ pr x ∈ s},
      ?_, ?_⟩
    · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((hs.eq_implicitFunctionOfComplemented hr hker).and (hpr hs0)))
    · have hsub : Prod.snd '' (Z ∩ {x | hs.implicitFunctionOfComplemented F f' hr hker (F x) (pr x)
          = x ∧ pr x ∈ s}) ⊆ (Prod.snd ∘ ψ) '' s := by
        rintro _ ⟨x, ⟨hxZ, hx, hxs⟩, rfl⟩
        refine ⟨pr x, hxs, congrArg Prod.snd ?_⟩
        have e : ψ = hs.implicitFunctionOfComplemented F f' hr hker (F x) := by
          simp only [ψ, hzero q hq, hzero x hxZ]
        rw [e]
        exact hx
      refine (dimH_mono hsub).trans ?_
      refine (LipschitzOnWith.dimH_image_le
        (LipschitzWith.prod_snd.comp_lipschitzOnWith hlip)).trans ?_
      refine (dimH_mono (subset_univ s)).trans ?_
      rw [Real.dimH_univ_eq_finrank]
      have hrn := f'.toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 (hsurj q hq), finrank_top, finrank_prod, hn] at hrn
      exact_mod_cast (by omega : finrank ℝ ↥f'.ker ≤ n)
  choose! U hU hdimU using hloc
  obtain ⟨t, htZ, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hU
  have hcov' : Prod.snd '' Z ⊆ ⋃ q ∈ t, Prod.snd '' U q := by
    rw [← image_iUnion₂]
    exact image_mono hcov
  refine ((dimH_mono hcov').trans ?_).trans_lt (b := (n : ℝ≥0∞)) ?_
  · rw [dimH_bUnion htc]
    exact iSup₂_le fun q hq => hdimU q (htZ hq)
  · rw [hn]
    exact_mod_cast Nat.lt_succ_self n

end GaugeAnalysis.ReebGeneric

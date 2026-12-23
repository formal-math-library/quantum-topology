import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Two derivatives of a map read in other coordinates

If a map is, near a point of a set of unique differentiability, `z ↦ c + L (F (T z))` with `L`
linear, its first two derivatives are those given by the chain rule.
-/

open Filter Set
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chain rule to second order for `z ↦ c + L (G (T z))` within a set that `T` keeps. -/
theorem fderivWithin_and_iteratedFDerivWithin_two_conj {s : Set E} (hs : UniqueDiffOn ℝ s) {a : E}
    (ha : a ∈ s) {T : E → E} {G G' : E → F} (L : F →L[ℝ] F) (c : F) (hmaps : ∀ z, T z ∈ s)
    (hT : ContDiffWithinAt ℝ 2 T s a) (hG : ContDiffWithinAt ℝ 2 G s (T a))
    (heq : ∀ᶠ z in 𝓝[s] a, G' z = c + L (G (T z))) :
    fderivWithin ℝ G' s a = L.comp ((fderivWithin ℝ G s (T a)).comp (fderivWithin ℝ T s a)) ∧
      ∀ v u : E, iteratedFDerivWithin ℝ 2 G' s a ![v, u] =
        L (iteratedFDerivWithin ℝ 2 G s (T a) ![fderivWithin ℝ T s a v, fderivWithin ℝ T s a u]) +
          L (fderivWithin ℝ G s (T a) (iteratedFDerivWithin ℝ 2 T s a ![v, u])) := by
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≠ ∞ := by decide
  have htend : Tendsto T (𝓝[s] a) (𝓝[s] (T a)) :=
    tendsto_nhdsWithin_iff.2 ⟨hT.continuousWithinAt.tendsto, Eventually.of_forall hmaps⟩
  have hTe : ∀ᶠ z in 𝓝[s] a, ContDiffWithinAt ℝ 2 T s z := by
    have := hT.eventually (by decide)
    rwa [insert_eq_of_mem ha] at this
  have hGe : ∀ᶠ z in 𝓝[s] a, ContDiffWithinAt ℝ 2 G s (T z) := by
    have := hG.eventually (by decide)
    rw [insert_eq_of_mem (hmaps a)] at this
    exact htend.eventually this
  have key : ∀ᶠ z in 𝓝[s] a, fderivWithin ℝ G' s z =
      L.comp ((fderivWithin ℝ G s (T z)).comp (fderivWithin ℝ T s z)) := by
    filter_upwards [eventually_eventually_nhdsWithin.2 heq, hTe, hGe, self_mem_nhdsWithin]
      with z hz hzT hzG hzs
    have h1 : HasFDerivWithinAt (fun w => c + L (G (T w)))
        (L.comp ((fderivWithin ℝ G s (T z)).comp (fderivWithin ℝ T s z))) s z :=
      (L.hasFDerivAt.comp_hasFDerivWithinAt z
        ((hzG.differentiableWithinAt (by decide)).hasFDerivWithinAt.comp z
          (hzT.differentiableWithinAt (by decide)).hasFDerivWithinAt
          fun w _ => hmaps w)).const_add c
    exact (h1.congr_of_eventuallyEq hz (hz.self_of_nhdsWithin hzs)).fderivWithin (hs z hzs)
  refine ⟨key.self_of_nhdsWithin ha, fun v u => ?_⟩
  have dG : DifferentiableWithinAt ℝ (fun y => fderivWithin ℝ G s y) s (T a) :=
    (hG.fderivWithin_right hs (m := 1) (by norm_num) (hmaps a)).differentiableWithinAt (by decide)
  have dT : DifferentiableWithinAt ℝ (fun y => fderivWithin ℝ T s y) s a :=
    (hT.fderivWithin_right hs (m := 1) (by norm_num) ha).differentiableWithinAt (by decide)
  have hd : HasFDerivWithinAt (fun z => fderivWithin ℝ G s (T z))
      ((fderivWithin ℝ (fderivWithin ℝ G s) s (T a)).comp (fderivWithin ℝ T s a)) s a :=
    dG.hasFDerivWithinAt.comp a (hT.differentiableWithinAt (by decide)).hasFDerivWithinAt
      fun w _ => hmaps w
  have hLc : HasFDerivWithinAt (fun _ : E => L) (0 : E →L[ℝ] F →L[ℝ] F) s a :=
    hasFDerivWithinAt_const L a s
  have hfull := hLc.clm_comp (hd.clm_comp dT.hasFDerivWithinAt)
  rw [iteratedFDerivWithin_two_apply' _ hs ha, iteratedFDerivWithin_two_apply' _ hs (hmaps a),
    iteratedFDerivWithin_two_apply' _ hs ha]
  have e : fderivWithin ℝ (fderivWithin ℝ G' s) s a = _ :=
    (hfull.congr_of_eventuallyEq key (key.self_of_nhdsWithin ha)).fderivWithin (hs a ha)
  rw [e]
  simp [add_comm]

/-
Regular values of a function on a regular level of a Fredholm map.
-/
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FloerAnalysis.SS.RegularLevel
import Mathlib.Analysis.LocallyConvex.HahnBanach

/-!
# Regular values on a regular level

Near a point where the derivative of a smooth map of Banach spaces is onto with a kernel of finite
dimension, its level is a manifold of this dimension.  By the theorem of Morse and Sard almost every
value of a smooth map from there to a space of finite dimension is regular on the level: at the
points of the level with this value the two derivatives together are onto.

## Main results

* `SeidelSmith.exists_nhds_ae_surjective_prodMk`: the regular values.
-/

open Set Filter MeasureTheory Module FloerAnalysis
open scoped ContDiff Topology

namespace SeidelSmith

/-- **Regular values on a level.** Near a point where the level of `f` is regular of finite
dimension almost every value `c` of `g` is regular on it. -/
theorem exists_nhds_ae_surjective_prodMk {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [μ.IsAddHaarMeasure] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f U) {g : E → G} (hg : ContDiffOn ℝ ∞ g U) {a : E} (ha : a ∈ U)
    (hs : Function.Surjective (fderiv ℝ f a)) [FiniteDimensional ℝ (fderiv ℝ f a).ker] :
    ∃ N ∈ 𝓝 a, N ⊆ U ∧ ∀ᵐ c ∂μ, ∀ x ∈ N, f x = f a → g x = c →
      Function.Surjective fun v => (fderiv ℝ f x v, fderiv ℝ g x v) := by
  obtain ⟨Φ, haΦ, hΦU, -, -, hΦ', hsurj, hlevel, -⟩ := exists_levelChart (r := ∞) (by simp) hU hf
    ha hs (Submodule.ClosedComplemented.of_finiteDimensional _)
  set K := (fderiv ℝ f a).ker
  set s : K → E := fun k => Φ.symm k
  have hT : IsOpen {k : K | (k : E) ∈ Φ.target} := Φ.open_target.preimage continuous_subtype_val
  have hmem : ∀ k ∈ {k : K | (k : E) ∈ Φ.target}, s k ∈ Φ.source := fun k hk => Φ.map_target hk
  have hsd : ContDiffOn ℝ ∞ s {k : K | (k : E) ∈ Φ.target} :=
    hΦ'.comp K.subtypeL.contDiff.contDiffOn fun k hk => hk
  have hgs : ContDiffOn ℝ ∞ (g ∘ s) {k : K | (k : E) ∈ Φ.target} :=
    hg.comp hsd fun k hk => hΦU (hmem k hk)
  have h0 := MorseSard.addHaar_image_not_surjective_fderiv_eq_zero μ (r := finrank ℝ K + 1)
    (by omega) (by omega) hT (hgs.of_le (by exact_mod_cast le_top))
  refine ⟨Φ.source, Φ.open_source.mem_nhds haΦ, hΦU, ?_⟩
  filter_upwards [compl_mem_ae_iff.2 h0] with c hc x hx hfx hgx
  set k : K := ⟨Φ x, (hlevel x hx).1 hfx⟩ with hk
  have hkT : k ∈ {k : K | (k : E) ∈ Φ.target} := Φ.map_source hx
  have hsk : s k = x := Φ.left_inv hx
  have hreg : Function.Surjective (fderiv ℝ (g ∘ s) k) := by_contra fun h =>
    hc ⟨k, ⟨hkT, h⟩, (congrArg g hsk).trans hgx⟩
  have hds : HasFDerivAt s (fderiv ℝ s k) k :=
    ((hsd.contDiffAt (hT.mem_nhds hkT)).differentiableAt (by simp)).hasFDerivAt
  have hdf : HasFDerivAt f (fderiv ℝ f x) (s k) := by
    rw [hsk]
    exact ((hf.contDiffAt (hU.mem_nhds (hΦU hx))).differentiableAt (by simp)).hasFDerivAt
  have hdg : HasFDerivAt g (fderiv ℝ g x) (s k) := by
    rw [hsk]
    exact ((hg.contDiffAt (hU.mem_nhds (hΦU hx))).differentiableAt (by simp)).hasFDerivAt
  have hconst : f ∘ s =ᶠ[𝓝 k] fun _ => f a := by
    filter_upwards [hT.mem_nhds hkT] with k' hk'
    refine (hlevel _ (hmem k' hk')).2 ?_
    rw [show Φ (s k') = k' from Φ.right_inv hk']
    exact k'.2
  have hzero : (fderiv ℝ f x).comp (fderiv ℝ s k) = 0 :=
    (hdf.comp k hds).unique ((hasFDerivAt_const (f a) k).congr_of_eventuallyEq hconst)
  rw [(hdg.comp k hds).fderiv] at hreg
  rintro ⟨y, z⟩
  obtain ⟨v, hv⟩ := hsurj x hx y
  obtain ⟨w, hw⟩ := hreg (z - fderiv ℝ g x v)
  refine ⟨v + fderiv ℝ s k w, Prod.ext ?_ ?_⟩
  · show fderiv ℝ f x (v + fderiv ℝ s k w) = y
    rw [map_add, hv, show fderiv ℝ f x (fderiv ℝ s k w) = 0 from DFunLike.congr_fun hzero w,
      add_zero]
  · show fderiv ℝ g x (v + fderiv ℝ s k w) = z
    rw [map_add, show fderiv ℝ g x (fderiv ℝ s k w) = _ from hw]
    abel

end SeidelSmith

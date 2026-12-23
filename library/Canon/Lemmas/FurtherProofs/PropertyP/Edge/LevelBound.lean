/-
A smooth function that is not negative on a regular level falls at most linearly off it.
-/
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.NhdsSet

/-!
# Functions near a regular level

A smooth function that is not negative on the compact regular level zero of `h` is at least
`-C |h|` near that level.

## Main results

* `FurtherProofs.PropertyP.exists_neg_mul_abs_le`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] {h f : M → ℝ}

/-- Near a regular zero of `h` a smooth function that is not negative on the zeros of `h` is at
least `-C |h|`. -/
private theorem exists_local_bound (hh : ContMDiff J 𝓘(ℝ, ℝ) ∞ h) (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hf0 : ∀ x, h x = 0 → 0 ≤ f x) {p : M} (hp : h p = 0) (hreg : mfderiv J 𝓘(ℝ, ℝ) h p ≠ 0) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝 p, -(C * |h x|) ≤ f x := by
  have hsurj : Surjective (mfderiv J 𝓘(ℝ, ℝ) h p) := by
    let L : F →L[ℝ] ℝ := mfderiv J 𝓘(ℝ, ℝ) h p
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := DFunLike.ne_iff.1 (show L ≠ 0 from hreg)
    exact fun w : ℝ => ⟨(w / L v) • v, show L ((w / L v) • v) = w by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
  obtain ⟨P, e, hpe, -, -, he, -, hes⟩ := Manifold.exists_submersionChart hh hsurj
  have he2 : ∀ y ∈ e.source, (e y).2 = h y := fun y hy => by rw [he y hy]; rfl
  have hg : ContDiffAt ℝ ∞ (f ∘ e.symm) (e p) :=
    ((hf.comp_contMDiffOn hes).contDiffOn).contDiffAt (e.open_target.mem_nhds (e.map_source hpe))
  obtain ⟨C, t, ht, hC⟩ := (hg.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  have hep : ((e p).1, (0 : ℝ)) = e p := Prod.ext rfl ((he2 p hpe).trans hp).symm
  refine ⟨C, C.2, ?_⟩
  have hcont : ContinuousAt (fun y => ((e y).1, (0 : ℝ))) p :=
    (continuousAt_fst.comp (e.continuousAt hpe)).prodMk continuousAt_const
  filter_upwards [e.open_source.mem_nhds hpe, (e.continuousAt hpe).preimage_mem_nhds ht,
    hcont.preimage_mem_nhds (t := t ∩ e.target)
      (by rw [hep]; exact inter_mem ht (e.open_target.mem_nhds (e.map_source hpe)))] with y hy h1 h2
  have h3 := hC.dist_le_mul _ h1 _ h2.1
  have h4 : dist (e y) ((e y).1, (0 : ℝ)) = |h y| := by
    rw [Prod.dist_eq, dist_self, he2 y hy, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg _)]
  have h5 : 0 ≤ f (e.symm ((e y).1, (0 : ℝ))) := hf0 _ <| by
    rw [← he2 _ (e.map_target h2.2), e.right_inv h2.2]
  rw [h4, comp_apply, comp_apply, e.left_inv hy, Real.dist_eq] at h3
  linarith [(abs_le.1 h3).1]

/-- **Functions near a regular level.** A smooth function that is not negative on the compact
regular level zero of `h` is at least `-C |h|` near that level. -/
theorem exists_neg_mul_abs_le (hh : ContMDiff J 𝓘(ℝ, ℝ) ∞ h) (hf : ContMDiff J 𝓘(ℝ, ℝ) ∞ f)
    (hK : IsCompact {x | h x = 0}) (hreg : ∀ x, h x = 0 → mfderiv J 𝓘(ℝ, ℝ) h x ≠ 0)
    (hf0 : ∀ x, h x = 0 → 0 ≤ f x) :
    ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ {x | h x = 0}, -(C * |h x|) ≤ f x := by
  refine hK.induction_on (p := fun S => ∃ C, 0 ≤ C ∧ ∀ᶠ x in 𝓝ˢ S, -(C * |h x|) ≤ f x)
    ⟨0, le_rfl, by simp⟩ (fun S T hST ⟨C, hC, h⟩ => ⟨C, hC, h.filter_mono (nhdsSet_mono hST)⟩)
    (fun S T ⟨C, hC, h1⟩ ⟨D, hD, h2⟩ => ⟨max C D, hC.trans (le_max_left _ _), ?_⟩) fun x hx => ?_
  · rw [nhdsSet_union, eventually_sup]
    constructor
    · filter_upwards [h1] with x hx
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hx
    · filter_upwards [h2] with x hx
      exact le_trans (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))) hx
  · obtain ⟨C, hC, hx'⟩ := exists_local_bound hh hf hf0 hx (hreg x hx)
    obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hx'
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hxO), C, hC,
      eventually_of_mem hOo.mem_nhdsSet_self hO⟩

end FurtherProofs.PropertyP

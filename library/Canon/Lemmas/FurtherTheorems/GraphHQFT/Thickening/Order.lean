/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Push
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Strict derivatives within a set and the order of coordinates

A map that is strictly differentiable within a set at the points of a compact set `K`, which it
fixes, keeps the order of the coordinate in which two points near `K` differ most if its
derivatives do.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.HasStrictDerivWithinAt`: strict differentiability within a set.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.hasStrictDerivWithinAt_of_convex`: continuously
  differentiable maps on convex sets are strictly differentiable.
* `FurtherTheorems.GraphHQFT.Thickening.exists_keepsOrder`: the order of coordinates near a compact
  set.
-/

open Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The map `f` is **strictly differentiable within `D`** at `p`: its difference quotients between
points of `D` tend to those of `L`. -/
def HasStrictDerivWithinAt (f : E → F) (L : E →L[ℝ] F) (D : Set E) (p : E) : Prop :=
  HasFDerivAtFilter f L (𝓝[D ×ˢ D] (p, p))

variable {f : E → F} {L : E →L[ℝ] F} {D : Set E} {p : E}

theorem HasStrictDerivWithinAt.eventually (h : HasStrictDerivWithinAt f L D p) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ q in 𝓝[D ×ˢ D] (p, p),
      ‖f q.1 - f q.2 - L (q.1 - q.2)‖ ≤ ε * ‖q.1 - q.2‖ :=
  h.isLittleO.def hε

theorem HasStrictDerivWithinAt.hasFDerivWithinAt (h : HasStrictDerivWithinAt f L D p)
    (hp : p ∈ D) : HasFDerivWithinAt f L D p := by
  refine HasFDerivAtFilter.mono h ?_
  rw [nhdsWithin_prod_eq]
  exact prod_mono le_rfl (le_inf (pure_le_nhds p) (by simpa using hp))

theorem HasStrictDerivWithinAt.continuousWithinAt (h : HasStrictDerivWithinAt f L D p)
    (hp : p ∈ D) : ContinuousWithinAt f D p :=
  (h.hasFDerivWithinAt hp).continuousWithinAt

theorem HasStrictDerivWithinAt.mono {D' : Set E} (h : HasStrictDerivWithinAt f L D p)
    (hD : D' ⊆ D) : HasStrictDerivWithinAt f L D' p :=
  HasFDerivAtFilter.mono h (nhdsWithin_mono _ (prod_mono hD hD))

theorem HasStrictDerivWithinAt.congr {g : E → F} (h : HasStrictDerivWithinAt f L D p)
    (hg : ∀ᶠ q in 𝓝[D] p, g q = f q) : HasStrictDerivWithinAt g L D p := by
  refine HasFDerivAtFilter.congr_of_eventuallyEq h ?_
  rw [nhdsWithin_prod_eq]
  filter_upwards [prod_mem_prod hg hg] with q hq
  exact Prod.ext hq.1 hq.2

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem tendsto_prodMap {D' : Set F} (hf : ContinuousWithinAt f D p)
    (hm : ∀ᶠ q in 𝓝[D] p, f q ∈ D') :
    Tendsto (Prod.map f f) (𝓝[D ×ˢ D] (p, p)) (𝓝[D' ×ˢ D'] (f p, f p)) := by
  have h := tendsto_nhdsWithin_iff.2 ⟨hf.tendsto, hm⟩
  rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq]
  exact h.prodMap h

theorem HasStrictDerivWithinAt.comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G}
    {L' : F →L[ℝ] G} {D' : Set F} (hg : HasStrictDerivWithinAt g L' D' (f p))
    (hf : HasStrictDerivWithinAt f L D p) (hp : p ∈ D) (hm : ∀ᶠ q in 𝓝[D] p, f q ∈ D') :
    HasStrictDerivWithinAt (fun q => g (f q)) (L'.comp L) D p :=
  HasFDerivAtFilter.comp hg hf (tendsto_prodMap (hf.continuousWithinAt hp) hm)

/-- A continuous right divisor of a strictly differentiable map by another with injective
derivative is strictly differentiable. -/
theorem HasStrictDerivWithinAt.of_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : F → G} {h : E → G} {L' : F →L[ℝ] G} {M : G →L[ℝ] F} {L'' : E →L[ℝ] G} {D' : Set F}
    (hg : HasStrictDerivWithinAt g L' D' (f p)) (hM : Function.LeftInverse M L')
    (hh : HasStrictDerivWithinAt h L'' D p) (hf : ContinuousWithinAt f D p)
    (hm : ∀ᶠ q in 𝓝[D] p, f q ∈ D') (hgf : ∀ᶠ q in 𝓝[D] p, g (f q) = h q) :
    HasStrictDerivWithinAt f (M.comp L'') D p := by
  refine HasFDerivAtFilter.of_comp_of_leftInverse (tendsto_prodMap hf hm) hg hh ?_ hM
  rw [nhdsWithin_prod_eq]
  filter_upwards [prod_mem_prod hgf hgf] with q hq
  exact Prod.ext hq.1 hq.2

theorem hasStrictDerivWithinAt_affine (M : E →L[ℝ] F) (c : F) :
    HasStrictDerivWithinAt (fun q => M q + c) M D p := by
  refine .of_isLittleO ?_
  simp

/-- A continuously differentiable map on a convex set is strictly differentiable within it. -/
theorem hasStrictDerivWithinAt_of_convex (hD : Convex ℝ D) (hp : p ∈ D)
    (hf : ContDiffWithinAt ℝ 1 f D p) (hL : HasFDerivWithinAt f L D p)
    (hu : UniqueDiffWithinAt ℝ D p) : HasStrictDerivWithinAt f L D p := by
  obtain ⟨u, hu', -, -, f', hf', hc⟩ := (contDiffWithinAt_succ_iff_hasFDerivWithinAt' (n := 0)
    (by simp)).1 (by simpa using hf)
  rw [insert_eq_of_mem hp] at hu'
  have hL' : L = f' p := hu.eq hL (hf' p (mem_of_mem_nhdsWithin hp hu'))
  refine .of_isLittleO (isLittleO_iff.2 fun c hc₀ => ?_)
  have hn : {x | ‖f' x - f' p‖ ≤ c} ∈ 𝓝[D] p :=
    ((hc.continuousWithinAt.sub continuousWithinAt_const).norm).eventually_le_const
      (by simpa using hc₀)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hu' hn)
  rw [nhdsWithin_prod_eq]
  have hB' : Metric.ball p r ∩ D ∈ 𝓝[D] p :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hr)) self_mem_nhdsWithin
  filter_upwards [prod_mem_prod hB' hB'] with q hq
  rw [hL']
  exact ((convex_ball p r).inter hD).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x hx => (hf' x (hB hx).1).mono inter_subset_right) (fun x hx => (hB hx).2) hq.2 hq.1

/-- The strict derivative is nearly the difference quotient in the directions that do not leave the
set, at all points near `p`. -/
theorem HasStrictDerivWithinAt.eventually_smul (h : HasStrictDerivWithinAt f L D p) {ε : ℝ}
    (hε : 0 < ε) (v : E) : ∀ᶠ q in 𝓝[D] p, (∀ᶠ t : ℝ in 𝓝[>] 0, q + t • v ∈ D) →
      ∀ᶠ t : ℝ in 𝓝[>] 0, ‖f (q + t • v) - f q - t • L v‖ ≤ ε * (t * ‖v‖) := by
  have h₁ := h.eventually hε
  rw [nhdsWithin_prod_eq] at h₁
  obtain ⟨A, hA, B, hB, h₂⟩ := mem_prod_iff.1 h₁
  obtain ⟨U, hU, hpU, hUs⟩ := mem_nhdsWithin.1 (inter_mem hA hB)
  filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hpU)) self_mem_nhdsWithin]
    with q hq hv
  have hc : Tendsto (fun t : ℝ => q + t • v) (𝓝[>] 0) (𝓝 q) := by
    have : Continuous fun t : ℝ => q + t • v := by fun_prop
    exact (this.tendsto' 0 q (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [hv, hc (hU.mem_nhds hq.1), self_mem_nhdsWithin] with t ht ht' (ht₀ : 0 < t)
  have h₃ := h₂ (mk_mem_prod (hUs ⟨ht', ht⟩).1 (hUs hq).2)
  simpa [norm_smul, abs_of_pos ht₀] using h₃

/-- The derivatives of a map that is strictly differentiable within `D` at the points of `K` are
continuous on `K`, in the directions that do not leave `D`. -/
theorem continuousOn_strictDeriv {K : Set E} (hKD : K ⊆ D) {L : E → E →L[ℝ] F}
    (hL : ∀ p ∈ K, HasStrictDerivWithinAt f (L p) D p) {v : E}
    (hv : ∀ p ∈ K, ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v ∈ D) : ContinuousOn (fun p => L p v) K := by
  intro p hp
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / (3 * (‖v‖ + 1)) := by positivity
  filter_upwards [nhdsWithin_mono p hKD ((hL p hp).eventually_smul hε' v), self_mem_nhdsWithin]
    with q hq hqK
  have hq' := ((hL q hqK).eventually_smul hε' v).self_of_nhdsWithin (hKD hqK) (hv q hqK)
  obtain ⟨t, h₁, h₂, ht : 0 < t⟩ := ((hq (hv q hqK)).and (hq'.and self_mem_nhdsWithin)).exists
  have h₃ : ‖t • (L q v - L p v)‖ ≤ 2 * (ε / (3 * (‖v‖ + 1)) * (t * ‖v‖)) := by
    have e : t • (L q v - L p v) = f (q + t • v) - f q - t • L p v -
        (f (q + t • v) - f q - t • L q v) := by
      rw [smul_sub]
      abel
    rw [e]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h₃
  rw [dist_eq_norm]
  have h₄ : ‖L q v - L p v‖ ≤ 2 * (ε / (3 * (‖v‖ + 1)) * ‖v‖) :=
    le_of_mul_le_mul_left (by linarith) ht
  have h₅ : ε / (3 * (‖v‖ + 1)) * ‖v‖ ≤ ε / 3 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg v]
  linarith

/-- **The order of coordinates near a compact set.**  Let `f` fix the points of the compact set `K`
and let its strict derivatives at these points keep the order of the largest coordinate.  Then `f`
keeps, near `K`, the order of the coordinate in which two points differ most. -/
theorem exists_keepsOrder {K D : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKD : K ⊆ D)
    {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hfix : ∀ p ∈ K, f p = p) {m : ℝ} (hm : 0 < m) (hm₁ : m < 1)
    (hf : ∀ p ∈ K, ∃ L, HasStrictDerivWithinAt f L D p ∧
      ∀ i w, ‖w‖ ≤ coord i w → 2 * m * ‖w‖ ≤ coord i (L w)) :
    ∃ N, IsOpen N ∧ K ⊆ N ∧ ∀ p ∈ N ∩ D, ∀ q ∈ N ∩ D, KeepsOrder m f p q := by
  have key : ∀ᶠ r in 𝓝ˢ (K ×ˢ K), r.1 ∈ D → r.2 ∈ D → KeepsOrder m f r.1 r.2 := by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨p, q⟩ ⟨hp : p ∈ K, hq : q ∈ K⟩
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨L, hL, hLm⟩ := hf p hp
      have h := eventually_nhdsWithin_iff.1 (hL.eventually hm)
      filter_upwards [h] with r hr h₁ h₂ i hi
      have h₃ := hr ⟨h₁, h₂⟩
      have h₄ := hLm i (r.2 - r.1) (by
        rw [map_sub, ← dist_eq_norm, dist_comm]
        exact hi)
      have h₅ : |coord i (f r.1 - f r.2 - L (r.1 - r.2))| ≤ ‖f r.1 - f r.2 - L (r.1 - r.2)‖ := by
        simpa using abs_coord_sub_le i (f r.1 - f r.2 - L (r.1 - r.2)) 0
      have h₆ := (abs_le.1 (h₅.trans h₃)).2
      rw [← dist_eq_norm, dist_comm] at h₄
      rw [← dist_eq_norm, map_sub, map_sub, map_sub, map_sub] at h₆
      rw [map_sub, map_sub] at h₄
      linarith
    · have hall : ∀ i : Fin 3, ∀ᶠ r : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) in 𝓝 (p, q), r.1 ∈ D → r.2 ∈ D →
          dist r.1 r.2 ≤ coord i r.2 - coord i r.1 →
            m * dist r.1 r.2 ≤ coord i (f r.2) - coord i (f r.1) := by
        intro i
        have hd : 0 < dist p q := dist_pos.2 hpq
        rcases lt_or_ge (coord i q - coord i p) (dist p q) with hlt | hge
        · have h : ContinuousAt (fun r : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
              coord i r.2 - coord i r.1 - dist r.1 r.2) (p, q) := by fun_prop
          filter_upwards [h.tendsto.eventually_lt_const (sub_neg.2 hlt)] with r hr _ _ h'
          linarith
        · obtain ⟨L, hL, -⟩ := hf p hp
          obtain ⟨L', hL', -⟩ := hf q hq
          have hc : Tendsto (fun r : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
              coord i (f r.2) - coord i (f r.1) - m * dist r.1 r.2) (𝓝[D] p ×ˢ 𝓝[D] q)
              (𝓝 (coord i (f q) - coord i (f p) - m * dist p q)) := by
            have h₁ := (hL.continuousWithinAt (hKD hp)).tendsto.comp
              (tendsto_fst (f := 𝓝[D] p) (g := 𝓝[D] q))
            have h₂ := (hL'.continuousWithinAt (hKD hq)).tendsto.comp
              (tendsto_snd (f := 𝓝[D] p) (g := 𝓝[D] q))
            refine ((((coord i).continuous.tendsto _).comp h₂).sub
              (((coord i).continuous.tendsto _).comp h₁)).sub (Tendsto.const_mul _ ?_)
            exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.comp tendsto_fst).dist
              (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.comp tendsto_snd)
          have h := hc.eventually_const_lt (u := 0) (by rw [hfix p hp, hfix q hq]; nlinarith)
          rw [← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h
          filter_upwards [h] with r hr h₁ h₂ _
          linarith [hr ⟨h₁, h₂⟩]
      filter_upwards [eventually_all.2 hall] with r hr h₁ h₂ i using hr i h₁ h₂
  rw [hK.nhdsSet_prod_eq hK] at key
  obtain ⟨A, hA, B, hB, h⟩ := mem_prod_iff.1 key
  obtain ⟨N, hN, hKN, hNs⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hA hB)
  exact ⟨N, hN, hKN, fun p hp q hq => h (mk_mem_prod (hNs hp.1).1 (hNs hq.1).2) hp.2 hq.2⟩

end FurtherTheorems.GraphHQFT.Thickening

end

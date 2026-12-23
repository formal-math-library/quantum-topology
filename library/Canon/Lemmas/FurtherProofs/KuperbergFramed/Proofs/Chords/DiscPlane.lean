/-
The equation of a meridian disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscMap

/-!
# The equation of a meridian disc

The last coordinate of a chart around a meridian disc is a regular equation of the disc. Near the
disc it distinguishes the disc from the handlebody without the discs.

## Main results

* `FurtherProofs.KuperbergFramed.contMDiffAt_symm_snd`,
  `FurtherProofs.KuperbergFramed.mfderiv_symm_snd_ne_zero`: the equation is smooth and regular.
* `FurtherProofs.KuperbergFramed.eventually_mem_iff_of_mem_meridianDisc`,
  `FurtherProofs.KuperbergFramed.eventually_symm_snd_eq_zero_iff`: its zeros near the disc.
-/

open Set Metric Filter Function Topology Manifold Canon.Chartwise
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {k : M → ℝ}

/-- The equation of a meridian disc is smooth. -/
theorem contMDiffAt_symm_snd {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e)
    {p : M} (hp : p ∈ e.target) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q => (e.symm q).2) p :=
  (contDiff_snd.contMDiff.comp_contMDiffOn he.contMDiffOn_symm).contMDiffAt
    (e.open_target.mem_nhds hp)

/-- The equation of a meridian disc is regular. -/
theorem mfderiv_symm_snd_ne_zero {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : IsMeridianChart k e)
    {p : M} (hp : p ∈ e.target) : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q => (e.symm q).2) p ≠ 0 := fun h => by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ e.source, e q = p := ⟨_, e.map_target hp, e.right_inv hp⟩
  have h1 : (fun x => (e.symm x).2) ∘ e =ᶠ[𝓝 q] Prod.snd := by
    filter_upwards [e.open_source.mem_nhds hq] with x hx
    exact congrArg Prod.snd (e.left_inv hx)
  have h2 := mfderiv_comp_apply q ((contMDiffAt_symm_snd he hp).mdifferentiableAt (by simp))
    ((he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp))
    ((0, 1) : ℂ × ℝ)
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv, h] at h2
  have h3 : fderiv ℝ (Prod.snd : ℂ × ℝ → ℝ) q (0, 1) = 1 := by
    rw [(hasFDerivAt_snd (𝕜 := ℝ)).fderiv]
    rfl
  exact one_ne_zero (α := ℝ) (h3.symm.trans h2)

/-- **Near a point of a meridian disc** the handlebody without the discs is the side of the surface
without the middle plane of the chart. -/
theorem eventually_mem_iff_of_mem_meridianDisc [T2Space M] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) {U : Set M}
    (hU : U = ({p | 0 ≤ k p} \ {p | k p ≤ 0}) \ ⋃ j, meridianDisc (e j)) {j : Fin g} {p : M}
    (hp : p ∈ meridianDisc (e j)) : ∀ᶠ q in 𝓝 p, q ∈ U ↔ 0 < k q ∧ ((e j).symm q).2 ≠ 0 := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ i, i ≠ j → q ∉ meridianDisc (e i) :=
    eventually_all.2 fun i => by
      by_cases hij : i = j
      · simp [hij]
      · filter_upwards [(isCompact_meridianDisc (he i)).isClosed.isOpen_compl.mem_nhds
          (disjoint_right.1 (hd hij) hp)] with q hq _ using hq
  obtain ⟨x, hx, rfl⟩ := hp
  filter_upwards [h1, (e j).open_target.mem_nhds ((e j).map_source ((he j).disc_subset hx))]
    with q hq hqt
  have h2 : q ∈ U ↔ 0 < k q ∧ q ∉ meridianDisc (e j) := by
    rw [hU]
    refine ⟨fun h => ⟨not_le.1 h.1.2, fun h' => h.2 (mem_iUnion.2 ⟨j, h'⟩)⟩, fun h =>
      ⟨⟨h.1.le, h.1.not_ge⟩, fun h' => ?_⟩⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    by_cases hij : i = j
    · exact h.2 (hij ▸ hi)
    · exact hq i hij hi
  rw [h2]
  refine and_congr_right fun hq0 => not_congr ⟨?_, fun h =>
    ⟨(e j).symm q, ⟨mem_closedBall_zero_iff.2 ?_, h⟩, (e j).right_inv hqt⟩⟩
  · rintro ⟨x, hx, rfl⟩
    rw [(e j).left_inv ((he j).disc_subset hx)]
    exact hx.2
  · refine (((he j).pos_iff _ ((e j).map_target hqt)).1 ?_).le
    rwa [(e j).right_inv hqt]

/-- **Near an inner point of a meridian disc** the handlebody without the discs is the complement of
the middle plane of the chart. -/
theorem eventually_symm_snd_eq_zero_iff [T2Space M] (hk : Continuous k) {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) {U : Set M}
    (hU : U = ({p | 0 ≤ k p} \ {p | k p ≤ 0}) \ ⋃ j, meridianDisc (e j)) (j : Fin g) {z : ℂ}
    (hz : ‖z‖ < 1) : ∀ᶠ q in 𝓝 (e j (z, 0)), ((e j).symm q).2 = 0 ↔ q ∉ U := by
  have hzs : (z, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) :=
    ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  filter_upwards [eventually_mem_iff_of_mem_meridianDisc he hd hU (mem_image_of_mem (e j) hzs),
    hk.continuousAt.eventually (lt_mem_nhds (((he j).pos_iff _ ((he j).disc_subset hzs)).2 hz))]
    with q hq hq0
  rw [hq, not_and_not_right]
  exact ⟨fun h _ => h, fun h => h hq0⟩

end FurtherProofs.KuperbergFramed

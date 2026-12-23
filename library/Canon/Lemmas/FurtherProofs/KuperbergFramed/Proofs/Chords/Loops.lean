/-
Loops near the boundary.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.ChordVelocity

/-!
# Loops near the boundary

Two charts of a 3-manifold have the same source. A point moves along a line of the second chart, is
pushed, and returns against the direction of the lines of the first chart. Near the boundary of the
source, where the lines are short, such a loop is small; it is impossible where some function
increases in all its parts.

## Main definitions

* `IsShortBelow`: the lines of a chart are short near a point.

## Main results

* `IsShortBelow.eventually_chord`: the loops are small.
* `IsShortBelow.eventually_not_loop`: where there are none.
-/

open Set Metric Filter Function Topology Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] {w w' ψ : OpenPartialHomeomorph M VecThree}
  {u : VecThree} {Y : M → M → M} {p q : M}

/-- Near the point `p`, which is meant to lie outside the source of the chart `w`, the parts below
the points of the lines in the direction `u` are short. -/
def IsShortBelow (w : OpenPartialHomeomorph M VecThree) (u : VecThree) (p : M) : Prop :=
  ∀ O ∈ 𝓝 p, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ r : ℝ, 0 ≤ r → w q - r • u ∈ w.target →
    w.symm (w q - r • u) ∈ O

/-- **Loops near the boundary are small**: where the chord of a pushed moving point points against
the direction `u`, the lines between the three points are near the boundary. -/
theorem IsShortBelow.eventually_chord (hb : IsShortBelow w u p) (hb' : IsShortBelow w' u p)
    (hs : w'.source = w.source) (hH : ∀ x ∈ w.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w.target)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source) {κ : M → ℝ} {D : ℝ}
    (hp : IsPush ψ κ D) (hY : ∀ᶠ q in 𝓝 p, ∀ z, Y q z = pushPoint ψ κ D q z) {O : Set M}
    (hO : O ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ s l : ℝ, 0 < s → 0 ≤ l →
      w (Y q (liftPoint w' u (s, q))) - w q = -(l • u) →
        (∀ r ∈ Icc 0 l, w q - r • u ∈ w.target ∧ w.symm (w q - r • u) ∈ O) ∧
        (∀ r ∈ Icc 0 s, w'.symm (w' q + r • u) ∈ O) ∧
        Y q (liftPoint w' u (s, q)) = w.symm (w q - l • u) := by
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hp.eventually_of_pushPoint_eq (hb' O hO))
  filter_upwards [hA, hY, hb (O ∩ B) (inter_mem hO hB)] with q hqA hqY hqb hqU s l hs0 hl h0
  have hq' : q ∈ w'.source := hs ▸ hqU
  have hz : liftPoint w' u (s, q) ∈ w.source :=
    hs ▸ w'.map_target (hH' _ (w'.map_source hq') s hs0.le)
  have hwz : w' (liftPoint w' u (s, q)) = w' q + s • u :=
    w'.right_inv (hH' _ (w'.map_source hq') s hs0.le)
  have hy := hYU q hqU _ hz
  have hwy : w (Y q (liftPoint w' u (s, q))) = w q - l • u := by
    rw [sub_eq_iff_eq_add.1 h0]
    abel
  have ht : ∀ r ∈ Icc 0 l, w q - r • u ∈ w.target := fun r hr => by
    have h1 := hH _ (w.map_source hy) (l - r) (by linarith [hr.2])
    rw [hwy] at h1
    convert h1 using 1
    module
  have hyw : Y q (liftPoint w' u (s, q)) = w.symm (w q - l • u) := by
    rw [← hwy, w.left_inv hy]
  refine ⟨fun r hr => ⟨ht r hr, (hqb hqU r hr.1 (ht r hr)).1⟩, fun r hr => ?_, hyw⟩
  have h1 := hAB (mk_mem_prod hqA (hqb hqU l hl (ht l ⟨hl, le_rfl⟩)).2) (liftPoint w' u (s, q))
    (by rw [← hqY, hyw]) (hs ▸ hz) (s - r) (by linarith [hr.2])
  have h2 : w' q + s • u - (s - r) • u = w' q + r • u := by module
  rw [hwz, h2] at h1
  exact h1 (hH' _ (w'.map_source hq') r hr.1)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The slope of a function along a curve with a given velocity in a chart. -/
theorem tendsto_slope_of_velocity (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hq : q ∈ w.source)
    {y : ℝ → M} (hy : ∀ᶠ s in 𝓝[>] 0, y s ∈ w.source) {Z : VecThree}
    (hZ : Tendsto (fun s : ℝ => s⁻¹ • (w (y s) - w q)) (𝓝[>] 0) (𝓝 Z)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : M → F} (hK : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) 1 K q) :
    Tendsto y (𝓝[>] 0) (𝓝 q) ∧ Tendsto (fun s : ℝ => s⁻¹ • (K (y s) - K q)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (K ∘ w.symm) (w q) Z)) := by
  have h1 : Tendsto y (𝓝[>] 0) (𝓝 q) := by
    have h2 : Tendsto (fun s : ℝ => w q + s • s⁻¹ • (w (y s) - w q)) (𝓝[>] 0) (𝓝 (w q)) := by
      have h3 := (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).smul hZ).const_add
        (w q)
      simpa using h3
    have h3 := (w.continuousAt_symm (w.map_source hq)).tendsto.comp h2
    rw [w.left_inv hq] at h3
    refine h3.congr' ?_
    filter_upwards [hy, self_mem_nhdsWithin] with s hs hs0
    rw [comp_apply, smul_inv_smul₀ (ne_of_gt hs0), add_sub_cancel, w.left_inv hs]
  exact ⟨h1, tendsto_slope_of_chart hw hq hK h1 tendsto_const_nhds hZ⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The velocity of a moving point in the direction of a chart. -/
theorem tendsto_slope_liftPoint_right (hq : q ∈ w'.source) (u : VecThree) :
    Tendsto (fun s : ℝ => s⁻¹ • (w' (liftPoint w' u (s, q)) - w' q)) (𝓝[>] 0) (𝓝 u) := by
  have h3 : Tendsto (fun s : ℝ => (s, q)) (𝓝[>] 0) (𝓝 (0, q)) :=
    ((Continuous.prodMk_left q).tendsto 0).mono_left nhdsWithin_le_nhds
  exact (tendsto_slope_liftPoint hq u nhdsWithin_le_nhds (l := 𝓝[Ioi 0 ×ˢ univ] (0, q))
    (eventually_mem_nhdsWithin.mono fun x hx => hx.1)).comp (tendsto_nhdsWithin_iff.2
      ⟨h3, eventually_mem_nhdsWithin.mono fun s hs => ⟨hs, trivial⟩⟩)

/-- The derivative of a function along the velocity of a pushed point is not smaller than that
without the push, if the push does not decrease the function. -/
theorem fderiv_le_of_tendsto (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hs : w'.source = w.source)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source) (hq : q ∈ w.source) {K : M → ℝ}
    (hK : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K q) (hYK : ∀ᶠ z in 𝓝 q, K z ≤ K (Y q z)) {Z : VecThree}
    (hZ : Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z)) :
    fderiv ℝ (K ∘ w'.symm) (w' q) u ≤ fderiv ℝ (K ∘ w.symm) (w q) Z := by
  have hq' : q ∈ w'.source := hs ▸ hq
  have hz : ∀ᶠ s in 𝓝[>] (0 : ℝ), liftPoint w' u (s, q) ∈ w'.source := by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    exact w'.map_target (hH' _ (w'.map_source hq') s (le_of_lt hs0))
  obtain ⟨h1, h2⟩ := tendsto_slope_of_velocity hw' hq' hz (tendsto_slope_liftPoint_right hq' u) hK
  obtain ⟨-, h3⟩ := tendsto_slope_of_velocity hw hq (y := fun s => Y q (liftPoint w' u (s, q)))
    (hz.mono fun s hz => hYU q hq _ (hs ▸ hz)) hZ hK
  refine le_of_tendsto_of_tendsto h2 h3 ?_
  filter_upwards [h1.eventually hYK, self_mem_nhdsWithin] with s h4 hs0
  have h5 : 0 < s := hs0
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right h4 _) (inv_nonneg.2 h5.le)

/-- A function which increases in the direction `u` of a chart increases along the lines. -/
theorem strictMonoOn_of_fderiv_pos (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {K : M → ℝ}
    {x : VecThree} {l : ℝ} (hx : ∀ r ∈ Icc 0 l, x + r • u ∈ w.target ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K (w.symm (x + r • u)) ∧
      0 < fderiv ℝ (K ∘ w.symm) (x + r • u) u) :
    StrictMonoOn (fun r : ℝ => K (w.symm (x + r • u))) (Icc 0 l) := by
  have hder : ∀ r ∈ Icc 0 l, HasDerivAt (fun r : ℝ => K (w.symm (x + r • u)))
      (fderiv ℝ (K ∘ w.symm) (x + r • u) u) r := fun r hr => by
    obtain ⟨h1, h2, -⟩ := hx r hr
    have h3 : DifferentiableAt ℝ (K ∘ w.symm) (x + r • u) :=
      mdifferentiableAt_iff_differentiableAt.1 ((h2.mdifferentiableAt (by simp)).comp _
        (((contMDiffOn_symm_of_mem_maximalAtlas hw).contMDiffAt
          (w.open_target.mem_nhds h1)).mdifferentiableAt (by simp)))
    have h4 : HasDerivAt (fun r : ℝ => x + r • u) u r := by
      simpa using ((hasDerivAt_id r).smul_const u).const_add x
    exact h3.hasFDerivAt.comp_hasDerivAt r h4
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 l) (fun r hr =>
    (hder r hr).continuousAt.continuousWithinAt) fun r hr => ?_
  rw [(hder r (interior_subset hr)).deriv]
  exact (hx r (interior_subset hr)).2.2

/-- **There are no loops near the boundary** where some function increases in the directions of both
charts and is not decreased by the push. -/
theorem IsShortBelow.eventually_not_loop (hb : IsShortBelow w u p) (hb' : IsShortBelow w' u p)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hs : w'.source = w.source) (hH : ∀ x ∈ w.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w.target)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source) {κ : M → ℝ} {D : ℝ}
    (hp : IsPush ψ κ D) (hY : ∀ᶠ q in 𝓝 p, ∀ z, Y q z = pushPoint ψ κ D q z) {K : M → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, q ∈ w.source → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K q ∧
      0 < fderiv ℝ (K ∘ w.symm) (w q) u ∧ 0 < fderiv ℝ (K ∘ w'.symm) (w' q) u)
    (hYK : ∀ᶠ z in 𝓝 p, ∀ q, K z ≤ K (Y q z)) :
    ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ l : ℝ, 0 < l →
      ¬ Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0)
        (𝓝 (-(l • u))) ∧
      ∀ s ∈ Ioc (0 : ℝ) 2, w (Y q (liftPoint w' u (s, q))) - w q ≠ -(l • u) := by
  filter_upwards [hb.eventually_chord hb' hs hH hH' hYU hp hY (hK.and hYK), hK,
    eventually_eventually_nhds.2 hYK] with q hch hKq hYKq hqU l hl
  obtain ⟨hKq1, hKq2, hKq3⟩ := hKq hqU
  constructor
  · intro hZ
    have h1 := fderiv_le_of_tendsto hw hw' hs hH' hYU hqU hKq1 (hYKq.mono fun z hz => hz q) hZ
    rw [map_neg, map_smul, smul_eq_mul] at h1
    linarith [mul_nonneg hl.le hKq2.le]
  · intro s hs0 h0
    obtain ⟨h1, h2, h3⟩ := hch hqU s l hs0.1 hl.le h0
    have hq' : q ∈ w'.source := hs ▸ hqU
    have ha : K (w.symm (w q - l • u)) ≤ K q := by
      have h4 := (strictMonoOn_of_fderiv_pos (u := u) (K := K) (x := w q - l • u) (l := l) hw
        fun r hr => ?_).monotoneOn ⟨le_rfl, hl.le⟩ ⟨hl.le, le_rfl⟩ hl.le
      · simpa [w.left_inv hqU] using h4
      · have h5 : w q - l • u + r • u = w q - (l - r) • u := by module
        obtain ⟨h6, h7, -⟩ := h1 (l - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        obtain ⟨h8, h9, -⟩ := h7 (w.map_target h6)
        rw [w.right_inv h6] at h9
        rw [h5]
        exact ⟨h6, h8, h9⟩
    have hb : K q < K (w'.symm (w' q + s • u)) := by
      have h4 := strictMonoOn_of_fderiv_pos (u := u) (K := K) (x := w' q) (l := s) hw'
        (fun r hr => ?_) ⟨le_rfl, hs0.1.le⟩ ⟨hs0.1.le, le_rfl⟩ hs0.1
      · simpa [w'.left_inv hq'] using h4
      · have h6 := hH' _ (w'.map_source hq') r hr.1
        obtain ⟨h8, -, h9⟩ := (h2 r hr).1 (hs ▸ w'.map_target h6)
        rw [w'.right_inv h6] at h9
        exact ⟨h6, h8, h9⟩
    have hc := (h2 s ⟨hs0.1.le, le_rfl⟩).2 q
    have hd : K (w'.symm (w' q + s • u)) ≤ K (w.symm (w q - l • u)) := h3 ▸ hc
    exact (hb.trans_le (hd.trans ha)).false

end FurtherProofs.KuperbergFramed

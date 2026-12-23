/-
Fields near the boundary.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BaseLoops
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.ChartVector

/-!
# Fields near the boundary

Two charts have the same source. The fields between their directions, which are sums of non-negative
multiples of these directions and of the velocity of a pushed moving point, point away from the
boundary of the source if both directions do.

## Main results

* `exists_le_inner_of_tendsto`: a function which increases in both directions increases along the
  fields.
* `exists_le_inner_base`: near the base points the fields do not approach the disc too fast.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {w w' ψ : OpenPartialHomeomorph M VecThree} {u : VecThree}
  {Y : M → M → M} {p : M} {o : Manifold.Orientation (𝓡 3) M}
  {E : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The velocity of a pushed moving point is bounded by the velocity without the push. -/
theorem exists_norm_velocity_le (hE : IsFraming o E) (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hs : w'.source = w.source)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {κ : M → ℝ} {D : ℝ}
    (hp : IsPush ψ κ D) (hY : ∀ᶠ q in 𝓝 p, ∀ z, Y q z = pushPoint ψ κ D q z) :
    ∃ B > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ Z,
      Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) →
        ‖chartVector E w q Z‖ ≤ B * ‖chartVector E w' q u‖ := by
  have hz : ∀ q ∈ w.source, ∀ᶠ s in 𝓝[>] (0 : ℝ), liftPoint w' u (s, q) ∈ w'.source :=
      fun q hq => by
    filter_upwards [self_mem_nhdsWithin] with s hs0
    exact w'.map_target (hH' _ (w'.map_source (hs ▸ hq)) s (le_of_lt hs0))
  have hat : ∀ {ψ : OpenPartialHomeomorph M VecThree} {q : M},
      ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M → q ∈ ψ.source → ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ q :=
    fun {ψ q} hψ hψq =>
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds hψq)).of_le (by simp)
  by_cases hpψ : p ∈ ψ.source
  · obtain ⟨A, hA, hnorm⟩ := exists_norm_chartVector_le hE hψ hpψ
    refine ⟨5 / 4 * (A * A), by positivity, ?_⟩
    filter_upwards [hnorm, hY, ψ.open_source.mem_nhds hpψ] with q hq hqY hqψ hqU Z hZ
    have hq' : q ∈ w'.source := hs ▸ hqU
    obtain ⟨h1, h2⟩ := tendsto_slope_of_velocity hw' hq' (hz q hqU)
      (tendsto_slope_liftPoint_right hq' u) (hat hψ hqψ)
    obtain ⟨-, h3⟩ := tendsto_slope_of_velocity hw hqU (y := fun s => Y q (liftPoint w' u (s, q)))
      ((hz q hqU).mono fun s hz => hYU q hqU _ (hs ▸ hz)) hZ (hat hψ hqψ)
    have h4 : ‖fderiv ℝ (ψ ∘ w.symm) (w q) Z‖ ≤ 5 / 4 * ‖fderiv ℝ (ψ ∘ w'.symm) (w' q) u‖ := by
      refine le_of_tendsto_of_tendsto h3.norm (h2.norm.const_mul (5 / 4)) ?_
      filter_upwards [h1.eventually (ψ.open_source.mem_nhds hqψ)] with s hs
      have h5 := hp.norm_amount_mul_le q (liftPoint w' u (s, q))
      rw [← sub_eq_of_eq_add' (hp.apply_pushPoint (q := q) hs).2, ← hqY] at h5
      rw [norm_smul, norm_smul, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h6 := norm_add_le (ψ (Y q (liftPoint w' u (s, q))) - ψ (liftPoint w' u (s, q)))
        (ψ (liftPoint w' u (s, q)) - ψ q)
      rw [sub_add_sub_cancel] at h6
      linarith
    have h5 := (hq w hw hqU Z).1
    have h6 := (hq w' hw' hq' u).2
    nlinarith [norm_nonneg (chartVector E w' q u)]
  · refine ⟨1, one_pos, ?_⟩
    filter_upwards [hp.eventually_eq_zero hpψ, hY] with q hqκ hqY hqU Z hZ
    have hq' : q ∈ w'.source := hs ▸ hqU
    have h1 := (tendsto_slope_of_velocity hw' hq' (hz q hqU) (tendsto_slope_liftPoint_right hq' u)
      (hat hw hqU)).2
    simp only [hqY, pushPoint_eq_self (Or.inl hqκ)] at hZ
    rw [tendsto_nhds_unique hZ h1, chartVector_fderiv hw hw' hqU hq', one_mul]

/-- **The fields near the boundary.** Where a function increases in the directions of both charts,
and is not decreased by the push, it increases along the fields. -/
theorem exists_le_inner_of_tendsto (hE : IsFraming o E)
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hs : w'.source = w.source)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {κ : M → ℝ} {D : ℝ}
    (hp : IsPush ψ κ D) (hY : ∀ᶠ q in 𝓝 p, ∀ z, Y q z = pushPoint ψ κ D q z) {K ρ : M → ℝ}
    (hK : ∀ᶠ q in 𝓝 p, q ∈ w.source → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) 1 K q) (hρ : ∀ q, 0 ≤ ρ q)
    (hm : ∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source →
      m * ρ q * ‖chartVector E w q u‖ ≤ inner ℝ (gradVec E K q) (chartVector E w q u))
    (hm' : ∃ m > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source →
      m * ρ q * ‖chartVector E w' q u‖ ≤ inner ℝ (gradVec E K q) (chartVector E w' q u))
    (hYK : ∀ᶠ z in 𝓝 p, ∀ q, K z ≤ K (Y q z)) :
    ∃ c > 0, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ Z,
      Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) →
        ∀ X ∈ segment ℝ Z u ∪ segment ℝ Z (fderiv ℝ (w ∘ w'.symm) (w' q) u),
          c * ρ q * ‖chartVector E w q X‖ ≤ inner ℝ (gradVec E K q) (chartVector E w q X) := by
  obtain ⟨m, hm0, hm⟩ := hm
  obtain ⟨m', hm0', hm'⟩ := hm'
  obtain ⟨B, hB, hBZ⟩ := exists_norm_velocity_le hE hw hw' hs hH' hYU hψ hp hY
  have hc : 0 < min m (min m' (m' / B)) := lt_min hm0 (lt_min hm0' (div_pos hm0' hB))
  refine ⟨min m (min m' (m' / B)), hc, ?_⟩
  filter_upwards [hm, hm', hBZ, hK, eventually_eventually_nhds.2 hYK]
    with q hq hq' hqZ hqK hqY hqU Z hZ
  have hqU' : q ∈ w'.source := hs ▸ hqU
  have hd := (hqK hqU).mdifferentiableAt one_ne_zero
  -- the three vectors
  have h1 : min m (min m' (m' / B)) * ρ q * ‖chartVector E w q u‖ ≤
      inner ℝ (gradVec E K q) (chartVector E w q u) := by
    refine le_trans ?_ (hq hqU)
    have := min_le_left m (min m' (m' / B))
    gcongr
    exact hρ q
  have h2 : min m (min m' (m' / B)) * ρ q * ‖chartVector E w' q u‖ ≤
      inner ℝ (gradVec E K q) (chartVector E w' q u) := by
    refine le_trans ?_ (hq' hqU)
    have := (min_le_right m (min m' (m' / B))).trans (min_le_left _ _)
    gcongr
    exact hρ q
  have h3 : min m (min m' (m' / B)) * ρ q * ‖chartVector E w q Z‖ ≤
      inner ℝ (gradVec E K q) (chartVector E w q Z) := by
    have h4 := fderiv_le_of_tendsto hw hw' hs hH' hYU hqU (hqK hqU) (hqY.mono fun z hz => hz q) hZ
    rw [← inner_gradVec_chartVector (E := E) hw hqU hd,
      ← inner_gradVec_chartVector (E := E) hw' hqU' hd] at h4
    refine le_trans ?_ ((hq' hqU).trans h4)
    have h5 := (min_le_right m (min m' (m' / B))).trans (min_le_right _ _)
    have h6 : m' / B * ρ q * ‖chartVector E w q Z‖ ≤ m' * ρ q * ‖chartVector E w' q u‖ := by
      have h7 : m' * ρ q * ‖chartVector E w' q u‖ =
          m' / B * ρ q * (B * ‖chartVector E w' q u‖) := by field_simp
      rw [h7]
      exact mul_le_mul_of_nonneg_left (hqZ hqU Z hZ) (by have := hρ q; positivity)
    refine le_trans ?_ h6
    gcongr
    exact hρ q
  generalize min m (min m' (m' / B)) = c at hc h1 h2 h3
  have h4 : ∀ T, c * ρ q * ‖chartVector E w q T‖ ≤ inner ℝ (gradVec E K q) (chartVector E w q T) →
      ∀ X ∈ segment ℝ Z T, c * ρ q * ‖chartVector E w q X‖ ≤
        inner ℝ (gradVec E K q) (chartVector E w q X) := by
    rintro T hT X ⟨a, b, ha, hb, -, rfl⟩
    rw [chartVector_add_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h5 := norm_add_le (a • chartVector E w q Z) (b • chartVector E w q T)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 (by have := hρ q; positivity : 0 ≤ c * ρ q)
    linarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left hT hb]
  rintro X (hX | hX)
  · exact h4 u h1 X hX
  · exact h4 _ (by rw [chartVector_fderiv hw hw' hqU hqU']; exact h2) X hX

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Sums of a vector which points away from a plane fast and one which points to it slowly. -/
theorem neg_mul_norm_le {x a b c μ : ℝ} {P Q : VecThree} (hc : 0 ≤ c) (hμ : c ≤ μ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hP : μ * x ^ 2 * ‖P‖ ≤ x * P 0) (hQ : -c * x ^ 2 * ‖Q‖ ≤ x * Q 0) :
    -c * x ^ 2 * ‖a • P + b • Q‖ ≤ x * (a • P + b • Q) 0 := by
  have h1 : b * ‖Q‖ ≤ ‖a • P + b • Q‖ + a * ‖P‖ := by
    have h2 := norm_sub_le (a • P + b • Q) (a • P)
    rwa [add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb] at h2
  have h2 : (a • P + b • Q) 0 = a * P 0 + b * Q 0 := by simp
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * x ^ 2)
  have h4 := mul_le_mul_of_nonneg_right hμ (by positivity : 0 ≤ x ^ 2 * (a * ‖P‖))
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left hP ha, mul_le_mul_of_nonneg_left hQ hb]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Vectors between a vector which points to a plane slowly and a close one which does not. -/
theorem neg_mul_norm_le' {x a b c : ℝ} {P Q : VecThree} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hP : 0 ≤ x * P 0) (hQ : -c * x ^ 2 * ‖Q‖ ≤ x * Q 0)
    (hPQ : ‖P - Q‖ ≤ ‖Q‖ / 4) :
    -(2 * c) * x ^ 2 * ‖a • P + b • Q‖ ≤ x * (a • P + b • Q) 0 := by
  have h1 : ‖Q‖ ≤ 2 * ‖a • P + b • Q‖ := by
    have h2 := norm_sub_le (a • P + b • Q) (a • (P - Q))
    have h3 : a • P + b • Q - a • (P - Q) = (a + b) • Q := by module
    rw [h3, hab, one_smul, norm_smul, Real.norm_of_nonneg ha] at h2
    nlinarith [norm_nonneg Q, norm_nonneg (P - Q)]
  have h2 : (a • P + b • Q) 0 = a * P 0 + b * Q 0 := by simp
  have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ c * x ^ 2)
  have h4 := mul_le_mul_of_nonneg_right (by linarith : b ≤ 1)
    (by positivity : 0 ≤ c * x ^ 2 * ‖Q‖)
  rw [h2]
  linarith [mul_nonneg ha hP, mul_le_mul_of_nonneg_left hQ hb]

/-- **The fields near the base points** do not approach the disc too fast. -/
theorem exists_le_inner_base (hE : IsFraming o E) {φ : OpenPartialHomeomorph M VecThree} {c c' : ℝ}
    (hw : w ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hw' : w' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M)
    (hs : w'.source = w.source)
    (hH' : ∀ x ∈ w'.target, ∀ s : ℝ, 0 ≤ s → x + s • u ∈ w'.target)
    (hYU : ∀ q ∈ w.source, ∀ z ∈ w.source, Y q z ∈ w.source)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hpφ : p ∈ φ.source) (h0 : φ p 0 = 0)
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hg : IsGrowing w φ u c p) (hg' : IsGrowing w' φ u c' p)
    (hpush : ∀ᶠ x in 𝓝 p ×ˢ 𝓝 p, Y x.1 x.2 ∈ φ.source ∧ φ (Y x.1 x.2) = φ x.2 +
      ((2 * c' + 2 * (2 * c + 1)) * ‖φ x.2 - φ x.1‖ * φ x.2 0) • EuclideanSpace.single 0 1) :
    ∃ C, ∀ᶠ q in 𝓝 p, q ∈ w.source → ∀ Z,
      Tendsto (fun s : ℝ => s⁻¹ • (w (Y q (liftPoint w' u (s, q))) - w q)) (𝓝[>] 0) (𝓝 Z) →
        ∀ X ∈ segment ℝ Z u ∪ segment ℝ Z (fderiv ℝ (w ∘ w'.symm) (w' q) u),
          -C * φ q 0 ^ 2 * ‖chartVector E w q X‖ ≤
            φ q 0 * inner ℝ (gradVec E (fun x => φ x 0) q) (chartVector E w q X) := by
  obtain ⟨A, hA, hnorm⟩ := exists_norm_chartVector_le hE hφ hpφ
  refine ⟨(c + 2 * c') * A, ?_⟩
  filter_upwards [eventually_velocity_base hw hw' hs hH' hYU hφ hpφ h0 hc hc' hg hg' hpush, hnorm,
    φ.open_source.mem_nhds hpφ] with q hv hn hqφ hqU Z hZ X hX
  obtain ⟨h1, h2, h3, h4⟩ := hv hqU Z hZ
  have hq' : q ∈ w'.source := hs ▸ hqU
  have h5 : fderiv ℝ (φ ∘ w.symm) (w q) (fderiv ℝ (w ∘ w'.symm) (w' q) u) =
      fderiv ℝ (φ ∘ w'.symm) (w' q) u := by
    have hat : ∀ {ψ : OpenPartialHomeomorph M VecThree}, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M →
        q ∈ ψ.source → ContMDiffAt (𝓡 3) (𝓡 3) 1 ψ q := fun {ψ} hψ hψq =>
      ((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
        (ψ.open_source.mem_nhds hψq)).of_le (by simp)
    have hz : ∀ᶠ s in 𝓝[>] (0 : ℝ), liftPoint w' u (s, q) ∈ w'.source := by
      filter_upwards [self_mem_nhdsWithin] with s hs0
      exact w'.map_target (hH' _ (w'.map_source hq') s (le_of_lt hs0))
    have h6 := tendsto_slope_liftPoint_right hq' u
    exact tendsto_nhds_unique (tendsto_slope_of_velocity hw hqU (hz.mono fun s hz => hs ▸ hz)
      (tendsto_slope_of_velocity hw' hq' hz h6 (hat hw hqU)).2 (hat hφ hqφ)).2
      (tendsto_slope_of_velocity hw' hq' hz h6 (hat hφ hqφ)).2
  rw [inner_gradVec_coord hφ hqφ hw hqU]
  suffices h6 : -(c + 2 * c') * φ q 0 ^ 2 * ‖fderiv ℝ (φ ∘ w.symm) (w q) X‖ ≤
      φ q 0 * fderiv ℝ (φ ∘ w.symm) (w q) X 0 by
    refine le_trans ?_ h6
    have h7 := mul_le_mul_of_nonneg_left (hn w hw hqU X).2
      (by positivity : 0 ≤ (c + 2 * c') * φ q 0 ^ 2)
    linarith
  rw [← h5] at h3 h4
  generalize fderiv ℝ (φ ∘ w.symm) (w q) = L at h1 h2 h3 h4
  have hx := sq_nonneg (φ q 0)
  rcases hX with ⟨a, b, ha, hb, -, rfl⟩ | ⟨a, b, ha, hb, hab, rfl⟩
  · rw [map_add, map_smul, map_smul]
    have h6 := neg_mul_norm_le hc (by linarith) ha hb h1 h2
    have h7 : 0 ≤ c' * φ q 0 ^ 2 * ‖a • L Z + b • L u‖ := by positivity
    linarith
  · rw [map_add, map_smul, map_smul]
    have h6 := neg_mul_norm_le' hc' ha hb hab (le_trans (by positivity) h1) h3 h4
    have h7 : 0 ≤ c * φ q 0 ^ 2 *
      ‖a • L Z + b • L (fderiv ℝ (w ∘ w'.symm) (w' q) u)‖ := by positivity
    linarith

end FurtherProofs.KuperbergFramed

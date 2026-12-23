/-
Thin bands cross the levels near a flat crossing in straight strips only.
-/
import Canon.Lemmas.FurtherNotions.FlatCrossing.Tubes
import Canon.Lemmas.Skein.ComponentCount

/-!
# Thin bands near a level

Let the bands of a framed link cross a level of finitely many tubes in straight strips.  Then
thinner bands with the same cores have no other points near the level.

## Main results

* `FurtherNotions.FlatCrossing.exists_thin`
-/

open Filter Set Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.FlatCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {ι : Type*} [Finite ι]

/-- **Thin bands near a level.**  Let bands cross the level `c` of finitely many tubes in straight
strips.  Then, for a small width `w`, the bands of this width round the same cores have no other
points near the level. -/
theorem exists_thin {D : Set ℂ} (hD : IsOpen D) {B c : ℝ} (hc : c ∈ Ioo (-B) B) {e : ι → ℂ × ℝ → M}
    (he : IsTubes I (D ×ˢ Ioo (-B) B) e) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQD : Q ⊆ D)
    (hbQ : ∀ i, ∀ v ∈ D, ∀ z ∈ Ioo (-B) B, e i (v, z) ∈ bandSet b → v ∈ Q)
    {K : Type*} [Finite K] {tube : K → ι} {band : K → Fin n} {s κ : K → ℝ}
    (hcr : IsCrossing D e c b tube band s κ) {x ε : K → ℝ} (hx : ∀ k, (x k : ℂ) ∈ D)
    (hflat : ∀ k, ∀ᶠ z in 𝓝 c, ∀ t ∈ Icc (-1 : ℝ) 1,
        b (band k) (time c s κ k z, t) = e (tube k) ((x k + ε k * t : ℝ), z)) {w₀ : ℝ}
    (hw₀ : 0 < w₀) :
    ∃ w δ : ℝ, 0 < w ∧ w ≤ 1 ∧ w ≤ w₀ ∧ 0 < δ ∧ Icc (c - δ) (c + δ) ⊆ Ioo (-B) B ∧
      (∀ k, ∀ z ∈ Icc (c - δ) (c + δ), ∀ t ∈ Icc (-1 : ℝ) 1,
        b (band k) (time c s κ k z, w * t) = e (tube k) ((x k + ε k * (w * t) : ℝ), z)) ∧
      ∀ i, ∀ v ∈ D, ∀ z ∈ Icc (c - δ) (c + δ), ∀ j τ, ∀ t ∈ Icc (-1 : ℝ) 1,
        b j (τ, w * t) = e i (v, z) →
          ∃ k, ∃ t ∈ Icc (-1 : ℝ) 1, tube k = i ∧ v = (x k + ε k * (w * t) : ℝ) := by
  -- the tubes are continuous
  have hec : ∀ i, ∀ q ∈ D ×ˢ Ioo (-B) B, ContinuousAt (e i) q := fun i q hq =>
    (he.isLocalDiffeomorphAt i q hq).contMDiffAt.continuousAt
  -- the points of the narrow bands near the level
  have hloc : ∀ i j, ∀ᶠ y : ℝ × ℝ in 𝓝 (0, c), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Q,
      b j (q.1, y.1) = e i (q.2, y.2) → ∃ k, tube k = i ∧ q.2 = (x k + ε k * y.1 : ℝ) := by
    intro i j
    refine (isCompact_Icc.prod hQ).eventually_forall_of_forall_eventually ?_
    rintro ⟨τ, v⟩ ⟨-, hv⟩
    have hv : v ∈ D := hQD hv
    have he1 : ContinuousAt (fun y : (ℝ × ℝ) × ℝ × ℂ => e i (y.2.2, y.1.2)) ((0, c), τ, v) :=
      (hec i (v, c) ⟨hv, hc⟩).comp_of_eq (by fun_prop) rfl
    have hb1 : ContinuousAt (fun y : (ℝ × ℝ) × ℝ × ℂ => b j (y.2.1, y.1.1)) ((0, c), τ, v) :=
      (hb.1 j).continuous.continuousAt.comp (by fun_prop)
    by_cases h : b j (τ, 0) = e i (v, c)
    · obtain ⟨k, m, rfl, rfl, hτ⟩ := hcr.exists_eq i v hv j τ h
      have hκ := hcr.speed_ne_zero k
      -- the height of the point of the flat strip
      let g : (ℝ × ℝ) × ℝ × ℂ → ℝ := fun y => c + (y.2.1 - m - s k) / κ k
      have hg : Tendsto g (𝓝 ((0, c), τ, v)) (𝓝 c) :=
        (by fun_prop : Continuous g).tendsto' _ _ (by simp [g, hτ])
      have hxk : Tendsto (fun y : (ℝ × ℝ) × ℝ × ℂ => ((x k + ε k * y.1.1 : ℝ) : ℂ))
          (𝓝 ((0, c), τ, v)) (𝓝 (x k)) :=
        (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℝ × ℂ => ((x k + ε k * y.1.1 : ℝ) : ℂ)).tendsto'
          _ _ (by simp)
      have ht : ∀ᶠ y : (ℝ × ℝ) × ℝ × ℂ in 𝓝 ((0, c), τ, v), y.1.1 ∈ Icc (-1 : ℝ) 1 :=
        (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℝ × ℂ => y.1.1).tendsto _
          (Icc_mem_nhds (by norm_num) (by norm_num))
      have hvD : ∀ᶠ y : (ℝ × ℝ) × ℝ × ℂ in 𝓝 ((0, c), τ, v), (y.2.2, y.1.2) ∈ D ×ˢ Ioo (-B) B :=
        (by fun_prop : Continuous fun y : (ℝ × ℝ) × ℝ × ℂ => (y.2.2, y.1.2)).tendsto _
          ((hD.prod isOpen_Ioo).mem_nhds ⟨hv, hc⟩)
      filter_upwards [ht, hvD, hg.eventually (hflat k), hg (Ioo_mem_nhds hc.1 hc.2),
        hxk (hD.mem_nhds (hx k))] with y ht hvD hfl hgB hxD hy
      refine ⟨k, rfl, ?_⟩
      have h1 : y.2.1 = time c s κ k (g y) + m := by
        simp only [time, g]
        field_simp
        ring
      rw [h1, hb.apply_add_int, hfl _ ht] at hy
      exact (congrArg Prod.fst (he.eq_of_eq _ _ (_, g y) ⟨hxD, hgB⟩ _ hvD hy).2).symm
    · filter_upwards [(hb1.ne_iff_eventually_ne he1).1 h] with y hy hy'
      exact absurd hy' hy
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (eventually_all.2 fun i => eventually_all.2 fun j => hloc i j)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((eventually_all.2 hflat).and (Ioo_mem_nhds hc.1 hc.2))
  obtain ⟨w, hw, hwr⟩ := exists_between (lt_min one_pos (lt_min hw₀ hr))
  have hw1 := le_min_iff.1 hwr.le
  have hw2 := le_min_iff.1 hw1.2
  have hmul : ∀ t ∈ Icc (-1 : ℝ) 1, |w * t| ≤ w := fun t ht => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le (abs_le.2 ht)
  have hball : ∀ z ∈ Icc (c - min δ r) (c + min δ r), |z - c| ≤ min δ r := fun z hz =>
    abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hδz : ∀ z ∈ Icc (c - min δ r) (c + min δ r), z ∈ Metric.closedBall c δ := fun z hz =>
    (hball z hz).trans (min_le_left _ _)
  refine ⟨w, min δ r, hw, hw1.1, hw2.1, lt_min hδ hr, fun z hz => (hδ' (hδz z hz)).2,
    fun k z hz t ht => (hδ' (hδz z hz)).1 k _ (abs_le.1 ((hmul t ht).trans hw1.1)),
    fun i v hv z hz j τ t ht h => ?_⟩
  have hvQ : v ∈ Q := hbQ i v hv z (hδ' (hδz z hz)).2 ⟨j, τ, w * t, (hmul t ht).trans hw1.1, h⟩
  have hy : ((w * t, z) : ℝ × ℝ) ∈ Metric.closedBall (0, c) r := by
    rw [← closedBall_prod_same]
    exact ⟨mem_closedBall_zero_iff.2 ((hmul t ht).trans hw2.2),
      (hball z hz).trans (min_le_right _ _)⟩
  obtain ⟨k, hk, hkv⟩ := hr' hy i j (Int.fract τ, v)
    ⟨⟨Int.fract_nonneg τ, (Int.fract_lt_one τ).le⟩, hvQ⟩ (by
      rw [← h, ← hb.apply_add_int j _ _ ⌊τ⌋, Int.fract_add_floor])
  exact ⟨k, t, ht, hk, hkv⟩

end FurtherNotions.FlatCrossing

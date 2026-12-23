/-
Smaller domains of curves, and limits of curves without energy.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SmoothLimits

/-!
# Limits without energy

If targets and curves converge with all derivatives and the energies of the curves tend to zero near
every point, the limit has no energy.  On compact sets the curves converge uniformly in the relative
distance.

## Main results

* `KnotContact.Compactness.IsFamily.density_eq_zero`: limits without energy.
* `KnotContact.Compactness.TendstoSmoothlyOn.eventually_relDist_le`: uniform convergence.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

noncomputable section

namespace KnotContact.Compactness

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {S D : Set ℂ} {T : ℕ → Target} {T' : Target}
  {u : ℕ → ℂ → Phase} {w : ℂ → Phase}

/-- A curve on a smaller set. -/
theorem IsCurve.mono {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} (hu : IsCurve J L S D u)
    {D' : Set ℂ} (hD' : IsOpen D') (h : D' ⊆ D) : IsCurve J L S D' u where
  isOpen := hD'
  contDiffOn := hu.contDiffOn.mono (inter_subset_inter_left S h)
  mapsTo := hu.mapsTo.mono_left (inter_subset_inter_left S h)
  holomorphic z hz := hu.holomorphic z ⟨h hz.1, hz.2⟩
  boundary := hu.boundary.mono_left (inter_subset_inter_left _ h)

/-- A bounded curve on a smaller set. -/
theorem IsBoundedCurve.mono {T : Target} {u : ℂ → Phase} (hu : IsBoundedCurve T L R S D u)
    {D' : Set ℂ} (hD' : IsOpen D') (h : D' ⊆ D) : IsBoundedCurve T L R S D' u :=
  ⟨hu.toIsCurve.mono hD' h, fun z hz => hu.norm_le z ⟨h hz.1, hz.2⟩⟩

/-- The energy density of a curve is not negative. -/
theorem IsFamily.density_nonneg (h : IsFamily 𝒯) {T : Target} (hT : T ∈ 𝒯) {u : ℂ → Phase}
    (hu : IsCurve T.acs L S D u) {z : ℂ} (hz : z ∈ D ∩ S) : 0 ≤ T.density S u z := by
  have h1 : T.acs (u z) (fderivWithin ℝ u S z 1) = fderivWithin ℝ u S z Complex.I := by
    rw [eq_neg_of_add_eq_zero_left (hu.holomorphic z hz), map_neg,
      h.apply_apply T hT _ (hu.mapsTo hz), neg_neg]
  have h2 := h.area_nonneg T hT _ (hu.mapsTo hz) (fderivWithin ℝ u S z 1)
  rwa [h1] at h2

/-- **Limits without energy.** -/
theorem IsFamily.density_eq_zero (h : IsFamily 𝒯) (hT' : T' ∈ 𝒯) (hT : TendstoTarget T T')
    (hw : IsCurve T'.acs L S D w) (hS : UniqueDiffOn ℝ S) (hS' : S ⊆ closure (interior S))
    (hSm : MeasurableSet S) (hu : TendstoSmoothlyOn S D u w)
    (hE : ∀ z ∈ D ∩ S, ∃ r > 0, Tendsto (fun n => (T n).energy S (ball z r) (u n)) atTop (𝓝 0)) :
    ∀ z ∈ D ∩ S, T'.density S w z = 0 := by
  intro z hz
  by_contra h0
  have hpos := (h.density_nonneg hT' hw hz).lt_of_ne' h0
  obtain ⟨r, hr, hE⟩ := hE z hz
  have h1 := (hu.tendsto_density hw.contDiffOn hw.isOpen hS hT (h.contDiffOn_weight T' hT') hz
    (hw.mapsTo hz)).eventually (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨P, hP, Q, hQ, h1⟩ := Filter.eventually_prod_iff.1 h1
  obtain ⟨O, hO, hzO, hOQ⟩ := mem_nhdsWithin.1 hQ
  have hopen : IsOpen (O ∩ D ∩ ball z r) := (hO.inter hw.isOpen).inter isOpen_ball
  set B := O ∩ D ∩ ball z r ∩ S
  have hB : 0 < volume B := by
    obtain ⟨y, hy, hyS⟩ := mem_closure_iff.1 (hS' hz.2) _ hopen ⟨⟨hzO, hz.1⟩, mem_ball_self hr⟩
    exact ((hopen.inter isOpen_interior).measure_pos volume ⟨y, hy, hyS⟩).trans_le
      (measure_mono (inter_subset_inter_right _ interior_subset))
  have h2 : ∀ᶠ n in atTop, ENNReal.ofReal (T'.density S w z / 2) * volume B ≤
      (T n).energy S (ball z r) (u n) := by
    filter_upwards [hP] with n hn
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' (hopen.measurableSet.inter hSm) fun y hy =>
      ENNReal.ofReal_le_ofReal (h1 hn (hOQ ⟨hy.1.1.1, hy.1.1.2, hy.2⟩)).le).trans
        (lintegral_mono_set (inter_subset_inter_left _ inter_subset_right))
  have h3 := ge_of_tendsto hE h2
  rw [nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at h3
  exact h3.elim (fun h => by linarith) hB.ne'

/-- Smooth convergence in the relative distance, uniformly on compact sets. -/
theorem TendstoSmoothlyOn.eventually_relDist_le (hu : TendstoSmoothlyOn S D u w) (hD : IsOpen D)
    (hS : UniqueDiffOn ℝ S) (hw : ContDiffOn ℝ ∞ w (D ∩ S)) (hw' : MapsTo w (D ∩ S) punctured)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D ∩ S) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ z ∈ K, relDist (u n z) (w z) ≤ η := by
  refine eventually_forall_of_isCompact hK fun z hz => ?_
  have h1 : Tendsto (fun y : ℕ × ℂ => u y.1 y.2) (atTop ×ˢ 𝓝[K] z) (𝓝 (w z)) :=
    (hu.tendsto_prod hw hD hS (hKD hz)).1.mono_left
      (Filter.prod_mono le_rfl (nhdsWithin_mono z hKD))
  have h2 : Tendsto (fun y : ℕ × ℂ => w y.2) (atTop ×ˢ 𝓝[K] z) (𝓝 (w z)) :=
    ((hw.continuousOn z (hKD hz)).mono hKD).tendsto.comp tendsto_snd
  have h3 : Tendsto (fun y : ℕ × ℂ => relDist (u y.1 y.2) (w y.2)) (atTop ×ˢ 𝓝[K] z)
      (𝓝 (relDist (w z) (w z))) :=
    (h1.fst_nhds.sub h2.fst_nhds).norm.add
      ((h2.snd_nhds.norm.inv₀ (norm_ne_zero_iff.2 (hw' (hKD hz)))).mul
        (h1.snd_nhds.sub h2.snd_nhds).norm)
  exact h3.eventually_le_const (by simpa [relDist] using hη)

end KnotContact.Compactness

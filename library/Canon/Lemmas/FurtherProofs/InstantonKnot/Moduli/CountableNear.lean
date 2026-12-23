/-
Countably many trajectories are near all others.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.NearGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.Near
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Countably many trajectories are near all others

The trajectories from one connection to the transforms of another one form countably many classes by
the homotopy classes of the gauge transformations.  After gauge transformations over the cylinder,
two trajectories of one class differ by a form in `L² ∩ L⁴`, and this space is separable.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_countable_near`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Countably many functions are near all functions of a family, for any radii. -/
private theorem exists_countable_eLpNorm_sub_le {X V ι : Type*} [MeasurableSpace X]
    [MeasurableSpace.CountablyGenerated X] {μ : Measure X} [SFinite μ] [NormedAddCommGroup V]
    [SecondCountableTopology V] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (p ≠ ⊤)]
    [Fact (q ≠ ⊤)] {f : ι → X → V} {g : X → V} (hp : ∀ i, MemLp (f i - g) p μ)
    (hq : ∀ i, MemLp (f i - g) q μ) {ρ : ι → ℝ≥0} (hρ : ∀ i, 0 < ρ i) :
    ∃ s : Set ι, s.Countable ∧ ∀ i, ∃ j ∈ s, eLpNorm (f i - f j) p μ ≤ ρ j ∧
      eLpNorm (f i - f j) q μ ≤ ρ j := by
  let Φ (i : ι) : Lp V p μ × Lp V q μ := ((hp i).toLp _, (hq i).toLp _)
  obtain ⟨s, hs, h1⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => Metric.eball (Φ i) (ρ i)) fun i => Metric.isOpen_eball
  refine ⟨s, hs, fun i => ?_⟩
  have h2 : Φ i ∈ ⋃ j ∈ s, Metric.eball (Φ j) (ρ j) :=
    h1 ▸ mem_iUnion.2 ⟨i, Metric.mem_eball_self (ENNReal.coe_pos.2 (hρ i))⟩
  obtain ⟨j, hj, h3⟩ := mem_iUnion₂.1 h2
  refine ⟨j, hj, ?_⟩
  rw [Metric.mem_eball, Prod.edist_eq, max_lt_iff, Lp.edist_toLp_toLp, Lp.edist_toLp_toLp,
    sub_sub_sub_cancel_right] at h3
  exact ⟨h3.1.le, h3.2.le⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] {T : MetricFrame I N 3}
  {F : QuaternionBundle T} {S : SliceTerm F} {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **A transform of a trajectory** near a connection which depends only on its ends and on the
homotopy class of the gauge transformation. -/
private theorem exists_isNear {g k : N → ℍ[ℝ]} (h : S.IsTrajectory X (F.gaugeTransform g Y) A)
    (hE : finrank ℝ E = 3) (hg : g ∈ F.gaugeGroup) (hk : k ∈ F.gaugeGroup)
    (hgk : ∀ x, ‖g x - k x‖ < 1) :
    ∃ B, F.cylinder.IsGaugeEquivalent (pathForm A) B ∧
      T.cylinder.IsNear B fun p => AffineMap.lineMap (liftForm (X p.2))
        (liftForm (F.gaugeTransform k Y p.2)) (Real.smoothTransition p.1) := by
  set L : ℝ × N → FormSpace := fun p => AffineMap.lineMap (liftForm (X p.2))
    (liftForm (F.gaugeTransform k Y p.2)) (Real.smoothTransition p.1)
  have h0 (Z : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (hZ : F.IsConnection Z) :
      F.cylinder.IsConnection fun p => liftForm (Z p.2) :=
    (hZ.path.isConnection_pathForm :)
  have hY : F.IsConnection Y := by
    obtain ⟨w, hw, h1⟩ := QuaternionBundle.IsGaugeEquivalent.symm ⟨g, hg, Eq.refl
      (F.gaugeTransform g Y)⟩
    exact h1 ▸ (h.exists_orderSize_right_le hE).1.1.gaugeTransform hw
  have hL : F.cylinder.IsConnection L := (h0 X (h.exists_orderSize_left_le hE).1.1).lineMap
    (h0 _ (hY.gaugeTransform hk))
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)
  obtain ⟨v, hv, h1, h2⟩ := QuaternionBundle.exists_join hk hg fun x =>
    (norm_sub_rev _ _).trans_lt (hgk x)
  have h3 : T.cylinder.IsNear (pathForm A) (F.cylinder.gaugeTransform v L) := by
    refine h.isNear hE (hL.gaugeTransform hv) (R := 2) (fun t ht x => ?_) fun t ht x => ?_
    · have h3 : v =ᶠ[𝓝 (t, x)] 1 := by
        filter_upwards [continuous_fst.continuousAt.eventually_lt_const
          (show (t, x).1 < 0 by linarith [show (t, x).1 = t from rfl])] with p hp
          using h1 p.1 hp.le p.2
      rw [QuaternionBundle.gaugeTransform_congr h3, QuaternionBundle.gaugeTransform_one]
      exact (congrArg (AffineMap.lineMap _ _) (Real.smoothTransition.zero_of_nonpos
        (by linarith))).trans (AffineMap.lineMap_apply_zero _ _)
    · have h3 : v =ᶠ[𝓝 (t, x)] fun p => (k p.2)⁻¹ * g p.2 := by
        filter_upwards [continuous_fst.continuousAt.eventually_const_lt
          (show 1 < (t, x).1 by linarith [show (t, x).1 = t from rfl])] with p hp
          using h2 p.1 hp.le p.2
      have h4 := QuaternionBundle.inv_mem_gaugeGroup hk
      have h5 : k * ((fun x => (k x)⁻¹) * g) = g := funext fun x =>
        mul_inv_cancel_left₀ (QuaternionBundle.ne_zero_of_mem_gaugeGroup hk x) _
      have h6 : L (t, x) = liftForm (F.gaugeTransform k Y x) :=
        (congrArg (AffineMap.lineMap _ _) (Real.smoothTransition.one_of_one_le
          (by linarith))).trans (AffineMap.lineMap_apply_one _ _)
      have h7 := QuaternionBundle.norm_gaugeTransform_static_sub (mul_mem h4 hg) L
        (F.gaugeTransform k Y) t x
      rw [h6, sub_self, norm_zero, norm_eq_zero, sub_eq_zero,
        ← QuaternionBundle.gaugeTransform_mul hk (mul_mem h4 hg), h5] at h7
      exact (QuaternionBundle.gaugeTransform_congr h3).trans h7
  obtain ⟨u, hu, h4⟩ : F.cylinder.IsGaugeEquivalent (F.cylinder.gaugeTransform v L) L :=
    .symm ⟨v, hv, rfl⟩
  exact ⟨_, ⟨u, hu, rfl⟩, h4 ▸ QuaternionBundle.isNear_gaugeTransform h3 hu⟩

/-- **Countably many trajectories are near all of them**, for any radii. -/
theorem SliceTerm.exists_countable_near (hE : finrank ℝ E = 3)
    {𝒯 : Set (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}
    (h𝒯 : ∀ A ∈ 𝒯, ∃ g ∈ F.gaugeGroup, S.IsTrajectory X (F.gaugeTransform g Y) A)
    {ρ : (ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℝ≥0} (hρ : ∀ A ∈ 𝒯, 0 < ρ A) :
    ∃ 𝒞 ⊆ 𝒯, 𝒞.Countable ∧ ∀ B ∈ 𝒯, ∃ A ∈ 𝒞, ∃ A' : ℝ × N → FormSpace,
      F.cylinder.IsGaugeEquivalent (pathForm B) A' ∧
        eLpNorm (A' - pathForm A) 2 T.cylinder.volume ≤ ρ A ∧
          eLpNorm (A' - pathForm A) 4 T.cylinder.volume ≤ ρ A := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  choose! g hg hA using h𝒯
  obtain ⟨G, hG, hc, h1⟩ := F.exists_countable_near (g '' 𝒯) (forall_mem_image.2 hg)
  choose! k hk hgk using fun A hA => h1 (g A) (mem_image_of_mem g hA)
  have hk' (A) (h : A ∈ 𝒯) : k A ∈ F.gaugeGroup := by
    obtain ⟨B, hB, h2⟩ := hG (hk A h)
    exact h2 ▸ hg B hB
  choose! f hf hn using fun A h => exists_isNear (hA A h) hE (hg A h) (hk' A h) (hgk A h)
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have : Fact ((4 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  have h2 (h : N → ℍ[ℝ]) (A : {A // A ∈ 𝒯 ∧ k A = h}) := A.2.2 ▸ hn A.1 A.2.1
  choose s hs hs' using fun h => exists_countable_eLpNorm_sub_le (f := fun A => f A.1)
    (fun A => (h2 h A).memLp_two) (fun A => (h2 h A).memLp_four) fun A => hρ A.1 A.2.1
  refine ⟨⋃ h ∈ G, Subtype.val '' s h, by simp +contextual [subset_def],
    hc.biUnion fun h _ => (hs h).image _, fun B hB => ?_⟩
  obtain ⟨A, hAs, h3, h4⟩ := hs' (k B) ⟨B, hB, rfl⟩
  obtain ⟨w, hw, hwA⟩ := (hf A.1 A.2.1).symm
  have h5 (p : ℝ≥0∞) : eLpNorm (F.cylinder.gaugeTransform w (f B) - pathForm A.1) p
      T.cylinder.volume = eLpNorm (f B - f A.1) p T.cylinder.volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => hwA ▸
      QuaternionBundle.norm_gaugeTransform_sub_gaugeTransform (hw.2 x) _ _)
  exact ⟨A, mem_biUnion (hk B hB) ⟨A, hAs, rfl⟩, _, (hf B hB).trans ⟨w, hw, rfl⟩,
    (h5 2).trans_le h3, (h5 4).trans_le h4⟩

end FurtherProofs.InstantonKnot

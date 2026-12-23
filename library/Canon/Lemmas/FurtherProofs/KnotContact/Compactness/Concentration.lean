/-
Points where measures concentrate.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Local.ConcentrationPoints
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Points where measures concentrate

## Main results

* `KnotContact.Compactness.exists_subseq_measure_ball_lt`: measures of bounded mass concentrate at
  finitely many points.
* `KnotContact.Compactness.exists_ball_forall_half_lt`: a ball about a real point of given mass that
  is smallest up to a factor two among those about the points of a closed set.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ENNReal

namespace KnotContact.Compactness

/-- Along a subsequence measures of bounded mass have finitely many points whose balls have at least
the mass `ε` in the end, and all others have a ball of smaller mass. -/
theorem exists_subseq_measure_ball_lt {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : ℕ → Measure X} {M ε : ℝ≥0∞} (hM : M ≠ ⊤) (hε : ε ≠ 0)
    (h : ∀ n, μ n univ ≤ M) :
    ∃ (φ : ℕ → ℕ) (Z : Finset X), StrictMono φ ∧
      (∀ a ∈ Z, ∀ r > 0, ∀ᶠ n in atTop, ε ≤ μ (φ n) (ball a r)) ∧
        ∀ x ∉ Z, ∃ r > 0, ∀ᶠ n in atTop, μ (φ n) (ball x r) < ε := by
  obtain rfl | hε' := eq_or_ne ε ⊤
  · exact ⟨id, ∅, strictMono_id, by simp, fun x _ => ⟨1, one_pos, .of_forall fun n =>
      ((measure_mono (subset_univ _)).trans (h n)).trans_lt hM.lt_top⟩⟩
  have hb : borel X ≤ ‹MeasurableSpace X› := OpensMeasurableSpace.borel_le
  have key (n : ℕ) (x : X) (r : ℝ) := trim_measurableSet_eq (μ := μ n) hb
    (@measurableSet_closedBall X _ (borel X) (@OpensMeasurableSpace.mk X _ (borel X) le_rfl) x r)
  obtain ⟨φ, Z, hφ, -, h₁, h₂⟩ :=
    @Symplectic.GromovCompactness.exists_subseq_concentrationPoints X _ (borel X)
      (@BorelSpace.mk X _ (borel X) rfl)
      (fun n => (μ n).trim hb) univ M.toReal ε.toReal (ENNReal.toReal_pos hε hε') fun n => by
        rw [ENNReal.ofReal_toReal hM, trim_measurableSet_eq hb .univ]
        exact h n
  simp only [key, ENNReal.ofReal_toReal hε'] at h₁ h₂
  refine ⟨φ, Z, hφ, fun a ha r hr => ?_, fun x hx => ?_⟩
  · exact (h₁ a ha (r / 2) (half_pos hr)).mono fun n hn =>
      hn.trans (measure_mono (closedBall_subset_ball (half_lt_self hr)))
  · obtain ⟨r, hr, h⟩ := h₂ x (mem_univ x) hx
    exact ⟨r, hr, h.mono fun n hn => (measure_mono ball_subset_closedBall).trans_lt hn⟩

/-- If no point of the closed set `A` of real points has the mass `m`, but a ball about one of them
does, there is such a ball for which the balls about points of `A` of half its radius have smaller
mass. -/
theorem exists_ball_forall_half_lt {μ : Measure ℂ} [IsFiniteMeasure μ] {m : ℝ≥0∞} (hm : m ≠ 0)
    {A : Set ℝ} (hA : IsClosed A) (hatom : ∀ x ∈ A, μ {(x : ℂ)} < m) {x₀ r₀ : ℝ} (hx₀ : x₀ ∈ A)
    (h₀ : m ≤ μ (ball (x₀ : ℂ) r₀)) :
    ∃ y ∈ A, ∃ σ > 0, m ≤ μ (ball (y : ℂ) σ) ∧ ∀ x ∈ A, ∀ r ≤ σ / 2, μ (ball (x : ℂ) r) < m := by
  obtain ⟨δ, hδ, h⟩ : ∃ δ > 0, ∀ x ∈ A, ∀ r ≤ δ, μ (ball (x : ℂ) r) < m := by
    by_contra! h
    choose x hxA r hr hx using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨K, -, hK, hKm⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) hm
    have hz (n : ℕ) : ∃ z ∈ K, z ∈ ball (x n : ℂ) (r n) := by
      by_contra! hn
      have h : ball (x n : ℂ) (r n) ⊆ univ \ K := fun z hz => ⟨mem_univ z, fun h => hn z h hz⟩
      exact ((hx n).trans (measure_mono h)).not_gt hKm
    choose z hzK hz using hz
    obtain ⟨a, -, φ, hφ, ha⟩ := hK.tendsto_subseq hzK
    have h₀ : Tendsto (fun n => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    have hxa : Tendsto (fun n => (x (φ n) : ℂ)) atTop (𝓝 a) := (tendsto_iff_of_dist
      (squeeze_zero (fun _ => dist_nonneg) (fun n => (hz (φ n)).le.trans (hr (φ n))) h₀)).1 ha
    obtain ⟨a, haA, rfl⟩ :=
      (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap A hA).mem_of_tendsto hxa
        (.of_forall fun n => mem_image_of_mem _ (hxA _))
    obtain ⟨U, haU, hU, hUm⟩ := Set.exists_isOpen_lt_of_lt _ _ (hatom a haA)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU a (haU rfl)
    have h₁ := h₀.add (tendsto_iff_dist_tendsto_zero.1 hxa)
    rw [add_zero] at h₁
    obtain ⟨n, hn⟩ := (h₁.eventually_lt_const hε).exists
    refine ((hx (φ n)).trans (measure_mono ((ball_subset_ball' ?_).trans hεU))).not_gt hUm
    linarith [hr (φ n)]
  let R : Set ℝ := {r | ∃ x ∈ A, m ≤ μ (ball (x : ℂ) r)}
  have hR : ∀ r ∈ R, δ ≤ r := fun r ⟨x, hxA, hx⟩ =>
    le_of_not_ge fun hr => (h x hxA r hr).not_ge hx
  have hs : δ ≤ sInf R := le_csInf ⟨r₀, x₀, hx₀, h₀⟩ hR
  obtain ⟨σ, ⟨y, hyA, hy⟩, hσ⟩ := exists_lt_of_csInf_lt (s := R) ⟨r₀, x₀, hx₀, h₀⟩
    (show sInf R < 2 * sInf R by linarith)
  refine ⟨y, hyA, σ, hδ.trans_le (hR σ ⟨y, hyA, hy⟩), hy, fun x hxA r hr =>
    lt_of_not_ge fun hx => ?_⟩
  linarith [csInf_le ⟨δ, hR⟩ (show r ∈ R from ⟨x, hxA, hx⟩)]

end KnotContact.Compactness

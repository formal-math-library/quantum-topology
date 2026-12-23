/-
Countably many slice terms which detect one-forms on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic

/-!
# Countably many slice terms over the cylinder

The connections on a closed three-orbifold have a countable basis in the supremum norm, and slice
terms are Lipschitz continuous.  So countably many of them are dense, for the pointwise convergence
of sequences with a common bound.  By dominated convergence, these detect the integrable one-forms
on the cylinder which any of the terms detect.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.exists_countable_tendsto`: countably many slice terms are
  dense.
* `FurtherProofs.Orbifold.SliceTerm.exists_countable_line`: countably many slice terms detect
  one-forms on the cylinder.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter TopologicalSpace
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}

/-- **Countably many slice terms are dense** in `𝓢`: each term in `𝓢` is the limit of a sequence of
them with a common bound. -/
theorem exists_countable_tendsto (𝓢 : Set (SliceTerm F)) :
    ∃ 𝓣 ⊆ 𝓢, 𝓣.Countable ∧ ∀ S ∈ 𝓢, ∃ (m : ℕ) (u : ℕ → SliceTerm F),
      (∀ n, u n ∈ 𝓣 ∧ (u n).bound ≤ m) ∧ ∀ A x, F.IsConnection A →
        Tendsto (fun n => (u n).toFun A x) atTop (𝓝 (S.toFun A x)) := by
  obtain ⟨Y, hY, hY', Ψ, hΨ⟩ := F.forms.exists_dist_le_iff
  obtain ⟨c, hcA, hc, hcd⟩ := (IsSeparable.of_separableSpace
    (Ψ '' {A | F.IsConnection A.1})).exists_countable_dense_subset
  choose A hA hAc using hcA
  have := hc.to_subtype
  let Θ (S : SliceTerm F) (y : c) : Y := Ψ ⟨S.toFun (A y.2).1, (isConnection (hA y.2)).1⟩
  choose d hdS hd hdd using fun m : ℕ => (IsSeparable.of_separableSpace
    (Θ '' {S ∈ 𝓢 | S.bound ≤ m})).exists_countable_dense_subset
  choose v hv hvd using hdS
  have (m : ℕ) := (hd m).to_subtype
  refine ⟨⋃ m, range fun y : d m => v m y.2, iUnion_subset fun m => range_subset_iff.2 fun y =>
    (hv m y.2).1, countable_iUnion fun m => countable_range _, fun S hS => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge S.bound
  obtain ⟨y, hy, hyS⟩ := mem_closure_iff_seq_limit.1 (hdd m (mem_image_of_mem Θ ⟨hS, hm⟩))
  refine ⟨m, fun n => v m (hy n), fun n => ⟨mem_iUnion.2 ⟨m, ⟨y n, hy n⟩, rfl⟩,
    (hv m (hy n)).2⟩, fun B x hB => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨b, hb, hbB⟩ := Metric.mem_closure_iff.1 (hcd ⟨⟨B, hB.1⟩, hB, rfl⟩) (ε / 3 / (m + 1))
    (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_pi_nhds.1 hyS ⟨b, hb⟩) (ε / 3) (by positivity)]
    with n hn
  have h1 (R : SliceTerm F) (hR : R.bound ≤ m) :
      dist (R.toFun B x) (R.toFun (A hb).1 x) ≤ ε / 3 := by
    rw [dist_eq_norm]
    refine (R.norm_toFun_sub_le hB (hA hb) dist_nonneg
      ((hΨ ⟨B, hB.1⟩ (A hb) _ dist_nonneg).1 le_rfl) x).trans ?_
    rw [hAc hb]
    exact (mul_le_mul ((NNReal.coe_le_coe.2 hR).trans (le_add_of_nonneg_right zero_le_one)) hbB.le
      dist_nonneg (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  rw [← hvd m (hy n)] at hn
  have h2 := ((hΨ ⟨_, (isConnection (hA hb)).1⟩ ⟨_, (isConnection (hA hb)).1⟩ _ dist_nonneg).1
    le_rfl x).trans_lt hn
  rw [← dist_eq_norm] at h2
  linarith [dist_triangle4_right ((v m (hy n)).toFun B x) (S.toFun B x)
    ((v m (hy n)).toFun (A hb).1 x) (S.toFun (A hb).1 x), h1 S hm, h1 _ (hv m (hy n)).2]

variable [I.Boundaryless] [SecondCountableTopology N]

/-- **Countably many slice terms** detect the one-forms on the cylinder which the slice terms in
`𝓢` detect. -/
theorem exists_countable_line {𝓢 : Set (SliceTerm F)}
    {C : Set ((ℝ × N → FormSpace) × (ℝ × N → FormSpace))}
    (hC : ∀ z ∈ C, F.cylinder.IsConnection z.1 ∧ F.cylinder.IsConnection z.2 ∧
      Integrable (fun p => ‖z.2 p‖) T.cylinder.volume ∧
        ∃ S ∈ 𝓢, ∫ p, ⟪z.2 p, S.line.toFun z.1 p⟫ ∂T.cylinder.volume ≠ 0) :
    ∃ 𝓣 ⊆ 𝓢, 𝓣.Countable ∧
      ∀ z ∈ C, ∃ S ∈ 𝓣, ∫ p, ⟪z.2 p, S.line.toFun z.1 p⟫ ∂T.cylinder.volume ≠ 0 := by
  obtain ⟨𝓣, h𝓣, hc, h⟩ := exists_countable_tendsto 𝓢
  refine ⟨𝓣, h𝓣, hc, fun z hz => ?_⟩
  obtain ⟨hA, hψ, hi, S, hS, h0⟩ := hC z hz
  obtain ⟨m, u, hu, huS⟩ := h S hS
  have hs := hA.isConnectionPath_timeSlice.isConnection
  have h1 (n : ℕ) (p : ℝ × N) : ‖⟪z.2 p, (u n).line.toFun z.1 p⟫‖ ≤ ‖z.2 p‖ * m := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [line_toFun, InstantonKnot.norm_headForm]
    exact (enorm_le_coe.1 ((u n).enorm_le p.2 (hs p.1))).trans (NNReal.coe_le_coe.2 (hu n).2)
  have h2 (p : ℝ × N) : Tendsto (fun n => ⟪z.2 p, (u n).line.toFun z.1 p⟫) atTop
      (𝓝 ⟪z.2 p, S.line.toFun z.1 p⟫) := by
    simp only [line_toFun]
    exact tendsto_const_nhds.inner (((InstantonKnot.headForm 3
      ℍ[ℝ]).continuous_of_finiteDimensional.tendsto _).comp (huS _ p.2 (hs p.1)))
  obtain ⟨n, hn⟩ := ((tendsto_integral_of_dominated_convergence (fun p => ‖z.2 p‖ * m)
    (fun n => (hψ.1.stronglyMeasurable.inner
      ((u n).line.isSmooth hA).stronglyMeasurable).aestronglyMeasurable) (hi.mul_const _)
    (fun n => ae_of_all _ (h1 n)) (ae_of_all _ h2)).eventually_ne h0).exists
  exact ⟨u n, (hu n).1, hn⟩

end FurtherProofs.Orbifold.SliceTerm

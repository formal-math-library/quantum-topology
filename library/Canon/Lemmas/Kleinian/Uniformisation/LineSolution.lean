/-
Homeomorphisms of the plane with a given dilatation off the real line.
-/
import Canon.Lemmas.Kleinian.Uniformisation.LineExistence
import Canon.Lemmas.Kleinian.Uniformisation.LineWeak
import Canon.Lemmas.MeasurableRiemannMapping.NormalisedSolution
import Canon.Lemmas.MeasurableRiemannMapping.Principal
import Canon.Lemmas.MeasurableRiemannMapping.Smoothing
import Canon.Lemmas.MeasurableRiemannMapping.Subsequence
import Canon.Lemmas.MeasurableRiemannMapping.Uniqueness

/-!
# The solution with given dilatation off the real line

A smooth coefficient of compact support has a normalised solution, the principal solution moved by
an affine map.  So a coefficient of modulus at most `k < 1` that is smooth off the real line is the
dilatation there of a homeomorphism of the plane fixing `0` and `1`.  Such a homeomorphism is
unique among the weak solutions, as the limit of the normalised solutions of mollified coefficients.

## Main results

* `Kleinian.Uniformisation.exists_normalised_smooth`: the smooth case.
* `Kleinian.Uniformisation.exists_lineSolution`: the solution.
* `Kleinian.Uniformisation.lineSolution_unique`: uniqueness.
-/

open Complex Filter MeasureTheory Metric Set Topology
open StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace Kleinian.Uniformisation

/-- A smooth coefficient of compact support and modulus at most `k < 1` has a smooth normalised
solution. -/
theorem exists_normalised_smooth {ν : ℂ → ℂ} {k : ℝ} (hν : ContDiff ℝ ∞ ν)
    (hc : HasCompactSupport ν) (hb : ∀ z, ‖ν z‖ ≤ k) (hk : k < 1) :
    ∃ e : ℂ ≃ₜ ℂ, MeasurableRiemann.IsNormalised k e ∧ ContDiff ℝ ∞ e ∧
      ∀ z, wirtingerBar e z = ν z * wirtinger e z := by
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  have hs : ∀ z, R < ‖z‖ → ν z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => not_lt.2 (mem_closedBall_zero_iff.1 (hR h)) hz
  have hm := hν.continuous.aestronglyMeasurable (μ := (volume : Measure ℂ))
  obtain ⟨un, -, hun, -, -, -, hlim, hdef⟩ :=
    MeasurableRiemann.exists_principal_approximants hm hb hk hs
  obtain ⟨F, hF, hbij, hbel, -, -⟩ := MeasurableRiemannMapping.exists_smooth_solution hν
    (fun z => (hb z).trans_lt hk)
    (MeasurableRiemann.locallyIntegrable_principalRemainder hm hb hk hs)
    (fun n => (hun n).of_le (by simp)) hlim hdef
    (MeasurableRiemann.differentiableOn_principalRemainder hm hb hk hs).continuousOn
    (MeasurableRiemann.tendsto_principalRemainder hm hb hk hs)
  obtain ⟨e, hef, he, heq⟩ := MeasurableRiemann.exists_isNormalised (hF.of_le (by simp)) hbij
    (fun z => (hbel z).2) (fun z => (hbel z).1) hb
  refine ⟨e, he, ?_, heq⟩
  rw [show (⇑e : ℂ → ℂ) = fun z => (F z - F 0) / (F 1 - F 0) from funext hef]
  exact (hF.sub contDiff_const).div_const _

/-- **Existence.** A coefficient of modulus at most `k < 1` that is smooth off the real line is the
dilatation there of a homeomorphism of the plane fixing `0` and `1`, smooth off the line. -/
theorem exists_lineSolution {μ : ℂ → ℂ} {k : ℝ} (hk1 : k < 1)
    (hμ : ContDiffOn ℝ ∞ μ offLine) (hk : ∀ z, ‖μ z‖ ≤ k) :
    ∃ h : ℂ ≃ₜ ℂ, h 0 = 0 ∧ h 1 = 1 ∧ ContDiffOn ℝ ∞ h offLine ∧
      IsDilatationOn μ h offLine :=
  exists_lineSolution_of_smooth hk1 hμ hk fun _ν hν hc hb =>
    (exists_normalised_smooth hν hc hb hk1).imp fun _ h => ⟨h.1, h.2.2⟩

/-- **Uniqueness among weak solutions.** For a coefficient of modulus at most `k < 1` off the line,
continuous there, two normalised homeomorphisms with weak derivatives solving its Beltrami equation
are equal. -/
theorem lineSolution_unique_of_weak {μ : ℂ → ℂ} {k : ℝ} (hk1 : k < 1)
    (hμ : ContinuousOn μ offLine) (hk : ∀ z ∈ offLine, ‖μ z‖ ≤ k) {f g : ℂ ≃ₜ ℂ}
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hg0 : g 0 = 0) (hg1 : g 1 = 1) {p q p' q' : ℂ → ℂ}
    (hf : MeasurableRiemann.HasWeakWirtinger f p q) (hfe : ∀ᵐ z, q z = μ z * p z)
    (hg : MeasurableRiemann.HasWeakWirtinger g p' q') (hge : ∀ᵐ z, q' z = μ z * p' z) :
    f = g := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk I (by simp [offLine]))
  have hm : AEStronglyMeasurable μ volume := by
    have h := hμ.aestronglyMeasurable isOpen_offLine.measurableSet (μ := volume)
    rwa [Measure.restrict_eq_self_of_ae_mem ae_mem_offLine] at h
  have hμb : ∀ᵐ z, ‖μ z‖ ≤ k := ae_mem_offLine.mono hk
  have hloc := MeasurableRiemann.locallyIntegrable_of_ae_bound hm hμb
  set ν : ℕ → ℂ → ℂ := fun n => MeasurableRiemann.mollifyCutoff n μ
  have hνs : ∀ n, ContDiff ℝ ∞ (ν n) := fun n => MeasurableRiemann.contDiff_mollifyCutoff hloc n
  have hνb : ∀ n z, ‖ν n z‖ ≤ k := fun n z => MeasurableRiemann.norm_mollifyCutoff_le hμb n z
  choose e he hes hbel using fun n => exists_normalised_smooth (hνs n)
    (MeasurableRiemann.hasCompactSupport_mollifyCutoff n) (hνb n) hk1
  obtain ⟨h, φ, hφ, -, -, hlim⟩ :=
    MeasurableRiemann.exists_subseq_tendsto_homeomorph hk0 hk1 he
  have key : ∀ {G : ℂ ≃ₜ ℂ}, G 0 = 0 → G 1 = 1 → ∀ {a b : ℂ → ℂ},
      MeasurableRiemann.HasWeakWirtinger G a b → (∀ᵐ z, b z = μ z * a z) → G = h :=
    fun {_} h0 h1 {_ _} hG hq => MeasurableRiemann.eq_of_tendsto_symm hk0 hk1 hm
      (μn := fun n => ν (φ n)) (fun n => (hνs _).continuous) (fun n => hνb _) hμb
      ((MeasurableRiemann.ae_tendsto_mollifyCutoff hloc).mono fun z hz => hz.comp hφ.tendsto_atTop)
      (e := fun n => e (φ n)) (fun n => he _) (fun n => hes _) (fun n => hbel _)
      (fun w => ((hlim ‖w‖).2.tendsto_at (mem_closedBall_zero_iff.2 le_rfl))) h0 h1 hG hq
  rw [key hf0 hf1 hf hfe, key hg0 hg1 hg hge]

/-- The dilatation of a map is continuous where the map has one. -/
theorem IsDilatationOn.continuousOn {μ f : ℂ → ℂ} {U : Set ℂ} (h : IsDilatationOn μ f U)
    (hU : IsOpen U) : ContinuousOn μ U := by
  obtain ⟨h1, h2⟩ := continuousOn_wirtinger hU h.contDiffOn
  have hne : ∀ z ∈ U, wirtinger f z ≠ 0 := fun z hz h0 => by
    have := h.normSq_lt z hz
    rw [h0, map_zero] at this
    exact this.not_ge (normSq_nonneg _)
  refine (h2.div h1 hne).congr fun z hz => ?_
  rw [Pi.div_apply, h.equation z hz, mul_div_cancel_right₀ _ (hne z hz)]

/-- **Uniqueness.** Two homeomorphisms of the plane fixing `0` and `1` with the same dilatation off
the real line, of modulus at most `k < 1`, are equal. -/
theorem lineSolution_unique {μ : ℂ → ℂ} {k : ℝ} (hk1 : k < 1) (hk : ∀ z ∈ offLine, ‖μ z‖ ≤ k)
    {f g : ℂ ≃ₜ ℂ} (hf : IsDilatationOn μ f offLine) (hg : IsDilatationOn μ g offLine)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hg0 : g 0 = 0) (hg1 : g 1 = 1) : f = g :=
  lineSolution_unique_of_weak hk1 (hf.continuousOn isOpen_offLine) hk hf0 hf1 hg0 hg1
    (hasWeakWirtinger_of_isDilatationOn f.continuous f.injective hf hk1 hk)
    (ae_mem_offLine.mono fun z hz => hf.equation z hz)
    (hasWeakWirtinger_of_isDilatationOn g.continuous g.injective hg hk1 hk)
    (ae_mem_offLine.mono fun z hz => hg.equation z hz)

end Kleinian.Uniformisation

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Gauge.UnitsLieAlgebra

/-!
# The commuting pairs of quaternions are singular at `(1, 1)`

The commuting pairs contain lines through `(1, 1)` that span all of `ℍ × ℍ`, so a smooth map of
injective differential that covered a neighbourhood of `(1, 1)` among them would be onto a
neighbourhood in `ℍ × ℍ`, which holds pairs that do not commute.
-/

open Filter Set TopologicalSpace
open scoped Quaternion Topology Manifold ContDiff

noncomputable section

namespace Goldman.CommutingPairs

/-- The commuting pairs of quaternions. -/
def commutingPairs : Set (ℍ[ℝ] × ℍ[ℝ]) := {z | z.1 * z.2 = z.2 * z.1}

theorem line_fst_mem (a : ℍ[ℝ]) (t : ℝ) :
    ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) + t • (a, (0 : ℍ[ℝ])) ∈ commutingPairs := by
  simp [commutingPairs]

theorem line_snd_mem (b : ℍ[ℝ]) (t : ℝ) :
    ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) + t • ((0 : ℍ[ℝ]), b) ∈ commutingPairs := by
  simp [commutingPairs]

/-- If the images of the neighbourhoods of `x₀` are neighbourhoods of `y₀` in a set `C`, and `C`
holds the line through `y₀` in direction `w`, then `w` is in the range of an injective differential
at `x₀`. -/
theorem mem_range_of_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x₀ : E}
    {A : E →L[ℝ] F} {C : Set F} {w : F} (hf : HasFDerivAt f A x₀) (hA : Function.Injective A)
    (himg : ∀ W ∈ 𝓝 x₀, f '' W ∈ 𝓝[C] (f x₀)) (hC : ∀ t : ℝ, f x₀ + t • w ∈ C) :
    w ∈ range A := by
  obtain ⟨K, hK, hanti⟩ := A.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hA)
  have hKr : (0 : ℝ) < K := hK
  have hcl : IsClosed (range A) := by
    have h := Submodule.closed_of_finiteDimensional A.toLinearMap.range
    rwa [LinearMap.coe_range] at h
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδK, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ (K : ℝ) * δ ≤ 1 / 2 ∧
      2 * K * δ * (‖w‖ + 1) ≤ ε / 2 := by
    refine ⟨min (1 / (2 * (K : ℝ))) (ε / (4 * (K : ℝ) * (‖w‖ + 1))), by positivity, ?_, ?_⟩
    · calc (K : ℝ) * min (1 / (2 * (K : ℝ))) (ε / (4 * (K : ℝ) * (‖w‖ + 1)))
          ≤ K * (1 / (2 * K)) := by gcongr; exact min_le_left _ _
        _ = 1 / 2 := by field_simp
    · calc 2 * (K : ℝ) * min (1 / (2 * (K : ℝ))) (ε / (4 * (K : ℝ) * (‖w‖ + 1))) * (‖w‖ + 1)
          ≤ 2 * K * (ε / (4 * K * (‖w‖ + 1))) * (‖w‖ + 1) := by
            gcongr; exact min_le_right _ _
        _ = ε / 2 := by field_simp; ring
  have hW := himg _ (hasFDerivAt_iff_isLittleO.1 hf |>.def hδ)
  have hline : Tendsto (fun t : ℝ => f x₀ + t • w) (𝓝[≠] 0) (𝓝[C] (f x₀)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hC⟩
    have h : Continuous fun t : ℝ => f x₀ + t • w := by fun_prop
    exact (show Tendsto (fun t : ℝ => f x₀ + t • w) (𝓝 0) (𝓝 (f x₀)) by
      simpa using h.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨x, hx, hxt⟩, ht⟩ := ((hline.eventually hW).and self_mem_nhdsWithin).exists
  have ht' : t ≠ 0 := ht
  have ht0 : 0 < |t| := abs_pos.2 ht'
  have hx' : ‖t • w - A (x - x₀)‖ ≤ δ * ‖x - x₀‖ := by
    have h : ‖f x - f x₀ - A (x - x₀)‖ ≤ δ * ‖x - x₀‖ := hx
    rwa [hxt, add_sub_cancel_left] at h
  have hh : ‖x - x₀‖ ≤ K * ‖A (x - x₀)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist (x - x₀) 0
  have hAh : ‖A (x - x₀)‖ ≤ |t| * ‖w‖ + δ * ‖x - x₀‖ := by
    have h := norm_sub_le (t • w) (t • w - A (x - x₀))
    rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs] at h
    linarith
  have hb : ‖x - x₀‖ ≤ 2 * K * (|t| * ‖w‖) := by
    have h1 := mul_le_mul_of_nonneg_left hAh hKr.le
    have h2 := mul_le_mul_of_nonneg_right hδK (norm_nonneg (x - x₀))
    nlinarith
  refine ⟨A (t⁻¹ • (x - x₀)), ⟨_, rfl⟩, ?_⟩
  have he : w - A (t⁻¹ • (x - x₀)) = t⁻¹ • (t • w - A (x - x₀)) := by
    rw [map_smul, smul_sub, inv_smul_smul₀ ht']
  rw [dist_eq_norm, he, norm_smul, norm_inv, Real.norm_eq_abs]
  calc |t|⁻¹ * ‖t • w - A (x - x₀)‖
      ≤ |t|⁻¹ * (δ * (2 * K * (|t| * ‖w‖))) := by
        gcongr; exact hx'.trans (mul_le_mul_of_nonneg_left hb hδ.le)
    _ = 2 * K * δ * ‖w‖ := by field_simp
    _ ≤ 2 * K * δ * (‖w‖ + 1) := by
        gcongr; linarith
    _ < ε := by linarith

/-- No map with injective differential covers a neighbourhood of `(1, 1)` among the commuting
pairs. -/
theorem false_of_covering {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℍ[ℝ] × ℍ[ℝ]} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀)
    (hA : Function.Injective (fderiv ℝ f x₀)) (hx₀ : f x₀ = (1, 1))
    (hmem : ∀ᶠ x in 𝓝 x₀, f x ∈ commutingPairs)
    (himg : ∀ W ∈ 𝓝 x₀, f '' W ∈ 𝓝[commutingPairs] (f x₀)) : False := by
  have hd := (hf.differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ a : ℍ[ℝ], (a, (0 : ℍ[ℝ])) ∈ range (fderiv ℝ f x₀) := fun a =>
    mem_range_of_line hd hA himg fun t => hx₀ ▸ line_fst_mem a t
  have h2 : ∀ b : ℍ[ℝ], ((0 : ℍ[ℝ]), b) ∈ range (fderiv ℝ f x₀) := fun b =>
    mem_range_of_line hd hA himg fun t => hx₀ ▸ line_snd_mem b t
  have htop : (fderiv ℝ f x₀).range = ⊤ := LinearMap.range_eq_top.2 fun z => by
    obtain ⟨u, hu⟩ := h1 z.1
    obtain ⟨v, hv⟩ := h2 z.2
    exact ⟨u + v, (map_add _ u v).trans (by simp only [ContinuousLinearMap.coe_coe, hu, hv]; simp)⟩
  have hnhds := (hf.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj htop
  have hmem' : commutingPairs ∈ 𝓝 ((1 : ℍ[ℝ]), (1 : ℍ[ℝ])) := by
    rw [← hx₀, ← hnhds]
    exact hmem
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hc : Continuous fun t : ℝ => ((1 : ℍ[ℝ]) + t • i, (1 : ℍ[ℝ]) + t • j) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ((1 : ℍ[ℝ]) + t • i, (1 : ℍ[ℝ]) + t • j) ∈ commutingPairs :=
    (show Tendsto (fun t : ℝ => ((1 : ℍ[ℝ]) + t • i, (1 : ℍ[ℝ]) + t • j)) (𝓝 0)
      (𝓝 ((1 : ℍ[ℝ]), (1 : ℍ[ℝ]))) by simpa using hc.tendsto 0).eventually hmem'
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
  have hi : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have hj : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := ⟨rfl, rfl, rfl, rfl⟩
  have h := congrArg QuaternionAlgebra.imK ht
  simp [hi, hj] at h
  have h0 : t * t = 0 := by linarith
  exact ht0 (mul_self_eq_zero.1 h0)

/-- The inclusion of the units in the algebra has the identity as differential. -/
theorem mfderiv_val_apply {R : Type*} [NormedRing R] [CompleteSpace R] [NormedAlgebra ℝ R]
    (a : Rˣ) (v : R) :
    @id R (mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) a v) = v := by
  have he : writtenInExtChartAt 𝓘(ℝ, R) 𝓘(ℝ, R) a (Units.val : Rˣ → R) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ, R) a a)] id := by
    filter_upwards [(Units.isOpenEmbedding_val (R := R)).isOpen_range.mem_nhds
      (show extChartAt 𝓘(ℝ, R) a a ∈ Set.range (Units.val : Rˣ → R) from ⟨a, rfl⟩)] with z hz
    obtain ⟨u, rfl⟩ := hz
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_model_space_eq_id, id_eq,
      PartialEquiv.refl_coe]
    rw [Units.extChartAt_symm_val a u]
  have h : HasMFDerivAt 𝓘(ℝ, R) 𝓘(ℝ, R) (Units.val : Rˣ → R) a (ContinuousLinearMap.id ℝ R) :=
    ⟨Units.continuous_val.continuousAt,
      ((hasFDerivAt_id _).congr_of_eventuallyEq he).hasFDerivWithinAt⟩
  rw [h.mfderiv]
  rfl

end Goldman.CommutingPairs

end

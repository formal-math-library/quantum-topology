/-
Twisted functions are determined by their inner products with smooth twisted functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.GaugeDirection
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedOperator
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CoulombPart
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.LocalRegularity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Smooth twisted functions as test functions

A square integrable twisted function which is orthogonal to all smooth twisted functions with
compact support in an invariant open set vanishes almost everywhere there.  So the functions of
class `L²_1` are dense in the square integrable ones.

## Main results

* `FurtherProofs.PropertyP.ae_eq_zero_of_integral_twisted`: the criterion.
* `FurtherProofs.PropertyP.denseRange_twistedValue`: density.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion RealInnerProductSpace
open MeasureTheory Set Filter Manifold Module
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {q : G → ℍ[ℝ]}
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- **Smooth twisted functions suffice as test functions.** -/
theorem ae_eq_zero_of_integral_twisted (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hr : IsIsometricAction r V₀) {Ω : Set M} (hΩ : IsOpen Ω)
    (hΩG : ∀ (g : G), ∀ x ∈ Ω, g • x ∈ Ω) {f : M → V} (hf : IsCarried r V₀ f)
    (hf2 : MemLp f 2 (frameVolume e))
    (h : ∀ v : M → V, ContMDiff I 𝓘(ℝ, V) ∞ v → HasCompactSupport v → (∀ x ∉ Ω, v x = 0) →
      IsCarried r V₀ v → ∫ x, ⟪f x, v x⟫ ∂frameVolume e = 0) :
    ∀ᵐ x ∂frameVolume e, x ∈ Ω → f x = 0 := by
  have := isLocallyFiniteMeasure_frameVolume he
  have key : ∀ v₀ : V, ∀ᵐ x ∂frameVolume e, x ∈ Ω → ⟪f x, v₀⟫ = 0 := fun v₀ => by
    refine hΩ.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      (((hf2.inner_const v₀).locallyIntegrable one_le_two).locallyIntegrableOn Ω)
      fun g hg hgc hgΩ => ?_
    set b : M → V := fun x => g x • v₀
    have hb : ContMDiff I 𝓘(ℝ, V) ∞ b := hg.smul contMDiff_const
    have hbc : HasCompactSupport b := hgc.smul_right
    have hav := average_starProjection (M := M) hr b
    have h0 : ∀ x ∉ Ω, twistAverage r V₀ b x = 0 := fun x hx => by
      have h1 : ∀ k : G, b (k • x) = 0 := fun k => by
        have h2 : k • x ∉ Ω := fun h2 => hx (by simpa using hΩG k⁻¹ _ h2)
        show g (k • x) • v₀ = 0
        rw [image_eq_zero_of_notMem_tsupport fun h3 => h2 (hgΩ h3), zero_smul]
      simp [twistAverage, h1]
    have h1 := h _ (hav ▸ ht.contMDiff_average hb) (hav ▸ ht.hasCompactSupport_average hbc) h0
      (isCarried_twistAverage hr b)
    have h2 := ht.integral_inner_twistAverage hr hf (f := b)
      (integrable_inner_of_memLp (hb.continuous.memLp_of_hasCompactSupport hbc) hf2)
    simp only [real_inner_comm (f _)] at h2
    rw [h1] at h2
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans h2.symm
    exact (real_inner_smul_right _ _ _).symm
  filter_upwards [ae_all_iff.2 fun i => key (stdOrthonormalBasis ℝ V i)] with x hx hxΩ
  rw [← (stdOrthonormalBasis ℝ V).sum_repr' (f x)]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_comm, hx i hxΩ, zero_smul]

variable {he : IsLocalFrameOn I E ∞ e univ}

/-- **The functions of class `L²_1` are dense** in the square integrable twisted functions. -/
theorem denseRange_twistedValue (ht : IsTwist e q) (hr : IsIsometricAction r V₀) :
    DenseRange (twistedValue r V₀ he) := by
  have h1 : (twistedValue r V₀ he).rangeᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    obtain ⟨f', hff', hf'⟩ := f.2
    have h2 := ae_eq_zero_of_integral_twisted ht he hr isOpen_univ (fun _ _ _ => mem_univ _) hf'
      ((Lp.memLp f.1).ae_eq hff') fun v hv hvc _ hvr => ?_
    · refine Subtype.ext (Lp.ext ?_)
      filter_upwards [h2, hff', Lp.coeFn_zero V 2 (frameVolume e)] with x h3 h4 h5
      exact (h4.trans (h3 (mem_univ x))).trans h5.symm
    · obtain ⟨J, hJ⟩ := exists_jet_of_hasCompactSupport he hv hvc
      have h3 : jetValue he V J =ᵐ[frameVolume e] v := by
        filter_upwards [hJ, coeFn_jetValue he J] with x h3 h4
        rw [h4, h3]
      have h4 : J ∈ twistedJets r V₀ he := (mem_twistedJets_iff ht hr J).2 ⟨v, h3, hvr⟩
      have h5 : ⟪f.1, jetValue he V J⟫ = 0 :=
        (Submodule.mem_orthogonal' _ f).1 hf _ ⟨⟨J, h4⟩, rfl⟩
      rw [← h5, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hff', h3] with x h6 h7
      rw [h6, h7]
  exact (Submodule.dense_iff_topologicalClosure_eq_top
    (s := (twistedValue r V₀ he).toLinearMap.range)).2
      (Submodule.topologicalClosure_eq_top_iff.2 h1)

end FurtherProofs.PropertyP

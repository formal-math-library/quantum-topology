/-
The charge of a connection on a four-manifold with a product end, from its limit there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.TorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume

/-!
# The charge on manifolds with a product end

On the end `N × (0, ∞)` of a framed four-manifold let a connection of finite energy be near a
one-form `β` on the closed three-manifold `N`.  Then its charge is the integral of
`⟨β₀, β₁ β₂⟩` over `N`.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.integral_eq`: integrals over the end.
* `FurtherProofs.PropertyP.IsProductEnd.charge_eq`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ)
include h hf he

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The integral of a function which vanishes off the end. -/
theorem integral_eq {g : M → ℝ}
    (hg : AEStronglyMeasurable g ((frameVolume e).restrict {x | 0 < τ x}))
    (h0 : ∀ x, τ x ≤ 0 → g x = 0) :
    ∫ x, g x ∂frameVolume e =
      ∫ p in Ioi 0 ×ˢ univ, g (j p) ∂volume.prod (frameVolume f) := by
  have hj : AEMeasurable j ((volume.prod (frameVolume f)).restrict (Ioi 0 ×ˢ univ)) := by
    rw [← h.source_eq]
    exact j.continuousOn.aemeasurable j.open_source.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {x | 0 < τ x})
    fun x hx => h0 x (not_lt.1 hx), ← h.map_restrict hf he,
    integral_map hj (h.map_restrict hf he ▸ hg)]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- **The value of a form on the slices**: the integral of `⟨B ∧ B ∧ B⟩` over a shell. -/
theorem integral_wedgeField_eq (hτ : Continuous τ) {β : Fin 3 → N → ℍ[ℝ]}
    (hβ : ∀ i, Continuous (β i)) (hβ0 : ∀ i y, (β i y).re = 0) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x => deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2)
        (fun i k => ⁅∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2,
          ∑ l : Fin 3, R (j.symm x).2 l.succ k • β l (j.symm x).2⁆) l) (frameVolume e) ∧
    ∫ x, deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
      wedgeField (fun i => ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2)
        (fun i k => ⁅∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2,
          ∑ l : Fin 3, R (j.symm x).2 l.succ k • β l (j.symm x).2⁆) l ∂frameVolume e =
      6 * ∫ y, inner ℝ (β 0 y) (β 1 y * β 2 y) ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isLocallyFiniteMeasure_frameVolume he
  set F : M → ℝ := fun x => deriv (stepCutoff n) (τ x) * ∑ l, frameDeriv e l τ x *
    wedgeField (fun i => ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2)
      (fun i k => ⁅∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2,
        ∑ l : Fin 3, R (j.symm x).2 l.succ k • β l (j.symm x).2⁆) l with hF
  have hw : ∀ p : ℝ × N, 0 < p.1 →
      F (j p) = deriv (stepCutoff n) p.1 * (-6 * inner ℝ (β 0 p.2) (β 1 p.2 * β 2 p.2)) :=
    fun p hp => by
      simp only [hF, h.isProductPart.frameDeriv_time hp, h.height p hp,
        j.left_inv (h.mem_source hp)]
      rw [sum_mul_wedgeField (R p.2) fun i => hβ0 i p.2,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).2, mul_one]
  have hz : ∀ x, ¬ τ x ∈ Icc (n : ℝ) (n + 1) → F x = 0 := fun x hx => by
    simp only [hF, deriv_stepCutoff_eq_zero hx, zero_mul]
  have hg : ContinuousOn F {x | 0 < τ x} := by
    have hb : Continuous fun y => -6 * inner ℝ (β 0 y) (β 1 y * β 2 y) :=
      continuous_const.mul ((hβ 0).inner ((hβ 1).mul (hβ 2)))
    refine ((((contDiff_stepCutoff n).continuous_deriv (by simp)).comp hτ).continuousOn.mul
      (hb.comp_continuousOn (continuous_snd.comp_continuousOn
        (h.target_eq ▸ j.continuousOn_symm)))).congr fun x hx => ?_
    obtain ⟨y, hy⟩ := h.exists_eq hx
    have hy' : (j.symm x).2 = y := by rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) hx)]
    simp only [Pi.mul_apply, Function.comp_apply, hy']
    exact (congrArg F hy).symm.trans (hw (τ x, y) hx)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hS : ∀ p ∈ Icc (n : ℝ) (n + 1) ×ˢ (univ : Set N), 0 < p.1 := fun p hp =>
    one_pos.trans_le (hn1.trans hp.1.1)
  have hK : IsCompact (j '' Icc (n : ℝ) (n + 1) ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (j.continuousOn.mono fun p hp => h.mem_source (hS p hp))
  refine ⟨IntegrableOn.integrable_of_forall_notMem_eq_zero ((hg.mono ?_).integrableOn_compact hK)
    fun x hx => hz x fun h' => ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).trans_eq (h.height p (hS p hp)).symm
  · obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans_le (hn1.trans h'.1))
    exact hx ⟨(τ x, y), ⟨h', mem_univ y⟩, hy⟩
  rw [h.integral_eq hf he (hg.aestronglyMeasurable (isOpen_lt continuous_const hτ).measurableSet)
    fun x hx => hz x fun h' => by linarith [h'.1],
    setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p hp => hw p hp.1,
    setIntegral_prod_mul (fun t => deriv (stepCutoff n) t)
      fun y => -6 * inner ℝ (β 0 y) (β 1 y * β 2 y), setIntegral_deriv_stepCutoff (by positivity),
    Measure.restrict_univ, integral_const_mul]
  ring

/-- **The charge is the value of the limit at the end.**  The connection `A` of finite energy is on
the end at a distance in `L²` and `L⁴` from the form `β` on the slices. -/
theorem charge_eq (hτ : IsExhaustion e τ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0)
    (hE : Integrable (energyDensity he A) (frameVolume e)) {β : Fin 3 → N → ℍ[ℝ]}
    (hβ : ∀ i, Continuous (β i)) (hβ0 : ∀ i y, (β i y).re = 0)
    (h2 : ∀ i, MemLp (fun x => A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2) 2
      ((frameVolume e).restrict {x | 1 ≤ τ x}))
    (h4 : ∀ i, MemLp (fun x => A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2) 4
      ((frameVolume e).restrict {x | 1 ≤ τ x})) :
    charge he A = (2 * Real.pi ^ 2)⁻¹ * ∫ y, inner ℝ (β 0 y) (β 1 y * β 2 y) ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have := isLocallyFiniteMeasure_frameVolume he
  have hm : Measurable τ := hτ.contMDiff.continuous.measurable
  -- the form on the slices in the frame of the manifold
  set F : Fin 4 → N → ℍ[ℝ] := fun i y => ∑ l : Fin 3, R y l.succ i • β l y
  have hFc : ∀ i, Continuous (F i) := fun i => continuous_finsetSum _ fun l _ =>
    (h.contMDiff_turn _ _).continuous.smul (hβ l)
  obtain ⟨K, hK⟩ := (isCompact_univ.image (continuous_pi hFc)).isBounded.exists_norm_le
  have hs : ContinuousOn (fun x => (j.symm x).2) {x | 0 < τ x} :=
    continuous_snd.comp_continuousOn (h.target_eq ▸ j.continuousOn_symm)
  have hc : ∀ i, ContinuousOn (fun x => F i (j.symm x).2) {x | 0 < τ x} := fun i =>
    (hFc i).comp_continuousOn hs
  have hV : ∀ n : ℕ, frameVolume e {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤
      ENNReal.ofReal (frameVolume e {x | τ x ≤ 1} + frameVolume f univ).toReal := fun n => by
    rw [ENNReal.ofReal_toReal (ENNReal.add_ne_top.2
      ⟨(hτ.isCompact_le 1).measure_lt_top.ne, measure_ne_top _ _⟩)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact (measure_mono fun x hx => by simpa using hx.2).trans le_self_add
    · exact (h.frameVolume_shell_le hf he hm (by exact_mod_cast hn)).trans le_add_self
  refine congrArg _ (integral_chargeDensity_eq (B := fun i x => F i (j.symm x).2) he hτ hA hA0 hE hV
    (fun i => ((hc i).mono fun x hx => one_pos.trans_le hx).aestronglyMeasurable
      (measurableSet_le measurable_const hm))
    (fun i x => (norm_le_pi_norm (fun i => F i (j.symm x).2) i).trans
      (hK _ (mem_image_of_mem _ (mem_univ _)))) h2 h4 fun n hn =>
      (h.integral_wedgeField_eq hf he hτ.contMDiff.continuous hβ hβ0 hn).2)

end IsProductEnd

end FurtherProofs.PropertyP

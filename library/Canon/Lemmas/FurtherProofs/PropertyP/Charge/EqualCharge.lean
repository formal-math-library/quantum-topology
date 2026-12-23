/-
Connections with the same charge and equivalent limits on a manifold with one end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.ClassOfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Patches
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ExpLimit

/-!
# Connections with the same charge

On a connected manifold whose only end is a product let two connections have the same charge, and
let them tend to transforms of the same connection.  Then a gauge transformation makes the limits
equal.

## Main result

* `FurtherProofs.PropertyP.IsProductEnd.exists_hasExpLimit_of_charge_eq`
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N]
  {G : Type*} [Group G] [Finite G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A B : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}

/-- **Connections with the same charge** and equivalent limits have transforms with the same
limit. -/
theorem IsProductEnd.exists_hasExpLimit_of_charge_eq (h : IsProductEnd G f e τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x)
    (hA : IsConnection I q A) (hB : IsConnection I q B) (hβ : IsConnection J q β)
    (hEA : Integrable (energyDensity he A) (frameVolume e))
    (hEB : Integrable (energyDensity he B) (frameVolume e)) (hc : charge he A = charge he B)
    {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J q) (hAβ : HasExpLimit τ R j A β)
    (hBβ : HasExpLimit τ R j B (gaugeTransform f v β)) :
    ∃ g ∈ gaugeGroup I q, HasExpLimit τ R j (gaugeTransform e g A) (gaugeTransform f v β) := by
  have hτc := hτ.contMDiff.continuous
  have hvβ := hβ.gaugeTransform ht' hf hv
  let u : M → ℍ[ℝ] := fun x => v (j.symm x).2
  have hu : ∀ x, 0 < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ g : G, u (g • x) * q g = q g * u x := fun x hx => by
    refine ⟨?_, hv.2.1 _, fun g => ?_⟩
    · exact hv.1.contMDiffAt.comp x (contMDiff_snd.contMDiffAt.comp x ((h.contMDiffOn_symm x
        (h.target_eq.superset hx)).contMDiffAt (j.open_target.mem_nhds (h.target_eq.superset hx))))
    · simp only [u, (h.symm_smul g hx).1, hv.2.2]
  have hw : ∀ {w : M → ℍ[ℝ]} {x : M}, 0 < τ x → w =ᶠ[𝓝 x] u → ∀ i, ‖gaugeTransform e w A i x -
      ∑ l : Fin 3, R (j.symm x).2 l.succ i • gaugeTransform f v β l (j.symm x).2‖ =
        ‖A i x - ∑ l : Fin 3, R (j.symm x).2 l.succ i • β l (j.symm x).2‖ := fun hx hw i => by
    rw [h.norm_gaugeTransform_sub (w := 1) hv hx (hw.trans (.of_forall fun z => by simp [u]))
      mdifferentiableAt_const one_ne_zero, gaugeTransform_one]
  obtain ⟨δ, hδ, K, hK⟩ := hAβ
  obtain ⟨δ', hδ', K', hK'⟩ := hBβ
  have hd : ∀ x, 1 ≤ τ x → ‖toForm (gaugeTransform e u A - B) x‖ ≤
      4 * (|K| + |K'|) * Real.exp (-min δ δ' * |τ x - 0|) := fun x hx => by
    have hx0 := one_pos.trans_le hx
    rw [sub_zero, abs_of_pos hx0]
    refine (norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _
      ((|K| + |K'|) * Real.exp (-min δ δ' * τ x)) fun i _ => ?_).trans_eq (by simp [mul_assoc]))
    have h1 := norm_sub_le_norm_sub_add_norm_sub (gaugeTransform e u A i x)
      (∑ l : Fin 3, R (j.symm x).2 l.succ i • gaugeTransform f v β l (j.symm x).2) (B i x)
    have h3 := hK' x hx i
    rw [hw hx0 .rfl] at h1
    rw [norm_sub_rev] at h3
    have h2 : ∀ {a b : ℝ}, min δ δ' ≤ a → b * Real.exp (-a * τ x) ≤
        |b| * Real.exp (-min δ δ' * τ x) := fun {a b} hab =>
      mul_le_mul (le_abs_self b) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
        (abs_nonneg b)
    refine h1.trans ((add_le_add ((hK x hx i).trans (h2 (min_le_left _ _)))
      (h3.trans (h2 (min_le_right _ _)))).trans_eq (add_mul _ _ _).symm)
  have hm : IsOpen {x | 1 < τ x} := isOpen_lt continuous_const hτc
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le_of_exp hf he hτc.measurable (lt_min hδ hδ')
  obtain ⟨g, hg, L, hL, hgu⟩ := exists_mem_gaugeGroup_eq_of_charge_eq he ht hτ hτG hA hB hEA hEB
    (u := u) (R := 1) (fun x hx => hu x (one_pos.trans hx))
    ⟨((continuousOn_toForm_gaugeTransform he hm (fun x hx =>
      ⟨(hu x (one_pos.trans hx)).1, (hu x (one_pos.trans hx)).2.1⟩) hA).sub
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
          (hB i).1.continuous)).continuousOn).aestronglyMeasurable hm.measurableSet,
      (hC _ (Ioi 1) (4 * (|K| + |K'|)) 0 0 measurableSet_Ioi (Ioi_subset_Ioi zero_le_one)
        (by positivity) (fun x hx => (hd x (le_of_lt hx)).trans (by
          nlinarith [Real.exp_pos (-min δ δ' * |τ x - 0|), abs_nonneg K, abs_nonneg K'])) 2
            (by simp)).trans_lt ENNReal.ofReal_lt_top⟩
    ⟨4 * (|K| + |K'|), fun x hx => (hd x (le_of_lt hx)).trans (mul_le_of_le_one_right
      (by positivity) (Real.exp_le_one_iff.2 (by
        nlinarith [abs_nonneg (τ x - 0), lt_min hδ hδ'])))⟩ hc
  obtain ⟨T, hT⟩ := hL.bddAbove_image hτc.continuousOn
  refine ⟨g, hg, h.hasExpLimit (K := K) (T := max 1 (T + 1))
    (fun i => (hA.gaugeTransform ht he hg i).1.continuous) (fun i => (hvβ i).1.continuous) hδ
    fun x hx i => ?_⟩
  obtain ⟨hx1, hx2⟩ := max_le_iff.1 hx
  rw [hw (one_pos.trans_le hx1) (by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h1 : x ∈ L => by
      linarith [hT (mem_image_of_mem τ h1)]] with y hy using hgu y hy)]
  exact hK x hx1 i

end FurtherProofs.PropertyP

/-
The end of a framed curve replaced by a piece of another parametrisation of the same band.
-/
import Canon.Lemmas.RibbonGraph.Straighten

/-!
# Grafting the end of a framed curve

Two framed curves with parameters in `[0, 1]` run through one band when each is a change of
parameter of the other, the framings being equal up to positive factors and multiples of the
velocity.  If a second framed curve runs through the band of the first near an end of it, and goes
on beyond this end, the first curve can be changed near the end so that it coincides with the
second there, also beyond the end.

## Main definitions

* `FurtherNotions.CubeReplace.SameBand`: two framed curves run through one band.

## Main results

* `FurtherNotions.CubeReplace.exists_graft`: the change near one end.
-/

open Set Filter RibbonGraphB
open scoped Topology ContDiff

noncomputable section

namespace FurtherNotions.CubeReplace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `γ'` with framing `ν'` runs, for parameters in `[0, 1]`, through the band of the curve
`γ` with framing `ν`, in the same direction and with the same ends. -/
def SameBand (γ ν γ' ν' : ℝ → E) : Prop :=
  ∃ ψ : ℝ → ℝ, BijOn ψ (Icc 0 1) (Icc 0 1) ∧ (∀ e, ψ (level e) = level e) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, γ' s = γ (ψ s) ∧ (∃ c > (0 : ℝ), deriv γ' s = c • deriv γ (ψ s)) ∧
      ∃ b > (0 : ℝ), ∃ c : ℝ, ν' s = b • ν (ψ s) + c • deriv γ (ψ s)

/-- A framed curve runs through its own band. -/
theorem SameBand.refl (γ ν : ℝ → E) : SameBand γ ν γ ν :=
  ⟨id, bijOn_id _, fun _ => rfl, fun _ _ => ⟨rfl, ⟨1, one_pos, (one_smul _ _).symm⟩,
    1, one_pos, 0, by simp⟩⟩

/-- Two framed curves that run through the band of a third one run through one band. -/
theorem SameBand.trans {γ ν γ₁ ν₁ γ₂ ν₂ : ℝ → E} (h : SameBand γ ν γ₁ ν₁)
    (h' : SameBand γ₁ ν₁ γ₂ ν₂) : SameBand γ ν γ₂ ν₂ := by
  obtain ⟨ψ, hψ, hψe, hψs⟩ := h
  obtain ⟨χ, hχ, hχe, hχs⟩ := h'
  refine ⟨ψ ∘ χ, hψ.comp hχ, fun e => by simp [hχe, hψe], fun s hs => ?_⟩
  obtain ⟨h1, ⟨c, hc, h2⟩, b, hb, d, h3⟩ := hχs s hs
  obtain ⟨h1', ⟨c', hc', h2'⟩, b', hb', d', h3'⟩ := hψs (χ s) (hχ.mapsTo hs)
  refine ⟨h1.trans h1', ⟨c * c', mul_pos hc hc', by rw [h2, h2', smul_smul]; rfl⟩, b * b',
    mul_pos hb hb', b * d' + d * c', ?_⟩
  rw [h3, h3', h2']
  simp only [smul_add, smul_smul, add_smul, Function.comp_apply]
  abel

/-- **Grafting.**  Near the end `e` of the curve `γ` with framing `ν`, the curve `C` with framing
`M` runs through the same band up to the end at its parameter `0`, with the increasing change of
parameter `h`.  Then `γ` is changed near this end into a curve that is `C` there, also beyond the
end, and the framing likewise. -/
theorem exists_graft {γ ν : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν) (e : Bool)
    {C M : ℝ → E} (hC : ContDiff ℝ ∞ C) (hM : ContDiff ℝ ∞ M) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (h0 : h 0 = 0) (hd : 0 < deriv h 0)
    (hCM : ∀ᶠ u in 𝓝[≤] (0 : ℝ), C u = γ (fromEnd e (h u)) ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
      M u = b • ν (fromEnd e (h u)) + c • deriv γ (fromEnd e (h u))) :
    ∃ γ' ν' : ℝ → E, ContDiff ℝ ∞ γ' ∧ ContDiff ℝ ∞ ν' ∧ SameBand γ ν γ' ν' ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), γ' (fromEnd e u) = C u ∧ ν' (fromEnd e u) = M u) ∧
      ∀ᶠ s in 𝓝 (level !e), γ' s = γ s ∧ ν' s = ν s := by
  have hhd : Differentiable ℝ h := hh.differentiable (by simp)
  have hγd : Differentiable ℝ γ := hγ.differentiable (by simp)
  -- the interval on which the hypotheses hold
  obtain ⟨η, hη, hη2, hnear⟩ : ∃ η > (0 : ℝ), η < 1 / 2 ∧ ∀ u ∈ Icc (-η) 0, 0 < deriv h u ∧
      C u = γ (fromEnd e (h u)) ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
        M u = b • ν (fromEnd e (h u)) + c • deriv γ (fromEnd e (h u)) := by
    have h1 : ∀ᶠ u in 𝓝[≤] (0 : ℝ), 0 < deriv h u :=
      nhdsWithin_le_nhds ((hh.continuous_deriv (by simp)).continuousAt.eventually
        (Ioi_mem_nhds hd))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (h1.and hCM)
    refine ⟨min (δ / 2) (1 / 4), lt_min (half_pos hδ) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun u hu => hsub ⟨?_, hu.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hu.2]
    linarith [hu.1, min_le_left (δ / 2) (1 / 4)]
  obtain ⟨b, hb, hb0, hhb⟩ : ∃ b, -η < b ∧ b < 0 ∧ -η < h b := by
    have h1 : ∀ᶠ u in 𝓝[<] (0 : ℝ), -η < h u := nhdsWithin_le_nhds
      (hhd.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [h0]; linarith)))
    have h2 : ∀ᶠ u in 𝓝[<] (0 : ℝ), -η < u :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
    obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    exact ⟨u, hu2, hu3, hu1⟩
  -- the change of parameter
  obtain ⟨k, hk, hk', hkl, hkr⟩ := exists_smooth_glue_of_deriv_pos
    (contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)) hh (a := -η) (a₀ := 0) (b₀ := -η) (b := b)
    (by linarith) hb hb (fun t _ => by simp)
    (fun t ht => (hnear t ⟨ht.1, ht.2.trans hb0.le⟩).1) hhb
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  have hkpos : ∀ τ ∈ Icc (-1 : ℝ) 0, 0 < deriv k τ := by
    intro τ hτ
    rcases lt_or_ge τ (-η) with h1 | h1
    · have : k =ᶠ[𝓝 τ] id := by
        filter_upwards [Iio_mem_nhds h1] with t ht using hkl t (le_of_lt ht)
      rw [this.deriv_eq]
      simp
    rcases le_or_gt τ b with h2 | h2
    · exact hk' τ ⟨h1, h2⟩
    · have : k =ᶠ[𝓝 τ] h := by
        filter_upwards [Ioi_mem_nhds h2] with t ht using hkr t (le_of_lt ht)
      rw [this.deriv_eq]
      exact (hnear τ ⟨h1, hτ.2⟩).1
  have hkmono : StrictMonoOn k (Icc (-1) 0) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hkd.continuous.continuousOn
      fun t ht => hkpos t (interior_subset ht)
  have hk0 : k 0 = 0 := (hkr 0 hb0.le).trans h0
  have hk1 : k (-1) = -1 := hkl (-1) (by linarith)
  have hkmem : ∀ τ ∈ Icc (-1 : ℝ) 0, k τ ∈ Icc (-1 : ℝ) 0 := fun τ hτ =>
    ⟨hk1 ▸ hkmono.monotoneOn ⟨le_rfl, by norm_num⟩ hτ hτ.1,
      (hkmono.monotoneOn hτ ⟨by norm_num, le_rfl⟩ hτ.2).trans hk0.le⟩
  have hbij : BijOn k (Icc (-1) 0) (Icc (-1) 0) := by
    refine ⟨hkmem, hkmono.injOn, fun u hu => ?_⟩
    have := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hkd.continuous.continuousOn
    rw [hk0, hk1] at this
    exact this hu
  -- the cut-off
  set χ : ℝ → ℝ := smoothStep b (b / 2) with hχ
  have hbb : b < b / 2 := by linarith
  have hχs : ContDiff ℝ ∞ χ := contDiff_smoothStep _ _
  set G : ℝ → E := fun τ => γ (fromEnd e (k τ)) + χ τ • (C τ - γ (fromEnd e (k τ))) with hG
  set N : ℝ → E := fun τ => ν (fromEnd e (k τ)) + χ τ • (M τ - ν (fromEnd e (k τ))) with hN
  have hγk : ContDiff ℝ ∞ fun τ => γ (fromEnd e (k τ)) := hγ.comp ((contDiff_fromEnd e).comp hk)
  have hνk : ContDiff ℝ ∞ fun τ => ν (fromEnd e (k τ)) := hν.comp ((contDiff_fromEnd e).comp hk)
  have hGs : ContDiff ℝ ∞ G := hγk.add (hχs.smul (hC.sub hγk))
  have hNs : ContDiff ℝ ∞ N := hνk.add (hχs.smul (hM.sub hνk))
  have hGk : ∀ τ ≤ 0, G τ = γ (fromEnd e (k τ)) := by
    intro τ hτ
    simp only [hG]
    rcases le_or_gt τ b with h1 | h1
    · rw [hχ, smoothStep_of_le hbb h1, zero_smul, add_zero]
    · rw [hkr τ h1.le, (hnear τ ⟨(hb.trans h1).le, hτ⟩).2.1, sub_self, smul_zero, add_zero]
  have hGd : Differentiable ℝ G := hGs.differentiable (by simp)
  refine ⟨fun s => G (toEnd e s), fun s => N (toEnd e s), hGs.comp (contDiff_toEnd e),
    hNs.comp (contDiff_toEnd e), ⟨fun s => fromEnd e (k (toEnd e s)), ?_, ?_, ?_⟩, ?_, ?_⟩
  · have h1 : BijOn (toEnd e) (Icc 0 1) (Icc (-1) 0) :=
      ⟨fun s hs => toEnd_mem hs, fun s _ s' _ h => by
        rw [← fromEnd_toEnd e s, h, fromEnd_toEnd],
        fun τ hτ => ⟨fromEnd e τ, fromEnd_mem hτ, toEnd_fromEnd e τ⟩⟩
    have h2 : BijOn (fromEnd e) (Icc (-1) 0) (Icc 0 1) :=
      ⟨fun s hs => fromEnd_mem hs, fun s _ s' _ h => by
        rw [← toEnd_fromEnd e s, h, toEnd_fromEnd],
        fun τ hτ => ⟨toEnd e τ, toEnd_mem hτ, fromEnd_toEnd e τ⟩⟩
    exact h2.comp (hbij.comp h1)
  · intro e'
    rcases Bool.eq_or_eq_not e' e with rfl | rfl
    · simp only [toEnd_level, hk0, fromEnd_zero]
    · simp only [toEnd_level_not, hk1, fromEnd_neg_one]
  · intro s hs
    have hτ := toEnd_mem (e := e) hs
    refine ⟨hGk _ hτ.2, ⟨deriv k (toEnd e s), hkpos _ hτ, ?_⟩, ?_⟩
    · have h1 : HasDerivAt (fun s => G (toEnd e s)) (outward e • deriv G (toEnd e s)) s :=
        (hGd _).hasDerivAt.scomp s (hasDerivAt_toEnd e s)
      have h2 : HasDerivAt (fun τ => γ (fromEnd e (k τ)))
          ((outward e * deriv k (toEnd e s)) • deriv γ (fromEnd e (k (toEnd e s))))
          (toEnd e s) := by
        have h3 := (hasDerivAt_fromEnd e (k (toEnd e s))).comp (toEnd e s) (hkd _).hasDerivAt
        exact (hγd _).hasDerivAt.scomp (toEnd e s) h3
      have h3 : deriv G (toEnd e s) =
          (outward e * deriv k (toEnd e s)) • deriv γ (fromEnd e (k (toEnd e s))) := by
        rw [← h2.deriv]
        exact deriv_eq_of_eqOn_Icc (by norm_num : (-1 : ℝ) < 0) (hGd _) h2.differentiableAt
          (fun τ hτ => hGk τ hτ.2) hτ
      rw [h1.deriv, h3, smul_smul, ← mul_assoc, outward_mul_self, one_mul]
    · simp only [hN]
      rcases le_or_gt (toEnd e s) b with h1 | h1
      · exact ⟨1, one_pos, 0, by rw [hχ, smoothStep_of_le hbb h1]; simp⟩
      · obtain ⟨-, -, β, hβ, c, h2⟩ := hnear (toEnd e s) ⟨(hb.trans h1).le, hτ.2⟩
        have h3 : 0 ≤ χ (toEnd e s) := smoothStep_nonneg _ _ _
        have h4 : χ (toEnd e s) ≤ 1 := smoothStep_le_one _ _ _
        refine ⟨1 - χ (toEnd e s) + χ (toEnd e s) * β, ?_, χ (toEnd e s) * c, ?_⟩
        · rcases h4.lt_or_eq with h5 | h5
          · have := mul_nonneg h3 hβ.le
            linarith
          · rw [h5]
            linarith
        · rw [hkr _ h1.le, h2]
          module
  · filter_upwards [Ioi_mem_nhds (show b / 2 < 0 by linarith)] with u hu
    have h1 : χ u = 1 := smoothStep_of_ge hbb (le_of_lt hu)
    simp only [toEnd_fromEnd, hG, hN, h1, one_smul, add_sub_cancel]
    exact ⟨trivial, trivial⟩
  · have h1 : Tendsto (toEnd e) (𝓝 (level !e)) (𝓝 (-1)) := by
      have := (continuous_toEnd e).continuousAt (x := level !e)
      rwa [ContinuousAt, toEnd_level_not] at this
    filter_upwards [h1.eventually (Iio_mem_nhds (show (-1 : ℝ) < -η by linarith))] with s hs
    have h2 : χ (toEnd e s) = 0 := smoothStep_of_le hbb ((le_of_lt hs).trans hb.le)
    have h3 : k (toEnd e s) = toEnd e s := hkl _ (le_of_lt hs)
    simp only [hG, hN, h2, h3, zero_smul, add_zero, fromEnd_toEnd]
    exact ⟨trivial, trivial⟩

end FurtherNotions.CubeReplace

end

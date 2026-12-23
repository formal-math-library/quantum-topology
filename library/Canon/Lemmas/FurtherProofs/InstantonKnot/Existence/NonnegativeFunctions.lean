/-
Non-negative functions of transports suffice for the separation in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.IntervalSeparation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Tori.Noncompact

/-!
# Non-negative functions of transports

A function of the transports round loops that vanishes far from a connection is a difference of two
non-negative ones: multiply its sum with a constant, and the constant, by a cut-off.  So statements
about the derivatives of all such functions follow from those about non-negative ones.  Thin tori
make of them non-negative cylinder functions.

## Main results

* `FurtherProofs.InstantonKnot.IsTestFunction.exists_seq_cylinderData`: the cylinder functions.
* `FurtherProofs.InstantonKnot.IsTestFunction.integral_loopVariation_eq_zero`: the differences.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {l : ℕ} {x₀ : M}
  {c : Fin l → ℝ → M} {f : (Fin l → ℍ[ℝ]) → ℝ}

namespace IsTestFunction

/-- **Thin tori with non-negative functions**: cylinder functions whose derivatives tend to that of
the function of the transports.  They vanish at last near each of the given connections. -/
theorem exists_seq_cylinderData [T2Space M] [SigmaCompactSpace M] {S : Set (Form M)}
    (hf : IsTestFunction e S (x₀ := x₀) c f) (h0 : ∀ v, (∀ j, ‖v j‖ = 1) → 0 ≤ f v) :
    ∃ D : ℕ → CylinderData M, (∀ n B, IsConnection B → 0 ≤ (D n).eval e B) ∧
      (∀ B b, IsConnection B → IsConnection b →
        Tendsto (fun n => deriv (fun s : ℝ => (D n).eval e (B + s • b)) 0) atTop
          (𝓝 (loopVariation e f c B b))) ∧
      (∃ K : ℝ, ∀ n B b (R : ℝ), IsConnection B → IsConnection b → 0 ≤ R →
        (∀ a x, ‖b a x‖ ≤ R) → |deriv (fun s : ℝ => (D n).eval e (B + s • b)) 0| ≤ K * R) ∧
      ∀ γ ∈ S, IsConnection γ → ∃ ε > 0, ∀ᶠ n in atTop, ∀ B, IsConnection B →
        (∀ a x, ‖(B - γ) a x‖ ≤ ε) → (D n).eval e B = 0 := by
  choose γ hγ hper hrest hγc using fun j => exists_periodic_eq_flatLoop e (hf.isFlatPath j)
  obtain ⟨q, hq⟩ := exists_isTorusSequence e hγ hper
    ⟨1, one_pos, fun j j' τ hτ => by rw [hrest j τ hτ, hrest j' τ hτ]⟩
  obtain ⟨D₀⟩ := nonempty_cylinderData (M := M)
  refine ⟨hq.data D₀ hf.contDiff hf.conj_eq, fun n B hB => ?_, fun B b hB hb => ?_,
    hq.exists_abs_deriv_eval_le D₀ hf.contDiff hf.conj_eq,
    fun B₀ hB₀ h1 => hq.exists_eval_eq D₀ hf.contDiff hf.conj_eq hγ h1 ?_⟩
  · rw [CylinderData.eval_eq_loopHolonomy e _ 0 hB]
    refine integral_nonneg fun y => mul_nonneg ?_ (D₀.nonneg_μ y)
    rw [(loopHolonomy_eq e (hq.data D₀ hf.contDiff hf.conj_eq n) hB hB y).1]
    exact h0 _ fun j => norm_curveTransport e (hq.contMDiff_line n j y) hB _
  · have h1 := hq.tendsto_deriv_eval D₀ hf.contDiff hf.conj_eq hγ hB hb
    simp only [fun j => (hγc j B b hB hb).1, fun j => (hγc j B b hB hb).2] at h1
    exact h1
  · simpa only [fun j => (hγc j B₀ B₀ h1 h1).1] using hf.eventually_eq_zero B₀ hB₀

variable {x₁ : M} {n : ℕ} {c₁ : Fin n → ℝ → M} {r : Fin n → ℝ} {η : ℝ}

/-- **Differences of non-negative functions**: a function that vanishes near the transports of far
connections. -/
private theorem exists_sub [PreconnectedSpace M] (hc₁ : ∀ j, IsFlatPath x₁ x₁ (c₁ j)) (hη : 0 < η)
    (hf : IsTestFunction e {γ | IsConnection γ ∧
      η / 2 ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re - r j) ^ 2} (x₀ := x₀) c f) :
    ∃ (m : ℕ) (c' : Fin m → ℝ → M) (f' : Fin 2 → (Fin m → ℍ[ℝ]) → ℝ),
      (∀ i, IsTestFunction e {γ | IsConnection γ ∧
        η ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re - r j) ^ 2} (x₀ := x₀) c' (f' i)) ∧
      (∀ i v, (∀ j, ‖v j‖ = 1) → 0 ≤ f' i v) ∧ ∀ B b, IsConnection B → IsConnection b →
        loopVariation e f c B b =
          loopVariation e (f' 0) c' B b - loopVariation e (f' 1) c' B b := by
  choose c₂ hc₂ hre using fun j => exists_loop_re_eq e (hc₁ j) x₀
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 1).exists_bound_of_continuousOn
    hf.contDiff.continuous.continuousOn
  have hK' (v : Fin l → ℍ[ℝ]) (hv : ∀ j, ‖v j‖ = 1) : |f v| ≤ K := hK v <|
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (hv j).le)
  -- the cut-off
  let R : (Fin n → ℍ[ℝ]) → ℝ := fun v => ∑ j, ((v j).re - r j) ^ 2
  have hR : ContDiff ℝ ∞ R := by
    have h1 (q : ℍ[ℝ]) : q.re = innerSL ℝ (1 : ℍ[ℝ]) q := by simp [Quaternion.inner_def]
    simp only [R, h1]
    fun_prop
  let κ : (Fin n → ℍ[ℝ]) → ℝ := fun v => Real.smoothTransition (3 - 4 * R v / η)
  have hκ : ContDiff ℝ ∞ κ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul hR).div_const _))
  -- the two functions
  let fst : (Fin (l + n) → ℍ[ℝ]) → Fin l → ℍ[ℝ] := fun v j => v (Fin.castAdd n j)
  let snd : (Fin (l + n) → ℍ[ℝ]) → Fin n → ℍ[ℝ] := fun v j => v (Fin.natAdd l j)
  have hfst : ContDiff ℝ ∞ fst := contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] (Fin.castAdd n j)
  have hsnd : ContDiff ℝ ∞ snd := contDiff_pi.2 fun j => contDiff_apply ℝ ℍ[ℝ] (Fin.natAdd l j)
  have key {f : (Fin l → ℍ[ℝ]) → ℝ} (hf' : ContDiff ℝ ∞ f)
      (hfi : ∀ (g : ℍ[ℝ]) (q : Fin l → ℍ[ℝ]), ‖g‖ = 1 → f (fun j => g * q j * star g) = f q) :
      IsTestFunction e {γ | IsConnection γ ∧
        η ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re - r j) ^ 2} (x₀ := x₀) (Fin.append c c₂)
          fun v => κ (snd v) * f (fst v) := by
    refine ⟨Fin.addCases (by simpa using hf.isFlatPath) (by simpa using hc₂),
      (hκ.comp hsnd).mul (hf'.comp hfst), fun g q hg => congrArg₂ (· * ·)
        (by simp only [κ, R, snd, re_conj_unit hg]) (hfi g (fst q) hg), fun γ hγ => ?_⟩
    have h1 : 3 / 4 * η < R (snd fun j => curveTransport e γ (Fin.append c c₂ j) 1) := by
      simp only [R, snd, Fin.append_right, hre _ γ hγ.1]
      linarith [hγ.2]
    have h2 : Continuous fun v => R (snd v) := hR.continuous.comp hsnd.continuous
    filter_upwards [(h2.tendsto _).eventually_const_lt h1] with v hv
    refine mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos ?_) _
    rw [sub_nonpos, le_div_iff₀ hη]
    linarith
  have h1 := key (f := fun v => f v + K) (hf.contDiff.add contDiff_const) fun g q hg => by
    rw [hf.conj_eq g q hg]
  have h2 := key (f := fun _ => K) contDiff_const fun _ _ _ => rfl
  refine ⟨_, _, ![_, _], Fin.forall_fin_two.2 ⟨h1, h2⟩, Fin.forall_fin_two.2 ⟨fun v hv => ?_,
    fun v hv => ?_⟩, fun B b hB hb => ?_⟩
  · refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    linarith [(abs_le.1 (hK' (fst v) fun j => hv _)).1]
  · exact mul_nonneg (Real.smoothTransition.nonneg _)
      ((abs_nonneg _).trans (hK' (fst v) fun j => hv _))
  -- the functions agree near the transports of each connection
  have hs : IsSmoothPath fun s : ℝ => B + s • b := fun a =>
    ((hB a).1.comp contMDiff_snd).add ((contDiff_fst.smul contDiff_snd).comp_contMDiff
      (contMDiff_fst.prodMk_space ((hb a).1.comp contMDiff_snd)))
  have h3 {m : ℕ} {y : M} {c : Fin m → ℝ → M} (hc : ∀ j, IsFlatPath y y (c j)) :
      Tendsto (fun (s : ℝ) j => curveTransport e (B + s • b) (c j) 1) (𝓝 0)
        (𝓝 fun j => curveTransport e B (c j) 1) :=
    Continuous.tendsto' (continuous_pi fun j => (contDiff_curveTransport_time e (hc j).1
      (fun s => hB.add (hb.smul s)) hs).continuous.comp (f := fun s : ℝ => ((1 : ℝ), s))
        (by fun_prop)) 0 _ (by simp)
  refine (hasDerivAt_loop_line e (fun j => (hf.isFlatPath j).1) hf.contDiff hB hb).unique
    (((hasDerivAt_loop_line e (fun j => (h1.isFlatPath j).1) h1.contDiff hB hb).sub
      (hasDerivAt_loop_line e (fun j => (h2.isFlatPath j).1) h2.contDiff hB
        hb)).congr_of_eventuallyEq ?_)
  by_cases hη' : η / 2 ≤ R fun j => curveTransport e B (c₁ j) 1
  · filter_upwards [(h3 hf.isFlatPath).eventually (hf.eventually_eq_zero B ⟨hB, hη'⟩)] with s hs
    simp [fst, hs]
  · have h4 : R (fun j => curveTransport e B (c₂ j) 1) < η / 2 := by
      simpa [R, hre _ _ hB] using hη'
    filter_upwards [((hR.continuous.tendsto _).comp (h3 hc₂)).eventually_lt_const h4] with s hs
    have h5 : κ (fun j => curveTransport e (B + s • b) (c₂ j) 1) = 1 := by
      refine Real.smoothTransition.one_of_one_le ?_
      rw [le_sub_comm, div_le_iff₀ hη]
      linarith [Function.comp_apply ▸ hs]
    simp [fst, snd, h5]

/-- **Non-negative functions suffice**: let the derivatives along `w` of the non-negative functions
of transports that vanish near those of far connections have integral zero.  Then so have those of
all functions that vanish near the transports of the connections at half the distance. -/
theorem integral_loopVariation_eq_zero [PreconnectedSpace M] {A w : ℝ → Form M}
    (hA : IsSmoothPath A) (hA' : ∀ t, IsConnection (A t)) (hw : IsSmoothPath w)
    (hw' : ∀ t, IsConnection (w t)) {C δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ t a x, ‖w t a x‖ ≤ C * Real.exp (-δ * |t|))
    (hc₁ : ∀ j, IsFlatPath x₁ x₁ (c₁ j)) (hη : 0 < η)
    (h0 : ∀ (l : ℕ) (x₀ : M) (c : Fin l → ℝ → M) (f : (Fin l → ℍ[ℝ]) → ℝ),
      IsTestFunction e {γ | IsConnection γ ∧
        η ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re - r j) ^ 2} (x₀ := x₀) c f →
      (∀ v, (∀ j, ‖v j‖ = 1) → 0 ≤ f v) → ∫ t, loopVariation e f c (A t) (w t) = 0)
    (hf : IsTestFunction e {γ | IsConnection γ ∧
      η / 2 ≤ ∑ j, ((curveTransport e γ (c₁ j) 1).re - r j) ^ 2} (x₀ := x₀) c f) :
    ∫ t, loopVariation e f c (A t) (w t) = 0 := by
  obtain ⟨m, c', f', hf', h1, h2⟩ := hf.exists_sub hc₁ hη
  have hi (i : Fin 2) : Integrable fun t => loopVariation e (f' i) c' (A t) (w t) := by
    obtain ⟨N, -, hN⟩ := exists_abs_loopVariation_le e (fun j => ((hf' i).isFlatPath j).1)
      (hf' i).contDiff
    refine ((integrable_exp_neg_mul_abs hδ).const_mul (N * C)).mono'
      (contDiff_loopVariation_time e (fun j => ((hf' i).isFlatPath j).1) (hf' i).contDiff hA hA'
        hw).continuous.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [mul_assoc]
    exact hN _ _ _ (hA' t) ((norm_nonneg _).trans (hbound t 0 x₁)) (hbound t)
  refine (integral_congr_ae (ae_of_all _ fun t => h2 _ _ (hA' t) (hw' t))).trans
    ((integral_sub (hi 0) (hi 1)).trans ?_)
  rw [h0 _ _ _ _ (hf' 0) (h1 0), h0 _ _ _ _ (hf' 1) (h1 1), sub_zero]

end IsTestFunction

end FurtherProofs.InstantonKnot

end

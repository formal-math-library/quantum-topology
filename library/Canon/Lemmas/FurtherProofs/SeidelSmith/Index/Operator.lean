/-
The index of a tamed Cauchy-Riemann operator of the strip, read in a gauge.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Operator
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Gauge

/-!
# The index in a gauge

An operator `ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + P ξ` on the strip, with real vectors on the edges, is Fredholm
when in a gauge `A` is a tamed field and `P` has at each end the value of the equation linearised
at a constant map.  Its index is the difference of the numbers of multiples of `π` below the speeds
of the gauge at the two ends.

## Main results

* `SeidelSmith.StripIndex.isFredholm_index_of_isTamedField`: the index of a tamed field.
* `SeidelSmith.StripIndex.HasEndFrame`: the coefficients at an end.
* `SeidelSmith.StripIndex.isFredholm_index_of_gauge`: the index in a gauge.
-/

open Set Filter MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith.StripIndex

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The index of a tamed field.** The operator of a tamed field with a term of order zero that
tends to `i φm` and `i φp` at the ends is Fredholm of index `∑ ⌊φp / π⌋ - ∑ ⌊φm / π⌋`. -/
theorem isFredholm_index_of_isTamedField (hp : 2 < p) (hp' : p ≠ ⊤) {φm φp : Fin d → ℝ}
    {A S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : IsTamedField φm φp A Km Kp) (hφm : IsGeneric φm) (hφp : IsGeneric φp)
    (hS : ContDiffOn ℝ ∞ S strip) (hSm : EndLimit S (fun _ => diagI φm) (-1))
    (hSp : EndLimit S (fun _ => diagI φp) 1) :
    (TR.linOperator A S : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator A S : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).toLinearMap.index =
        ∑ k, ⌊φp k / Real.pi⌋ - ∑ k, ⌊φm k / Real.pi⌋ := by
  set Φ : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => Scaling.scaleToI a.1 a.2
  have hΦK : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, K s) :=
    fun hK τ hτ s hs => by
      obtain ⟨β, hβ, -⟩ := hK.tamed hs
      exact Scaling.contDiffAt_scaleToI (hβ.isUnit hτ).1 (hβ.isUnit hτ).2
  obtain ⟨hs, hlim, hdlim⟩ := contDiffOn_hasEndLimits_comp (Φ := Φ) h.contDiffOn h.right h.left
    (fun τ hτ q hq => h.contDiffAt_scaleToI hτ hq) (hΦK h.tamed_right) (hΦK h.tamed_left)
  have hfamily : ∀ {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
        IsTamedBy β (B (s, t)) ∧ (s = 0 ∨ s = 1 → IsIsotropicReal β)) →
      Gauge.IsTamedFamily fun q : ℝ × ℝ × ℝ => Φ (q.1, B q.2) := fun {B} hB => by
    refine ⟨fun τ hτ s hs t v => ?_, fun s hs t v => ?_, fun τ hτ s hs t => ?_⟩
    · obtain ⟨β, hβ, -⟩ := hB s hs t
      exact DFunLike.congr_fun (hβ.scale hτ).sq v
    · show Scaling.scaleToI 0 (B (s, t)) v = _
      rw [Scaling.scaleToI_zero]
      rfl
    · obtain ⟨β, hβ, he⟩ := hB s hs t
      exact ⟨β, fun v hv => ⟨hβ.form.pos v hv, (hβ.scale hτ).pos v hv⟩, he⟩
  have hKs : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ContDiffOn ℝ ∞ K (Icc 0 1) → ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ (q.1, K q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun {K φ} hK hKc q hq => by
    have h1 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => (a.1, K a.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
      contDiffWithinAt_fst.prodMk ((hKc q.2.1 hq.2.1).comp (f := fun a : ℝ × ℝ × ℝ => a.2.1) q
        (contDiff_fst.comp contDiff_snd).contDiffWithinAt fun a ha => ha.2.1)
    exact ContDiffAt.comp_contDiffWithinAt (g := Φ) q (hΦK hK q.1 hq.1 q.2.1 hq.2.1) h1
  have htame : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ∀ τ ∈ Icc (0 : ℝ) 1, TR.IsTurnedTame φ (fun a => Φ (a.1, K a.2)) τ := fun {K φ} hK τ hτ => by
    obtain ⟨β, hβ, h0, h1⟩ := hK.scale hτ
    refine ⟨β, (hβ 0 (left_mem_Icc.2 zero_le_one)).form.skew,
      fun v w hv hw => ⟨h0 v w hv hw, h1 v w hv hw⟩, fun s hs v hv => ?_⟩
    exact (hβ s hs).pos v hv
  obtain ⟨-, hSlim, -⟩ := contDiffOn_hasEndLimits_comp
    (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.2) hS hSp hSm
    (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => contDiffAt_snd)
  have hF := TR.isFredholm_index_linOperator_of_tamedFamily (p := p) (A := S) hp hp'
    (J := fun q => Φ (q.1, A q.2)) (Jp := fun a => Φ (a.1, Kp a.2))
    (Jm := fun a => Φ (a.1, Km a.2)) (hfamily fun s hs t => h.tamed (s, t) ⟨hs, mem_univ _⟩) hs
    (hfamily (B := fun a => Kp a.1) fun s hs _ => h.tamed_right.tamed hs)
    (hKs h.tamed_right h.contDiffOn_limits.2)
    (hfamily (B := fun a => Km a.1) fun s hs _ => h.tamed_left.tamed hs)
    (hKs h.tamed_left h.contDiffOn_limits.1) hlim hdlim hφp hφm hSlim (htame h.tamed_right)
    (htame h.tamed_left)
  rwa [TR.linOperator_congr_strip (K' := A) fun q hq => ?_] at hF
  obtain ⟨β, hβ, -⟩ := h.tamed q hq
  exact Scaling.scaleToI_one hβ.sq (hβ.isUnit hq.1).1

/-- The coefficients of a Cauchy-Riemann operator at the end `σ`: in the frame `l` the reference
structure `K` tends to `i`, the leading coefficient `A` to the structures `j`, and the term of
order zero `P` to that of the equation linearised at a constant map. -/
structure HasEndFrame (K A P : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (l j : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (σ : ℤˣ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ l (Icc 0 1)
  isUnit : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (l s)
  reference : EndLimit K (fun s => Ring.inverse (l s) * Gauge.mulI d * l s) σ
  lead : EndLimit A (fun s => Ring.inverse (l s) * j s * l s) σ
  potential : EndLimit P (fun s => Ring.inverse (l s) * derivWithin l (Icc 0 1) s) σ

/-- The term of order zero of the operator read in the gauge `G`. -/
def potentialInGauge (A P G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (q : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  Ring.inverse (G q) * (fderivWithin ℝ G strip q (1, 0) +
    A q * fderivWithin ℝ G strip q (0, 1) + P q * G q)

section Ends

variable {K A P G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {l j : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {θ : Fin d → ℝ}

/-- In a gauge that tends to a rotated basis the term of order zero tends to `i θ`. -/
theorem HasEndFrame.endLimit_potential (h : HasEndFrame K A P l j σ) (hB : IsUnit B)
    (hG : EndLimit G (fun s => Ring.inverse (l s) * B * TR.endRotation θ s) σ) :
    EndLimit (potentialInGauge A P G) (fun _ => diagI θ) σ := by
  set G' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun s =>
    Ring.inverse (l s) * B * TR.endRotation θ s with hG'
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (G' s) := fun s hs =>
    ((h.isUnit s hs).ringInverse.mul hB).mul (isUnit_endRotation θ s)
  have hS := (hG.inverse hGu).mul (((hG.fderivWithin_apply (1, 0)).add
    (h.lead.mul (hG.fderivWithin_apply (0, 1)))).add (h.potential.mul hG))
  refine (hS.congr (T₀ := 0) fun p _ _ => rfl).congr_limit fun s hs => ?_
  have hGd : DifferentiableWithinAt ℝ G' (Icc 0 1) s :=
    (hG.contDiffOn_limit s hs).differentiableWithinAt (by simp)
  have hlG : ∀ u ∈ Icc (0 : ℝ) 1, l u * G' u = B * TR.endRotation θ u := fun u hu => by
    simp only [hG', ← mul_assoc, Ring.mul_inverse_cancel _ (h.isUnit u hu), one_mul]
  have hprod : derivWithin (fun u => l u * G' u) (Icc 0 1) s =
      derivWithin l (Icc 0 1) s * G' s + l s * derivWithin G' (Icc 0 1) s :=
    derivWithin_fun_mul ((h.contDiffOn s hs).differentiableWithinAt (by simp)) hGd
  have heq : derivWithin (fun u => l u * G' u) (Icc 0 1) s =
      B * (diagI θ * TR.endRotation θ s) := by
    rw [derivWithin_congr (f := fun u => B * TR.endRotation θ u) hlG (hlG s hs),
      derivWithin_const_mul _
      (((TR.contDiff_endRotation θ (n := 1)).differentiable (by simp) s).differentiableWithinAt),
      derivWithin_endRotation θ hs]
  beta_reduce
  rw [show ((1 : ℝ), (0 : ℝ)).1 • derivWithin G' (Icc 0 1) s = derivWithin G' (Icc 0 1) s from
      one_smul ℝ _, show ((0 : ℝ), (1 : ℝ)).1 • derivWithin G' (Icc 0 1) s = 0 by simp only; module,
    mul_zero, add_zero]
  have hsum : derivWithin G' (Icc 0 1) s + Ring.inverse (l s) * derivWithin l (Icc 0 1) s * G' s =
      Ring.inverse (l s) * (B * (diagI θ * TR.endRotation θ s)) := by
    rw [← heq, hprod, mul_add, ← mul_assoc (Ring.inverse (l s)) (l s),
      Ring.inverse_mul_cancel _ (h.isUnit s hs), one_mul, mul_assoc, add_comm]
  rw [hsum]
  have hcomm : diagI θ * TR.endRotation θ s = TR.endRotation θ s * diagI θ := by
    refine ContinuousLinearMap.ext fun v => funext fun j => ?_
    simp [diagI, CR.diagTerm_apply]
    ring
  rw [hcomm, ← mul_assoc B, ← hlG s hs, mul_assoc (l s),
    ← mul_assoc (Ring.inverse (l s)) (l s), Ring.inverse_mul_cancel _ (h.isUnit s hs), one_mul]
  exact (Ring.inverse_mul_cancel_left _ _ (hGu s hs)).symm

/-- In a gauge that tends to a rotated basis the leading coefficient tends to the structures of
the end read in it. -/
theorem HasEndFrame.endLimit_lead (h : HasEndFrame K A P l j σ) (hB : IsUnit B)
    (hG : EndLimit G (fun s => Ring.inverse (l s) * B * TR.endRotation θ s) σ) :
    EndLimit (fun q => Ring.inverse (G q) * A q * G q)
      (fun s => Ring.inverse (B * TR.endRotation θ s) * j s * (B * TR.endRotation θ s)) σ := by
  have hGu : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (Ring.inverse (l s) * B * TR.endRotation θ s) :=
    fun s hs => ((h.isUnit s hs).ringInverse.mul hB).mul (isUnit_endRotation θ s)
  refine (((hG.inverse hGu).mul h.lead).mul hG).congr_limit fun s hs => ?_
  have hl := h.isUnit s hs
  have hBr : IsUnit (B * TR.endRotation θ s) := hB.mul (isUnit_endRotation θ s)
  beta_reduce
  rw [mul_assoc (Ring.inverse (l s)) B, Ring.inverse_mul (Or.inl hl.ringInverse),
    Ring.inverse_inverse hl]
  calc Ring.inverse (B * TR.endRotation θ s) * j s * (B * TR.endRotation θ s)
      = Ring.inverse (B * TR.endRotation θ s) * (l s * Ring.inverse (l s)) * j s *
          (l s * Ring.inverse (l s)) * (B * TR.endRotation θ s) := by
        rw [Ring.mul_inverse_cancel _ hl, mul_one, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- At an end where one form tames the structures and vanishes on both boundary conditions, the
structures read in the rotated basis are a tamed end. -/
theorem isTamedEnd_of_form (hB : IsUnit B) (hBI : Commute B (Gauge.mulI d))
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : ∀ s ∈ Icc (0 : ℝ) 1, IsTamedBy β (j s))
    (h0 : ∀ v ∈ realVectors d, ∀ w ∈ realVectors d, β (B v) (B w) = 0)
    (h1 : ∀ v ∈ realVectors d, ∀ w ∈ realVectors d,
      β (B (TR.endRotation θ 1 v)) (B (TR.endRotation θ 1 w)) = 0) :
    IsTamedEnd θ fun s =>
      Ring.inverse (B * TR.endRotation θ s) * j s * (B * TR.endRotation θ s) := by
  refine ⟨β.bilinearComp B B, fun s hs => ?_, fun v w hv hw => h0 v hv w hw,
    fun v w hv hw => h1 v hv w hw⟩
  have h := (hβ s hs).conj hB fun v => DFunLike.congr_fun hBI.eq v
  have e : ∀ a : ℝ, TR.endRotation θ a * TR.endRotation θ (-a) = 1 := fun a =>
    ContinuousLinearMap.ext fun v => by simpa using TR.endRotation_neg_apply θ (-a) v
  have h' : TR.endRotation θ s *
      (Ring.inverse (B * TR.endRotation θ s) * j s * (B * TR.endRotation θ s)) *
        TR.endRotation θ (-s) = Ring.inverse B * j s * B := by
    rw [Ring.inverse_mul (Or.inl hB), inverse_endRotation]
    calc _ = TR.endRotation θ s * TR.endRotation θ (-s) * (Ring.inverse B * j s * B) *
          (TR.endRotation θ s * TR.endRotation θ (-s)) := by noncomm_ring
      _ = _ := by rw [e, one_mul, mul_one]
  rw [h']
  exact h

end Ends

/-- **The index in a gauge.** If in a gauge `G`, real on the edges, the leading coefficient is a
tamed field and the term of order zero tends to `i φm`, `i φp`, the operator is Fredholm of index
`∑ ⌊φp / π⌋ - ∑ ⌊φm / π⌋`. -/
theorem isFredholm_index_of_gauge (hp : 2 < p) (hp' : p ≠ ⊤) {φm φp : Fin d → ℝ}
    {A P G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {am ap gm gp Km Kp Pm Pp :
      ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContDiffOn ℝ ∞ A strip) (hAm : EndLimit A am (-1)) (hAp : EndLimit A ap 1)
    (hP : ContDiffOn ℝ ∞ P strip) (hPm : EndLimit P Pm (-1)) (hPp : EndLimit P Pp 1)
    (hG : ContDiffOn ℝ ∞ G strip) (hGu : ∀ q ∈ strip, IsUnit (G q))
    (hGm : EndLimit G gm (-1)) (hGp : EndLimit G gp 1)
    (hgm : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (gm s)) (hgp : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (gp s))
    (hedge : ∀ q ∈ strip, q.1 = 0 ∨ q.1 = 1 → ∀ v, G q v ∈ realVectors d ↔ v ∈ realVectors d)
    (hfield : IsTamedField φm φp (fun q => Ring.inverse (G q) * A q * G q) Km Kp)
    (hφm : IsGeneric φm) (hφp : IsGeneric φp)
    (hSm : EndLimit (potentialInGauge A P G) (fun _ => diagI φm) (-1))
    (hSp : EndLimit (potentialInGauge A P G) (fun _ => diagI φp) 1) :
    (TR.linOperator A P : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm ∧
      (TR.linOperator A P : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p stripVolume).toLinearMap.index =
        ∑ k, ⌊φp k / Real.pi⌋ - ∑ k, ⌊φm k / Real.pi⌋ := by
  have hG' : ContDiffOn ℝ ∞ (fun q => Ring.inverse (G q)) strip := contDiffOn_inverse hG hGu
  have hbound : ∀ {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      HasBoundedDeriv H strip → ∃ C, ∀ q ∈ strip,
        ‖H q‖ ≤ C ∧ ‖fderivWithin ℝ H strip q‖ ≤ C := fun {H} hH => by
    obtain ⟨C₀, h₀⟩ := hH.2 0
    obtain ⟨C₁, h₁⟩ := hH.2 1
    refine ⟨max C₀ C₁, fun q hq => ⟨?_, ?_⟩⟩
    · have := h₀ q hq
      rw [norm_iteratedFDerivWithin_zero] at this
      exact this.trans (le_max_left _ _)
    · have := h₁ q hq
      rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_strip q hq)] at this
      exact this.trans (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbound (hasBoundedDeriv_of_endLimits hG hGp hGm)
  obtain ⟨C', hC'⟩ := hbound (hasBoundedDeriv_of_endLimits hG' (hGp.inverse hgp) (hGm.inverse hgm))
  obtain ⟨CA, hCA⟩ := hbound (hasBoundedDeriv_of_endLimits hA hAp hAm)
  obtain ⟨CP, hCP⟩ := hbound (hasBoundedDeriv_of_endLimits hP hPp hPm)
  obtain ⟨CL, hCL⟩ := hbound (hasBoundedDeriv_of_endLimits hfield.contDiffOn hfield.right
    hfield.left)
  have hstrip : ∀ {a : ℝ}, a = 0 ∨ a = 1 → ∀ t : ℝ, (a, t) ∈ strip := fun ha t =>
    ⟨by rcases ha with rfl | rfl <;> simp, mem_univ _⟩
  obtain ⟨e, e', S, hSc, -, hSeq, hconj⟩ := TR.exists_structureGaugeEquiv (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d)
    (F₀' := fun _ => CR.realSubspace d) (F₁' := fun _ => CR.realSubspace d)
    (J := A) (J' := fun q => Ring.inverse (G q) * A q * G q) (A := P) hG hG'
    (fun q hq v => ⟨DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hGu q hq)) v,
      DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hGu q hq)) v⟩)
    (fun q hq v => DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hGu q hq))
      (A q (G q v))) (C := max C C')
    (fun q hq => ⟨(hC q hq).1.trans (le_max_left _ _), (hC q hq).2.trans (le_max_left _ _)⟩)
    (fun q hq => ⟨(hC' q hq).1.trans (le_max_right _ _), (hC' q hq).2.trans (le_max_right _ _)⟩)
    (fun t v => hedge _ (hstrip (Or.inl rfl) t) (Or.inl rfl) v)
    (fun t v => hedge _ (hstrip (Or.inr rfl) t) (Or.inr rfl) v)
    hA.continuousOn hfield.contDiffOn.continuousOn hP.continuousOn
    ⟨max CA (max CL CP), fun q hq => ⟨(hCA q hq).1.trans (le_max_left _ _),
      (hCL q hq).1.trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hCP q hq).1.trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  have hSS : S = potentialInGauge A P G := funext fun q => hSeq q
  have hd := hG.fderivWithin uniqueDiffOn_strip (m := ∞) le_rfl
  have hSs : ContDiffOn ℝ ∞ (potentialInGauge A P G) strip :=
    hG'.mul (((hd.clm_apply contDiffOn_const).add (hA.mul (hd.clm_apply contDiffOn_const))).add
      (hP.mul hG))
  rw [hSS] at hconj
  obtain ⟨hF, hi⟩ := isFredholm_index_of_isTamedField hp hp' hfield hφm hφp hSs hSm hSp
  rw [show (TR.linOperator A P : TR.StripSections d p →L[ℝ]
      Lp (Fin d → ℂ) p stripVolume) = e'.toContinuousLinearMap.comp
        ((TR.linOperator (fun q => Ring.inverse (G q) * A q * G q) (potentialInGauge A P G)).comp
          e.symm.toContinuousLinearMap) from
    ContinuousLinearMap.ext fun η => by simpa using hconj (e.symm η)]
  obtain ⟨h1, h2⟩ := isFredholm_equiv_comp hF e.symm e'
  exact ⟨h1, h2.trans hi⟩

end SeidelSmith.StripIndex

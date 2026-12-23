/-
Configurations of two lines over the cores of the solid tori.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.LineForm

/-!
# Configurations over the cores

In the parameters `(t, w)` of a solid torus a form that is a configuration near the cusp, brought
to the trivial bundle by a frame of the same lines, is a smooth form up to the core.

## Main results

* `Gauge.SeifertFlow.gaugeForm_comp`: moved forms pull back to moved forms.
* `Gauge.SeifertFlow.IsPantsFrame.exists_torusForm`: the extension.
-/

open Set Metric Manifold3.SeifertBlocks
open scoped ContDiff Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace Gauge.SeifertFlow

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A moved form pulls back to the moved pulled back form. -/
theorem gaugeForm_comp {g : V → Matrix (Fin 2) (Fin 2) ℂ} {f : W → V} {p : W}
    (hg : DifferentiableAt ℝ g (f p)) (hf : DifferentiableAt ℝ f p)
    (D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) :
    gaugeForm (g ∘ f) (fun q => (D (f q)).comp (fderiv ℝ f q)) p =
      (gaugeForm g D (f p)).comp (fderiv ℝ f p) := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gaugeForm_apply, fderiv_comp p hg hf, ContinuousLinearMap.comp_apply,
    Function.comp_apply]

/-- A moved form depends on the frame near the point and on the form at the point. -/
theorem gaugeForm_congr {g g' : V → Matrix (Fin 2) (Fin 2) ℂ}
    {D D' : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hg : g =ᶠ[𝓝 p] g')
    (hD : D p = D' p) : gaugeForm g D p = gaugeForm g' D' p := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [gaugeForm_apply, hg.fderiv_eq, hg.eq_of_nhds, hD]

/-- A smooth frame moves a smooth form to a smooth form. -/
theorem contDiffOn_gaugeForm {g : V → Matrix (Fin 2) (Fin 2) ℂ}
    {D : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {s : Set V} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) (hD : ContDiffOn ℝ ∞ D s) : ContDiffOn ℝ ∞ (gaugeForm g D) s := by
  have hR := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip.contDiff (n := ∞)
  have hL := (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).contDiff (n := ∞)
  have hS :=
    (starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ).contDiff (n := ∞)
  have hflip := hR.comp_contDiffOn (hS.comp_contDiffOn hg)
  have hleft := hL.comp_contDiffOn hg
  have hfd := hg.fderiv_of_isOpen (m := ∞) hs le_rfl
  exact (((hflip.clm_comp hleft).clm_comp hD).sub (hflip.clm_comp hfd)).congr fun _ _ => rfl

/-- The passage from `(t, u + θ I)` to `(t, exp (u + θ I))`. -/
def torusPoint (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, Complex.exp p.2)

/-- The derivative of the passage to the solid torus. -/
theorem hasFDerivAt_torusPoint (p : ℝ × ℂ) :
    HasFDerivAt torusPoint ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (Complex.exp p.2 • ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
  hasFDerivAt_fst.prodMk hasFDerivAt_snd.cexp

/-- The absolute value of a point of the solid torus. -/
theorem norm_torusPoint (p : ℝ × ℂ) : ‖(torusPoint p).2‖ = Real.exp p.2.re :=
  Complex.norm_exp _

/-- Every point off the core comes from the parameters. -/
theorem exists_torusPoint_eq {q : ℝ × ℂ} (h : q.2 ≠ 0) : ∃ p, torusPoint p = q :=
  ⟨(q.1, Complex.log q.2), by simp [torusPoint, Complex.exp_log h]⟩

variable {α β a b : Fin 3 → ℤ} {n : Fin 3 → Fin 2 → ℤ} {c : Fin 2 → ℝ}
  {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

/-- **Extension over the core.** A form that is a configuration of the lines `n` near the `i`-th
cusp, moved by a frame of these lines, extends over the core of the solid torus to a smooth form
with skew-Hermitian values. -/
theorem IsPantsFrame.exists_torusForm (h : IsPantsFrame α β a b n g) (hβ : ∀ i, 1 ≤ β i)
    (i : Fin 3) {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (hs : 0 < s)
    (hD : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → cuspRadius i p.2 < s →
      D p = lineForm α β n c p) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∃ B : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ,
      ContDiffOn ℝ ∞ B (univ ×ˢ ball 0 r) ∧
      (∀ q ∈ (univ : Set ℝ) ×ˢ ball (0 : ℂ) r, ∀ v, star (B q v) = -B q v) ∧
      ∀ p : ℝ × ℂ, Real.exp p.2.re < r →
        (gaugeForm g D (torusToChart α β a b i p)).comp (fderiv ℝ (torusToChart α β a b i) p) =
          (B (torusPoint p)).comp (fderiv ℝ torusPoint p) := by
  obtain ⟨r₀, hr₀, hr₀1, K, hK, hgK⟩ := h.nearCusp i
  obtain ⟨r, hr, hrr₀, hrhalf, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ r₀ ∧ r ≤ 1 / 2 ∧ r ≤ s :=
    ⟨min (min r₀ (1 / 2)) s, by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  set ℓ : Fin 2 → ℝ := fun j => (c j * (a i * β i - α i * b i) - n i j * b i) / β i
  set T : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun _ =>
    imagDiag.comp ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight ℓ)
  set U : Set (ℝ × ℂ) := univ ×ˢ ball (0 : ℂ) r
  have hU : IsOpen U := isOpen_univ.prod isOpen_ball
  have hKU : ContDiffOn ℝ ∞ K U := hK.mono (prod_mono le_rfl (ball_subset_ball hrr₀))
  have hB : ContDiffOn ℝ ∞ (gaugeForm K T) U := contDiffOn_gaugeForm hU hKU contDiffOn_const
  have hdK : ∀ q ∈ U, DifferentiableAt ℝ K q := fun q hq =>
    (hKU.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hmemU : ∀ p : ℝ × ℂ, Real.exp p.2.re < r → torusPoint p ∈ U := fun p hp =>
    ⟨mem_univ _, mem_ball_zero_iff.2 (by rw [norm_torusPoint]; exact hp)⟩
  set x : ℝ × ℂ → Fin 2 → ℝ := fun p j => -(n i j : ℝ) * p.2.im
  have hx : ∀ p, HasFDerivAt x
      ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
        fun j => -(n i j : ℝ)) p := fun p => by
    refine ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
      fun j => -(n i j : ℝ)).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun q => ?_)
    funext j
    simp [x, mul_comm]
  -- the frame in the parameters
  have hframe : ∀ p : ℝ × ℂ, Real.exp p.2.re < r →
      g ∘ torusToChart α β a b i =ᶠ[𝓝 p] fun q => K (torusPoint q) * phase (x q) := fun p hp => by
    have hev : ∀ᶠ q : ℝ × ℂ in 𝓝 p, Real.exp q.2.re < r :=
      (show Continuous fun q : ℝ × ℂ => Real.exp q.2.re by fun_prop).continuousAt.eventually_lt
        continuousAt_const hp
    filter_upwards [hev] with q hq
    have := hgK q.1 q.2.re q.2.im (hq.trans_le hrr₀)
    rwa [Complex.re_add_im] at this
  have hchart : ∀ p : ℝ × ℂ, Real.exp p.2.re < r →
      (torusToChart α β a b i p).2 ∈ ({0, 1} : Set ℂ)ᶜ ∧
        cuspRadius i (torusToChart α β a b i p).2 < r := fun p hp => by
    have hn := norm_torusCusp_lt hβ b i p.1 p.2.im (hrr₀.trans hr₀1) hp
    refine ⟨?_, by rw [torusToChart, cuspRadius_cusp]; exact hn⟩
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact cusp_ne (Complex.exp_ne_zero _) (lt_of_lt_of_le hn (hrr₀.trans hr₀1)) i
  have hgU : ∀ p : ℝ × ℂ, Real.exp p.2.re < r →
      DifferentiableAt ℝ g (torusToChart α β a b i p) := fun p hp =>
    (h.contDiffOn.contDiffAt ((isOpen_univ.prod
      (((finite_singleton _).insert _).isClosed.isOpen_compl)).mem_nhds
        ⟨mem_univ _, (hchart p hp).1⟩)).differentiableAt (by simp)
  refine ⟨r, hr, hrr₀.trans hr₀1, gaugeForm K T, hB, ?_, fun p hp => ?_⟩
  · -- skew values, by continuity to the core
    have hoff : ∀ q ∈ U, q.2 ≠ 0 → K q * star (K q) = 1 := fun q hq h0 => by
      obtain ⟨p, rfl⟩ := exists_torusPoint_eq h0
      have hp : Real.exp p.2.re < r := norm_torusPoint p ▸ mem_ball_zero_iff.1 hq.2
      have h1 := (hframe p hp).eq_of_nhds
      simp only [Function.comp_apply] at h1
      have hu : g (torusToChart α β a b i p) * star (g (torusToChart α β a b i p)) = 1 :=
        Matrix.mem_unitaryGroup_iff.1
          (h.mem_unitaryGroup (torusToChart α β a b i p).1 _ (hchart p hp).1)
      rwa [h1, star_mul, mul_assoc, ← mul_assoc (phase (x p)),
        Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup _), one_mul] at hu
    have hall : ∀ q ∈ U, K q * star (K q) = 1 := fun q hq => by
      by_cases h0 : q.2 = 0
      · have hc : ContinuousAt (fun w => K (q.1, w) * star (K (q.1, w))) 0 := by
          have hc1 : ContinuousAt (fun w : ℂ => K (q.1, w)) 0 := by
            refine ContinuousAt.comp (g := K) (f := fun w : ℂ => (q.1, w))
              ((hKU.contDiffAt (hU.mem_nhds ?_)).continuousAt) (by fun_prop)
            exact ⟨mem_univ _, mem_ball_self hr⟩
          exact hc1.mul hc1.star
        have hlim : Filter.Tendsto (fun w => K (q.1, w) * star (K (q.1, w))) (𝓝[≠] 0) (𝓝 1) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [inter_mem_nhdsWithin _ (ball_mem_nhds (0 : ℂ) hr)] with w hw
          exact (hoff (q.1, w) ⟨mem_univ _, hw.2⟩ hw.1).symm
        have := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlim
        rwa [show q = (q.1, 0) from Prod.ext rfl h0]
      · exact hoff q hq h0
    intro q hq v
    refine star_gaugeForm (hdK q hq) ?_ v ?_
    · filter_upwards [hU.mem_nhds hq] with q' hq' using hall q' hq'
    · simp [T, star_imagDiag]
  · -- the agreement off the core
    have hfd : fderiv ℝ torusPoint p = _ := (hasFDerivAt_torusPoint p).fderiv
    have hKp : DifferentiableAt ℝ K (torusPoint p) := hdK _ (hmemU p hp)
    have hD' : D (torusToChart α β a b i p) = lineForm α β n c (torusToChart α β a b i p) :=
      hD _ (hchart p hp).1 ((hchart p hp).2.trans_le hrs)
    rw [← gaugeForm_comp (hgU p hp) (hasFDerivAt_torusToChart i p).differentiableAt D,
      gaugeForm_congr (hframe p hp) (D' := fun q => (D (torusToChart α β a b i q)).comp
        (fderiv ℝ (torusToChart α β a b i) q)) rfl,
      gaugeForm_mul (g := fun q => K (torusPoint q)) (h := fun q => phase (x q))
        (hKp.comp p (hasFDerivAt_torusPoint p).differentiableAt)
        (((hasFDerivAt_phase _).comp p (hx p)).differentiableAt) _
        (Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup _)),
      gaugeForm_congr (g := fun q => K (torusPoint q)) (g' := K ∘ torusPoint)
        (.of_forall fun _ => rfl)
        (D' := fun q => (T (torusPoint q)).comp (fderiv ℝ torusPoint q)) ?_,
      gaugeForm_comp hKp (hasFDerivAt_torusPoint p).differentiableAt T]
    rw [gaugeForm_phase (hx p).differentiableAt
      (by simp only [hD']; exact lineForm_torusToChart hβ i (hp.le.trans hrhalf)), (hx p).fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [T, hfd, ContinuousLinearMap.comp_apply, _root_.sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst']
    congr 1
    funext j
    simp [ℓ]

end Gauge.SeifertFlow

end

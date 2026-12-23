/-
The terms and limits of linear equations that are attached to an end of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.CylinderFunctions
import Canon.Lemmas.FloerApplications.Taubes.Systems.PeriodicTerms

/-!
# Terms of equations that are attached to an end

A linear equation on the cylinder is attached to an end of a punctured surface, far out.  The term
of the new equation is bounded and continuous again, and it has limits at the ends.

## Main results

* `FarFloer.Taubes.SurfaceSystem.eventually_isBoundedTerm_attach`: the term.
* `FarFloer.Taubes.SurfaceSystem.eventually_hasEndLoops_attach`: its limits.
-/

universe u

open Complex EmbeddedContact Filter Function Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- Continuous periodic functions are continuous on the cylinder. -/
theorem continuous_onCylinder {W : Type*} [TopologicalSpace W] {f : ℝ × ℝ → W}
    (hf : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) : Continuous (onCylinder f) := by
  have h1 : Topology.IsQuotientMap circularPoint :=
    isLocalDiffeomorph_circularPoint.isOpenMap.isQuotientMap
      isLocalDiffeomorph_circularPoint.contMDiff.continuous circularPoint_surjective
  have h2 : onCylinder f ∘ circularPoint = fun ζ : ℂ => f (ζ.re, ζ.im) :=
    funext fun ζ => onCylinder_exp hp _ _
  rw [h1.continuous_iff, h2]
  fun_prop

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {p : v.Domain}

/-- Continuous periodic functions of the coordinate of an end are continuous. -/
theorem continuousAt_comp_endCoordinate [IsManifold 𝓘(ℂ) ω v.Domain] {W : Type*}
    [TopologicalSpace W] {f : ℝ × ℝ → W} (hf : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t))
    (s : ℤˣ) {z : v.Domain} (hz : z ∈ (chartAt ℂ p).source) (hzp : z ≠ p) :
    ContinuousAt (fun z => f ((endCoordinate v p s z).re, (endCoordinate v p s z).im)) z := by
  have h1 : ContinuousAt (fun z => Circle.exp (2 * Real.pi * (endCoordinate v p s z).im)) z := by
    refine Topology.IsInducing.subtypeVal.continuousAt_iff.2 ?_
    refine (contMDiffAt_comp_endCoordinate (G := fun ζ => exp (2 * Real.pi * ζ.im * I)) ?_
      (fun ζ => ?_) s hz hzp).continuousAt.congr (.of_forall fun z => ?_)
    · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp imCLM.contDiff)).mul contDiff_const).cexp
    · have h1 : 2 * Real.pi * (ζ + I).im * I = 2 * Real.pi * ζ.im * I + 2 * Real.pi * I := by
        push_cast [add_im, I_im]
        ring
      rw [h1, exp_periodic]
    · refine Eq.trans ?_ (Circle.coe_exp _).symm
      push_cast
      rfl
  refine ((continuous_onCylinder hf hp).continuousAt.comp
    ((contMDiffAt_re_endCoordinate s hz hzp).continuousAt.prodMk h1)).congr (.of_forall fun z => ?_)
  exact onCylinder_exp hp _ _

/-- Functions on an end that vanish near its boundary are continuous. -/
private theorem exists_continuousOn_indicator [CompactSpace v.Domain] [T2Space v.Domain]
    {W : Type*} [TopologicalSpace W] [Zero W] (p : v.Domain) (s : ℤˣ) : ∃ a : ℝ,
    ∀ F : v.Domain → W, (∀ z ∈ (chartAt ℂ p).source, z ≠ p → ContinuousAt F z) →
      (∀ z ∈ (chartAt ℂ p).source, s * (endCoordinate v p s z).re ≤ a → F z = 0) →
        ContinuousOn (indicator (chartAt ℂ p).source F) {p}ᶜ := by
  obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))
  obtain ⟨a, ha⟩ := exists_forall_mem_source s (nhdsWithin_le_nhds hK)
  refine ⟨a, fun F hF h0 z hz => ContinuousAt.continuousWithinAt ?_⟩
  by_cases hzK : z ∈ K
  · refine (hF z (hKs hzK) hz).congr ?_
    filter_upwards [(chartAt ℂ p).open_source.mem_nhds (hKs hzK)] with y hy
    exact (indicator_of_mem hy F).symm
  · refine (continuousAt_const (y := 0)).congr ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hzK] with y hy
    refine (indicator_apply_eq_zero.2 fun h => h0 y h ?_).symm
    by_contra! h1
    exact hy (ha y h h1)

namespace CylinderSystem

variable {ℓ : CylinderSystem}

theorem IsRegular.exists_norm_le (hℓ : ℓ.IsRegular) : ∃ C, ∀ p, ‖ℓ.term p‖ ≤ C := by
  obtain ⟨R, hR⟩ := hℓ.exists_eq
  have h1 (s t : ℝ) (h : R ≤ s) : ℓ.term (s, t) = ℓ.limit 1 t := hR 1 s t (by simpa)
  have h2 (s t : ℝ) (h : s ≤ -R) : ℓ.term (s, t) = ℓ.limit (-1) t :=
    hR (-1) s t (by simpa using le_neg_of_le_neg h)
  exact exists_forall_norm_le_of_ends hℓ.continuous hℓ.periodic
    (fun s t h => (h1 s t h).trans (h1 R t le_rfl).symm)
      fun s t h => (h2 s t h).trans (h2 (-R) t le_rfl).symm

/-- The difference of a term to its limit at one end of the cylinder, turned. -/
private theorem IsRegular.exists_attached (hℓ : ℓ.IsRegular) (s : ℤˣ) (k : ℤ) :
    ∃ C R : ℝ, ∀ x : ℝ, ∃ f : ℝ × ℝ → ℂ × ℂ × ℂ →L[ℝ] ℂ,
      Continuous f ∧ (∀ s t, f (s, t + 1) = f (s, t)) ∧ (∀ p, ‖f p‖ ≤ C) ∧
        (∀ q t, s * q ≤ x - R → f (q, t) = 0) ∧
        ∀ q t, f (q, t) = (conj (exp (2 * Real.pi * k * t * I)) • (ℓ.limit (-s) t -
          ℓ.term (q - (s : ℤ) * x, t))).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
  obtain ⟨R, hR⟩ := hℓ.exists_eq
  obtain ⟨C, hC⟩ := hℓ.exists_norm_le
  have h0 (q t : ℝ) (h : s * q ≤ -R) : ℓ.term (q, t) = ℓ.limit (-s) t := by
    refine hR _ _ _ ?_
    rw [Units.val_neg, Int.cast_neg, neg_mul]
    exact le_neg_of_le_neg h
  have hs : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self s
  have h1 : Continuous fun p : ℝ × ℝ => ℓ.limit (-s) p.2 - ℓ.term p :=
    ((hℓ.isSymmetricLoop (-s)).contDiff.continuous.comp continuous_snd).sub hℓ.continuous
  have h2 : Continuous fun p : ℝ × ℝ => conj (exp (2 * Real.pi * k * p.2 * I)) :=
    continuous_conj.comp (by fun_prop)
  let g (p : ℝ × ℝ) : ℂ × ℂ × ℂ →L[ℝ] ℂ := (conj (exp (2 * Real.pi * k * p.2 * I)) •
    (ℓ.limit (-s) p.2 - ℓ.term p)).comp (.fst ℝ ℂ (ℂ × ℂ))
  have hg : Continuous g := (h2.smul h1).clm_comp continuous_const
  refine ⟨C + C, R, fun x => ⟨fun p => g (p.1 - (s : ℤ) * x, p.2), hg.comp (by fun_prop),
    fun q t => ?_, fun p => ?_, fun q t h => ?_, fun q t => rfl⟩⟩
  · have h3 : 2 * Real.pi * k * (t + 1 : ℝ) * I = 2 * Real.pi * k * t * I +
        k * (2 * Real.pi * I) := by
      push_cast
      ring
    simp only [g]
    rw [(hℓ.isSymmetricLoop (-s)).periodic, hℓ.periodic, h3, exp_add, exp_int_mul_two_pi_mul_I,
      mul_one]
  · have h3 : ‖ℓ.limit (-s) p.2‖ ≤ C := by
      rw [← h0 ((s : ℤ) * -R) p.2 (by rw [← mul_assoc, hs, one_mul])]
      exact hC _
    have h4 : ‖conj (exp (2 * Real.pi * k * p.2 * I))‖ = 1 := by
      rw [RCLike.norm_conj, norm_exp]
      simp
    have h5 := (conj (exp (2 * Real.pi * k * p.2 * I)) • (ℓ.limit (-s) p.2 - ℓ.term
      (p.1 - (s : ℤ) * x, p.2))).opNorm_comp_le (.fst ℝ ℂ (ℂ × ℂ))
    rw [norm_smul, h4, one_mul] at h5
    refine (h5.trans (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le ℝ ℂ (ℂ × ℂ)))).trans ?_
    exact (norm_sub_le _ _).trans (add_le_add h3 (hC _))
  · have h3 : ℓ.term (q - (s : ℤ) * x, t) = ℓ.limit (-s) t := h0 _ _ (by
      rw [mul_sub, ← mul_assoc, hs, one_mul]
      linarith)
    simp only [g]
    rw [h3, sub_self, smul_zero, ContinuousLinearMap.zero_comp]

end CylinderSystem

namespace SurfaceSystem

variable {ℓ : CylinderSystem}

/-- The limit at the end to which a system is attached. -/
theorem limit_attach_self (S : SurfaceSystem v) (x : ℝ) :
    (S.attach σ l p x ℓ).limit p = ℓ.limit (σ p) := by
  classical exact update_self p (ℓ.limit (σ p)) S.limit

/-- The limits at the other ends. -/
theorem limit_attach_of_ne (S : SurfaceSystem v) {q : v.Domain} (hq : q ≠ p) (x : ℝ) :
    (S.attach σ l p x ℓ).limit q = S.limit q := by
  classical exact update_of_ne hq _ _

/-- The terms of order one do not change. -/
theorem term_attach_apply (S : SurfaceSystem v) (x : ℝ) (z : v.Domain) (P : ℂ × ℂ) :
    (S.attach σ l p x ℓ).term z (0, P) = S.term z (0, P) := by
  by_cases h : z ∈ (chartAt ℂ p).source <;> simp [attach, h]

/-- The term does not change where the system on the cylinder has reached its limit. -/
theorem term_attach_eq (S : SurfaceSystem v) {x : ℝ} {z : v.Domain}
    (h : z ∈ (chartAt ℂ p).source → ℓ.term ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x,
      (endCoordinate v p (σ p) z).im) = ℓ.limit (-σ p) (endCoordinate v p (σ p) z).im) :
    (S.attach σ l p x ℓ).term z = S.term z := by
  refine (add_eq_left).2 (indicator_apply_eq_zero.2 fun hz => ?_)
  dsimp only
  rw [h hz, sub_self, smul_zero, ContinuousLinearMap.zero_comp]

/-- The term on the end to which a system is attached. -/
theorem endTurn_mul_term_attach (S : SurfaceSystem v) (x : ℝ) {z : v.Domain}
    (hz : z ∈ (chartAt ℂ p).source) (q : ℂ × ℂ × ℂ) :
    endTurn v p (σ p) (l p) z * (S.attach σ l p x ℓ).term z q + ℓ.term
        ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im) q.1 =
      endTurn v p (σ p) (l p) z * S.term z q +
        ℓ.limit (-σ p) (endCoordinate v p (σ p) z).im q.1 := by
  set ζ := endCoordinate v p (σ p) z with hζ
  have h1 : endTurn v p (σ p) (l p) z * conj (endTurn v p (σ p) (l p) z) = 1 := by
    rw [mul_conj', norm_endTurn]
    simp
  have h2 : (S.attach σ l p x ℓ).term z q = S.term z q + conj (endTurn v p (σ p) (l p) z) *
      (ℓ.limit (-σ p) ζ.im q.1 - ℓ.term (ζ.re - (σ p : ℤ) * x, ζ.im) q.1) := by
    simp only [attach, add_apply, indicator_of_mem hz, ← hζ]
    rfl
  rw [h2]
  linear_combination (ℓ.limit (-σ p) ζ.im q.1 - ℓ.term (ζ.re - (σ p : ℤ) * x, ζ.im) q.1) * h1

/-- The term of a system that is attached to an end is bounded. -/
theorem eventually_isBoundedTerm_attach [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hℓ : ℓ.IsRegular) (hp : p ∈ v.punctures) :
    ∀ᶠ x : ℝ in atTop, ∀ S : SurfaceSystem v, IsBoundedTerm v S.term →
      IsBoundedTerm v (S.attach σ l p x ℓ).term := by
  obtain ⟨a, ha⟩ := exists_continuousOn_indicator (W := ℂ × ℂ × ℂ →L[ℝ] ℂ) p (σ p)
  obtain ⟨C, R, hR⟩ := hℓ.exists_attached (σ p) (l p)
  filter_upwards [eventually_ge_atTop (a + R)] with x hx S hS
  obtain ⟨f, hf, hfp, hfC, hf0, hfx⟩ := hR x
  obtain ⟨B, hB⟩ := hS.exists_norm_le
  have h1 : (S.attach σ l p x ℓ).term = fun z => S.term z + indicator (chartAt ℂ p).source
      (fun z => f ((endCoordinate v p (σ p) z).re, (endCoordinate v p (σ p) z).im)) z := by
    funext z
    simp only [hfx]
    rfl
  have hpi : v.interior ⊆ {p}ᶜ := fun z hz h => hz (h ▸ hp)
  rw [h1]
  refine ⟨hS.continuousOn.add ((ha _ (fun z hz hzp =>
    continuousAt_comp_endCoordinate hf hfp _ hz hzp) fun z _ h => hf0 _ _ (by linarith)).mono hpi),
    B + max C 0, fun z hz => (norm_add_le _ _).trans (add_le_add (hB z hz) ?_)⟩
  by_cases h : z ∈ (chartAt ℂ p).source
  · rw [indicator_of_mem h]
    exact (hfC _).trans (le_max_left _ _)
  · rw [indicator_of_notMem h, norm_zero]
    exact le_max_right _ _

/-- The limits of a system that is attached to an end. -/
theorem eventually_hasEndLoops_attach [T2Space v.Domain] (hℓ : ℓ.IsRegular) :
    ∀ᶠ x : ℝ in atTop, ∀ S : SurfaceSystem v, S.limit p = ℓ.limit (-σ p) →
      HasEndLoops σ l S.limit S.term →
        HasEndLoops σ l (S.attach σ l p x ℓ).limit (S.attach σ l p x ℓ).term := by
  obtain ⟨R, hR⟩ := hℓ.exists_eq
  have hs : ((σ p : ℤ) : ℝ) * (σ p : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self (σ p)
  have h1 : ∀ᶠ x : ℝ in atTop, ∀ q ∈ v.punctures, q ≠ p → ∀ᶠ z in 𝓝[≠] q,
      z ∈ (chartAt ℂ p).source → σ p * (endCoordinate v p (σ p) z).re ≤ x - R := by
    refine (eventually_all_finset _).2 fun q hq => ?_
    by_cases hqp : q = p
    · exact .of_forall fun _ h => absurd hqp h
    obtain ⟨a, ha⟩ := exists_re_endCoordinate_le hqp (σ q) (σ p)
    filter_upwards [eventually_ge_atTop (a + R)] with x hx _
    filter_upwards [(tendsto_re_endCoordinate q (σ q)).eventually_ge_atTop a,
      nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))]
      with z h2 h3 h4
    linarith [ha z h3 h2 h4]
  filter_upwards [h1] with x hx S hS h q hq ε hε
  by_cases hqp : q = p
  · subst hqp
    filter_upwards [h q hq ε hε, (tendsto_re_endCoordinate q (σ q)).eventually_ge_atTop (x + R),
      nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds (mem_chart_source ℂ q))]
      with z h2 h3 h4 w
    have h5 := S.endTurn_mul_term_attach (σ := σ) (l := l) (ℓ := ℓ) x h4 w
    rw [hR (σ q) _ _ (by
      rw [mul_sub, ← mul_assoc, hs, one_mul]
      linarith)] at h5
    rw [S.limit_attach_self, h5, ← hS]
    exact h2 w
  · filter_upwards [h q hq ε hε, hx q hq hqp] with z h2 h3 w
    rw [S.limit_attach_of_ne hqp, S.term_attach_eq fun hz => hR _ _ _ ?_]
    · exact h2 w
    · rw [Units.val_neg, Int.cast_neg, neg_mul, mul_sub, ← mul_assoc, hs, one_mul]
      linarith [h3 hz]

end SurfaceSystem

end FarFloer.Taubes

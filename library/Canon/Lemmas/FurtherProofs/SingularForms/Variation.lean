/-
Derivatives of functions of singular connections, over an orbifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints
import Canon.Lemmas.FurtherProofs.SingularForms.Volume

/-!
# Gradients over the three-sphere as an orbifold

A function of the singular connections on the complement of a link has a derivative, which is
represented by a form, and the star of this form is the gradient.  If the function is given by a
slice term over the three-sphere as an orbifold, then its gradient is that of the slice term.

## Main results

* `SingularInstanton.IsVariation.variation_eq`: the form that represents a derivative is unique.
* `FurtherProofs.Orbifold.IsSphere.isVariation`: the derivative of the function of a slice term.
* `FurtherProofs.Orbifold.IsSphere.isTermOf`: a slice term whose function is the given one has the
  given gradient.
* `FurtherProofs.Orbifold.IsSphere.hasDifferentiableGradient`: the gradient is differentiable.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open SingularInstanton Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (readForm readPair)

noncomputable section

/-- The variation of a function is the form which represents its derivative. -/
theorem SingularInstanton.IsVariation.variation_eq {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (hV : V = U ∩ Metric.sphere 0 1) {f : Form → ℝ} {B ν : Form} (h : IsVariation V f B ν) :
    variation V f B = ν := by
  have hex : ∃ μ, IsVariation V f B μ := ⟨ν, h⟩
  rw [variation, dif_pos hex]
  have h' := Classical.choose_spec hex
  exact form_eq_of_forall_sphere_integral_eq hU hV h'.1 h.1 h'.2.1 h.2.1 h'.2.2.1 h.2.2.1
    fun b hb1 hb2 hb3 => (h'.2.2.2 b hb1 hb2 hb3).unique (h.2.2.2 b hb1 hb2 hb3)

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

private theorem readForm_eq_zero {X : Type*} {R : Gram} {r : X → ℍ[ℝ]} {b : Form} {x : X}
    (h0 : ∀ a, b a (r x) = 0) : readForm R r b x = 0 :=
  PiLp.ext fun i => by simp [readForm, h0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {A₀ B : Form} {R : Gram} {r : X → ℍ[ℝ]} {x : X} [MeasurableSpace E] [BorelSpace E]

/-- The complement of the link and the arc is open in the sphere. -/
theorem eq_inter (h : IsSphere V G A₀ R F r) :
    V = {q : ℍ[ℝ] | ‖q‖⁻¹ • q ∈ V} ∩ Metric.sphere 0 1 := by
  have h1 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : ‖q‖⁻¹ • q = q := by rw [hq, inv_one, one_smul]
  refine Subset.antisymm (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    have h2 := h.norm_eq_one x
    exact ⟨by rwa [mem_ofPred_eq, h1 h2], by simpa using h2⟩
  · have h2 : ‖q‖ = 1 := by simpa using hq.2
    simpa only [mem_ofPred_eq, h1 h2] using hq.1

/-- One-forms with compact support in the complement are smooth over the orbifold. -/
theorem isSmooth_readForm (h : IsSphere V G A₀ R F r) {b : Form} (hb : ∀ a, SmoothOn (b a) V)
    {K : Set ℍ[ℝ]} (hKV : K ⊆ V) (hK : IsCompact K) (h0 : ∀ a x, x ∉ K → b a x = 0) :
    F.forms.IsSmooth (readForm R r b) := by
  refine InstantonKnot.MetricBundle.isSmooth_iff.2 fun y => ?_
  by_cases hy : r (proj y) ∈ K
  · exact h.isReading.isSmoothAt_readForm hb (hKV hy)
  · refine (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
    filter_upwards [h.isReading.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hK.isClosed.isOpen_compl.mem_nhds hy)] with z hz
    exact readForm_eq_zero fun a => h0 a (r (proj z)) hz

variable [I.Boundaryless] [CompactSpace (Cover I X)] [MeasurableSpace X] [BorelSpace X]
  {f : Form → ℝ} {S : SliceTerm F}

/-- **The derivative** of a function of the connections. -/
theorem isVariation (h : IsSphere V G A₀ R F r)
    (hf : ∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B)
    (hB : B ∈ configurationSpace V G A₀) :
    IsVariation V f B (starOne G (ofForm V R r (S.toFun (toForm V R r F (B - A₀))))) := by
  set a := toForm V R r F (B - A₀)
  have haC : F.IsConnection a := h.isConnection_toForm hB
  set β := ofForm V R r (S.toFun a) with hβ
  have hβ1 : IsOrbifoldSmooth V G A₀ (0, A₀ + β - A₀) := h.add_ofForm_mem (S.isConnection haC)
  rw [add_sub_cancel_left] at hβ1
  have hβ0 (i : Fin 3) {q : ℍ[ℝ]} (hq : q ∉ V) : β i q = 0 := indicator_of_notMem hq _
  have hβre (i : Fin 3) (q : ℍ[ℝ]) : (β i q).re = 0 := by
    by_cases hq : q ∈ V
    · exact (hβ1.2.2.1 q hq).2 i
    · rw [hβ0 i hq, Quaternion.re_zero]
  have hVs : V ⊆ Metric.sphere 0 1 := h.eq_inter ▸ inter_subset_right
  refine ⟨fun i => ?_, fun i q => ?_, fun i q hq => ?_, fun b hb1 hb2 ⟨K, hKV, hK, h0⟩ => ?_⟩
  · obtain ⟨hd, -, hi⟩ := smoothOn_sqrt_det h.isReading.smoothOn_gram fun q => h.det_gram_pos
    exact hd.smul (ContDiffOn.sum fun d _ => (hi i d).smul (hβ1.2.1 d))
  · simp [starOne, Fin.sum_univ_three, hβre]
  · simp [starOne, hβ0 _ hq]
  have h0' {q : ℍ[ℝ]} (hq : q ∉ V) (i : Fin 3) : b i q = 0 := h0 i q fun hqK => hq (hKV hqK)
  have hbV (i : Fin 3) : SmoothOn (b i) V := (hb1 i).mono_sphere hVs
  have hf1 : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), readForm R r b x) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, h.isSmooth_readForm hbV hKV hK h0⟩
  have hb : IsOrbifoldSmooth V G A₀ (0, b) := h.isOrbifoldSmooth_of_isSmooth hf1 contDiffOn_const
    hbV (fun q _ => ⟨rfl, fun i => hb2 i q⟩) fun _ _ => rfl
  have hform (s : ℝ) : toForm V R r F (B + s • b - A₀) = a + s • readForm R r b := by
    rw [(h.line hB hb s).2, h.toSection_eq hf1 fun _ _ => rfl]
    rfl
  have hderiv := S.hasDerivAt_function 0 (haC.line (a := readForm R r b)
    ⟨h.isSmooth_readForm hbV hKV hK h0, fun x i => by simp [readForm, Fin.sum_univ_three, hb2]⟩)
  simp only [← hform, hf _ (h.line hB hb _).1] at hderiv
  convert hderiv using 1
  let φ (q : ℍ[ℝ]) : ℝ := ∑ i, ⟪∑ c, R q i c • β c q, ∑ c, R q i c • b c q⟫
  have hφ {q : ℍ[ℝ]} (hq : q ∉ V) : φ q = 0 := by simp [φ, h0' hq]
  have hc {b : Form} (hb : ∀ i, SmoothOn (b i) V) (i : Fin 3) :
      ContinuousOn (fun q => ∑ c, R q i c • b c q) V := continuousOn_finsetSum _ fun c _ =>
    ((h.isReading.smoothOn i c).continuousOn hVs).smul ((hb c).continuousOn hVs)
  have hφc : ContinuousOn φ V :=
    continuousOn_finsetSum _ fun i _ => (hc hβ1.2.1 i).inner (hc hbV i)
  have h1 (q : ℍ[ℝ]) : ∑ i, ⟪starOne G β i q, b i q⟫ = √(G q).det * φ q := by
    by_cases hq : q ∈ V
    · simp only [starOne, ← h.isReading.transpose_mul_self hq, Matrix.mul_apply,
        Matrix.transpose_apply, φ, Fin.sum_univ_three, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right]
      ring
    · rw [hφ hq, mul_zero]
      exact Finset.sum_eq_zero fun i _ => by rw [h0' hq, inner_zero_right]
  simp only [h1, ← h.integral_comp hφc fun _ => hφ]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h2 : deriv (fun s : ℝ => toForm V R r F (B + s • b - A₀) x) 0 = readForm R r b x := by
    have h3 : HasDerivAt (fun s : ℝ => a x + s • readForm R r b x) ((1 : ℝ) • readForm R r b x)
      0 := ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
    rw [one_smul] at h3
    simp only [hform]
    exact h3.deriv
  dsimp only
  rw [h2, hform, zero_smul, add_zero]
  by_cases hx : r x ∈ V
  · rw [← h.readForm_ofForm (S.toFun a) hx]
    rfl
  · rw [readForm_eq_zero (h0' hx), inner_zero_right, hφ hx]

/-- **The gradient** of a function of the connections. -/
theorem isTermOf (h : IsSphere V G A₀ R F r)
    (hf : ∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B) :
    IsTermOf V R r G A₀ f S := by
  intro B hB x hx
  rw [(h.isVariation hf hB).variation_eq h.isReading.isOpen h.eq_inter,
    ← h.readForm_ofForm (S.toFun _) hx]
  simp only [readForm, h.starTwo_starOne _ hx]

omit [I.Boundaryless] [CompactSpace (Cover I X)] [MeasurableSpace X] [BorelSpace X] in
/-- The star of a one-form over the orbifold is linear in its value. -/
theorem exists_starOne_eq (h : IsSphere V G A₀ R F r) (hx : r x ∈ V) (d : Fin 3) :
    ∃ L : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ], ∀ a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ],
      starOne G (ofForm V R r a) d (r x) = L (a x) :=
  ⟨√(G (r x)).det • ∑ e, (G (r x))⁻¹ d e • ∑ j, (R (r x))⁻¹ e j • PiLp.proj 2
    (fun _ : Fin 3 => ℍ[ℝ]) j, fun a => by simp [starOne, h.ofForm_apply _ hx]⟩

/-- **The gradient along lines.**  Its derivative is that of the slice term. -/
theorem hasDerivAt_variation (h : IsSphere V G A₀ R F r)
    (hf : ∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B)
    (hB : B ∈ configurationSpace V G A₀) {u : Pair} (hu : IsOrbifoldSmooth V G A₀ u) (a : Fin 3)
    (hx : r x ∈ V) : HasDerivAt (fun s : ℝ => variation V f (B + s • u.2) a (r x))
      (starOne G (ofForm V R r (S.deriv (toForm V R r F (B - A₀))
        fun x => (toSection V R r F u x).snd)) a (r x)) 0 := by
  set b := fun x => (toSection V R r F u x).snd
  have h1 := S.hasDerivAt 0 x ((h.isConnection_toForm hB).line (a := b)
    ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hu)).2,
      fun x => (h.re_toSection hu x).2⟩)
  have h2 : (fun y => deriv (fun s : ℝ => (toForm V R r F (B - A₀) + s • b) y) 0) = b :=
    funext fun y => (((hasDerivAt_id (0 : ℝ)).smul_const (b y)).const_add
      (toForm V R r F (B - A₀) y)).deriv.trans (one_smul ℝ _)
  rw [h2, zero_smul, add_zero] at h1
  obtain ⟨L, hL⟩ := h.exists_starOne_eq hx a
  rw [hL]
  refine (L.hasFDerivAt.comp_hasDerivAt 0 h1).congr_of_eventuallyEq (.of_forall fun s => ?_)
  obtain ⟨h3, h4⟩ := h.line hB hu s
  dsimp only
  rw [(h.isVariation hf h3).variation_eq h.isReading.isOpen h.eq_inter, hL, h4]
  rfl

/-- **The gradient** of the function of a slice term is differentiable along lines. -/
theorem hasDifferentiableGradient (h : IsSphere V G A₀ R F r)
    (hf : ∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B) :
    HasDifferentiableGradient V G A₀ f := by
  refine fun B hB => ⟨⟨_, h.isVariation hf hB⟩, fun u hu a q hq => ?_⟩
  obtain ⟨x, rfl⟩ := h.subset_range hq
  exact (h.hasDerivAt_variation hf hB hu a hq).differentiableAt

end FurtherProofs.Orbifold.IsSphere

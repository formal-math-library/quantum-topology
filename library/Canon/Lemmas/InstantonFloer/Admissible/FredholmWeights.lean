/-
Framings of Fredholm operators over the cylinder do not depend on the weight.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedDense
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.CylinderOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.CompletionOperators
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings

/-!
# Fredholm operators on the weighted Sobolev spaces

Let an operator of first order over the cylinder on a closed 3-manifold be a Fredholm operator from
`exp (-ε t) L²₁` to `exp (-ε t) L²`.  It has a framing by smooth sections with compact support,
which frames its conjugates by small powers of an exponential function too.  So the solutions of
`D u = φ`, for smooth `φ` with compact support, are the same for all weights near `ε`.

## Main results

* `InstantonFloer.Admissible.IsCylinderOperator.exists_isTestBorder`: framings exist.
* `InstantonFloer.Admissible.IsCylinderOperator.eventually_isFraming_expConj`: they frame the
  conjugates.
* `InstantonFloer.Admissible.IsCylinderOperator.eventually_isImage_iff`: the solutions do not depend
  on the weight.
* `InstantonFloer.Admissible.exists_operator_of_totalNormSq_le`: operators on smooth sections with
  compact support that are bounded in the norms of the charts extend to the completions.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter MeasureTheory Module
open InstantonWeb FurtherProofs.InstantonKnot.Official
open SingularInstanton (Border relSign)
open FloerAnalysis.Orientation (Realisation)
open ContinuousLinearMap (IsFredholm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {ε : ℝ} {D : (ℝ → FramePair A) → ℝ → FramePair A}

/-- An operator of first order on the smooth sections with compact support. -/
def IsCylinderOperator.testMap (hD : IsCylinderOperator P D) :
    testSubmodule P →ₗ[ℝ] testSubmodule P :=
  (hD.isLinearMap.mk' _).codRestrict _ fun φ => hD.mem_testSections φ φ.2

/-- The smooth sections with compact support in the completion. -/
theorem sections_testClass [CompactSpace M] {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : E →ₗ[ℝ] SectionClass A} {J : testSubmodule P →ₗ[ℝ] E}
    (h : IsCompletion P ε k c J) (φ : testSubmodule P) : h.sections (testClass P ε k φ) = J φ := by
  obtain ⟨ns, -, h1⟩ := h.exists_subseq (φ := fun _ => φ) tendsto_const_nhds
  exact h.injective ((h.class_sections _).trans
    ((h1 φ).2 fun i => .of_forall fun p => tendsto_const_nhds))

variable [T2Space M] {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E →ₗ[ℝ] SectionClass A}
  {J : testSubmodule P →ₗ[ℝ] E} {c' : W →ₗ[ℝ] SectionClass A} {J' : testSubmodule P →ₗ[ℝ] W}

section Bounds

variable {k l : ℕ} (h : IsCompletion P ε k c J) (h' : IsCompletion P ε l c' J')
  {K : Finset A.Index × (A.Index → Set (Coord 3))} (hK : K ∈ compactCovers A)

include h hK

/-- The norm of a completion is bounded by that over the cylinder. -/
theorem exists_enorm_sq_le : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : testSubmodule P,
    ‖J φ‖ₑ ^ 2 ≤ C * totalNormSq K ε k φ := by
  obtain ⟨s, S, κ, hS, hκ⟩ := h.le_normSq
  have h4 (i) (hi : i ∈ s) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ φ : testSubmodule P,
      normSq ε k i (S i) φ ≤ C * totalNormSq K ε k φ := by
    obtain ⟨K', hK', h5⟩ := exists_normSq_le_totalNormSq ⟨K, hK⟩ (hS i hi).1 (hS i hi).2
    obtain ⟨C, hC, h6⟩ := Admissible.exists_totalNormSq_le P hK' hK ε k
    exact ⟨C, hC, fun φ => (h5 ε k φ).trans (h6 φ φ.2)⟩
  choose! C hC h4 using h4
  refine ⟨κ * ∑ i ∈ s, C i, ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.sum_ne_top.2 hC),
    fun φ => (hκ φ).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul' le_rfl (Finset.sum_le_sum fun i hi => h4 i hi φ)

include h'

/-- **Bounded operators** on the smooth sections with compact support extend to the completions. -/
theorem exists_operator_of_totalNormSq_le [CompleteSpace E]
    {B : testSubmodule P →ₗ[ℝ] testSubmodule P} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hB : ∀ φ : testSubmodule P, totalNormSq K ε k (B φ) ≤ C * totalNormSq K ε l φ) :
    ∃ L : W →L[ℝ] E, ∀ φ : testSubmodule P, L (J' φ) = J (B φ) := by
  obtain ⟨C', hC', h2⟩ : ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ φ : testSubmodule P,
      totalNormSq K ε l φ ≤ C' * ‖J' φ‖ₑ ^ 2 := by
    choose! κ hκ using fun i (hi : i ∈ K.1) => h'.normSq_le i (K.2 i) (hK.1 i hi).1 (hK.1 i hi).2
    refine ⟨∑ i ∈ K.1, (κ i : ℝ≥0∞), ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top,
      fun φ => ?_⟩
    rw [totalNormSq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => hκ i hi φ
  obtain ⟨C'', hC'', h3⟩ := exists_enorm_sq_le h hK
  have h4 : C'' * (C * C') ≠ ⊤ := ENNReal.mul_ne_top hC'' (ENNReal.mul_ne_top hC hC')
  refine ⟨(J ∘ₗ B).extendOfNorm J', fun φ => LinearMap.extendOfNorm_eq h'.denseRange
    ⟨√(C'' * (C * C')).toReal, fun φ => ?_⟩ φ⟩
  have h5 : ‖J (B φ)‖ₑ ^ 2 ≤ C'' * (C * C') * ‖J' φ‖ₑ ^ 2 := by
    refine (h3 _).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul' le_rfl ((hB φ).trans (mul_le_mul' le_rfl (h2 φ)))
  have h6 := ENNReal.toReal_mono (by finiteness) h5
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h6
  refine (Real.le_sqrt_of_sq_le h6).trans_eq ?_
  rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq (norm_nonneg _)]

end Bounds

variable [CompactSpace M] [CompleteSpace W] [CompleteSpace E] (h : IsCompletion P ε 0 c J)
  (h' : IsCompletion P ε 1 c' J')

include h h'

omit [CompleteSpace W] in
/-- Operators of first order extend to the completions. -/
theorem IsCylinderOperator.exists_operator (hD : IsCylinderOperator P D) :
    ∃ L : W →L[ℝ] E, ∀ φ : testSubmodule P, L (J' φ) = J (hD.testMap φ) := by
  obtain ⟨K, hK⟩ := (compactCovers_nonempty_iff A).2 inferInstance
  obtain ⟨C, hC, h1⟩ := hD.exists_totalNormSq_le hK ε
  exact exists_operator_of_totalNormSq_le h h' hK hC fun φ => h1 φ φ.2

/-- **Framings of an operator** are framings of its conjugates by small powers of an exponential
function. -/
theorem IsCylinderOperator.eventually_isFraming_expConj (hD : IsCylinderOperator P D)
    {L : W →L[ℝ] E} (hL : ∀ φ : testSubmodule P, L (J' φ) = J (hD.testMap φ)) (hF : IsFredholm L)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {B : ℝ} (hB : ∀ t, |deriv g t| ≤ B)
    {f : Border (SectionClass A) (SectionClass A)} (hf : f.IsFraming (extend P ε D)
      (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A)) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), f.IsFraming (extend P ε (expConj (fun t => τ * g t) D))
      (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0) (classForms A) := by
  obtain ⟨L₁, hL₁⟩ := (hD.conj hg hB).exists_operator h h'
  have hτ (τ t : ℝ) : |deriv (fun t => τ * g t) t| ≤ |τ| * B := by
    rw [deriv_const_mul τ (hg.differentiable (by simp) t), abs_mul]
    exact mul_le_mul_of_nonneg_left (hB t) (abs_nonneg τ)
  have hDτ (τ : ℝ) := hD.conj (contDiff_const.mul hg) (hτ τ)
  let Lτ (τ : ℝ) : W →L[ℝ] E := L + τ • (L₁ - L)
  have hLτ (τ : ℝ) (φ : testSubmodule P) : Lτ τ (J' φ) = J ((hDτ τ).testMap φ) := by
    have h1 : (hDτ τ).testMap φ =
        hD.testMap φ + τ • ((hD.conj hg hB).testMap φ - hD.testMap φ) :=
      Subtype.ext (hD.expConj_mul hg φ.2 τ)
    rw [h1, map_add, map_smul, _root_.map_sub, ← hL, ← hL₁]
    rfl
  have hR (τ : ℝ) := h'.realises h (hDτ τ).mem_testSections (hLτ τ)
  have hc : Continuous Lτ := by fun_prop
  have h0 : Lτ 0 = L := by simp [Lτ]
  have hS : {τ | IsFredholm (Lτ τ)} ∈ 𝓝 0 :=
    (hc.tendsto' 0 L h0).eventually ((FloerAnalysis.eventually_isFredholm_index_eq hF).mono
      fun _ h => h.1)
  have h1 := (h'.realisation h).eventually_isFraming (S := {τ | IsFredholm (Lτ τ)})
    (fun τ _ => hR τ) (fun τ hτ => hτ) hc.continuousOn (τ₀ := 0) (b := f) (by
      rw [mem_ofPred_eq, h0]
      exact hF) ?_
  · rwa [nhdsWithin_eq_nhds.2 hS] at h1
  · have h2 : expConj (fun t => 0 * g t) D = D := by
      have h3 (u : ℝ → FramePair A) : timeMul (fun _ => 1) u = u := funext fun t => one_smul ℝ (u t)
      funext u
      simp only [expConj, zero_mul, neg_zero, Real.exp_zero, h3]
    rwa [h2]

omit [T2Space M] in
/-- **Fredholm operators have framings** by smooth sections with compact support. -/
theorem IsCylinderOperator.exists_isTestBorder (hD : IsCylinderOperator P D) {L : W →L[ℝ] E}
    (hL : ∀ φ : testSubmodule P, L (J' φ) = J (hD.testMap φ)) (hF : IsFredholm L) :
    ∃ f : Border (ℝ → FramePair A) (ℝ → FramePair A), IsTestBorder P f ∧
      (classBorder f).IsFraming (extend P ε D) (sobolevSubmodule P ε 1) (sobolevSubmodule P ε 0)
        (classForms A) := by
  have hd : Dense {w | ∃ f : sobolevSubmodule P ε 0,
      (f : SectionClass A) ∈ Submodule.Quotient.mk '' testSections P ∧
        (h'.realisation h).tgt f = w} := by
    refine h.denseRange.mono ?_
    rintro _ ⟨φ, rfl⟩
    exact ⟨testClass P ε 0 φ, ⟨φ, φ.2, rfl⟩, sections_testClass h φ⟩
  obtain ⟨e, he, hψ, hQ⟩ := Realisation.exists_isFraming_of_dense
    (h'.realises h hD.mem_testSections hL) hF hd subset_rfl (h'.realisation h).forms_separate
  choose φ hφ hψ using hψ
  choose r hr hQ using hQ
  refine ⟨⟨e.m, e.n, φ, fun u i => r i u, e.M⟩, ⟨hφ, hr⟩, ?_⟩
  have h1 : classBorder ⟨e.m, e.n, φ, fun u i => r i u, e.M⟩ = e :=
    congrArg₂ (fun ψ Q => (⟨e.m, e.n, ψ, Q, e.M⟩ : Border (SectionClass A) (SectionClass A)))
      (funext hψ) (funext fun u => funext fun i => (congrFun (hQ i) u).symm)
  rwa [h1]

/-- **Solutions whose image is smooth with compact support** are the same for all weights near one
where the operator is Fredholm. -/
theorem IsCylinderOperator.eventually_isImage_iff (hD : IsCylinderOperator P D) {L : W →L[ℝ] E}
    (hL : ∀ φ : testSubmodule P, L (J' φ) = J (hD.testMap φ)) (hF : IsFredholm L) :
    ∀ᶠ δ in 𝓝 ε, ∀ u, ∀ φ ∈ testSections P,
      IsImage P δ D u (Submodule.Quotient.mk φ) ↔ IsImage P ε D u (Submodule.Quotient.mk φ) := by
  obtain ⟨f, ⟨hψ, hQ⟩, hf⟩ := hD.exists_isTestBorder h h' hL hF
  obtain ⟨R, hRψ, hRQ⟩ : ∃ R : ℝ, (∀ θ : ℝ → ℝ, (∀ t, |t| ≤ R → θ t = 1) → ∀ j,
      timeMul θ (f.ψ j) = f.ψ j) ∧ ∀ θ : ℝ → ℝ, (∀ t, |t| ≤ R → θ t = 1) → ∀ u : SectionClass A,
        (classBorder f).Q (classMul θ u) = (classBorder f).Q u := by
    choose R hR using fun j => (hψ j).2.2
    choose R' hR' using fun i => exists_apply_eq_of_testForms A (hQ i)
    refine ⟨∑ j, |R j| + ∑ i, |R' i|, fun θ hθ j => funext fun t => ?_, fun θ hθ u =>
      funext fun i => hR' i θ (fun t ht => hθ t ?_) u.out _ ?_⟩
    · by_cases ht : |t| ≤ R j
      · refine (congrArg (· • f.ψ j t) (hθ t ?_)).trans (one_smul ℝ _)
        refine ht.trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |R j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_right
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
      · exact (congrArg (θ t • ·) (hR j t (not_le.1 ht))).trans ((smul_zero _).trans
          (hR j t (not_le.1 ht)).symm)
    · refine ht.trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |R' i|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left
            (Finset.sum_nonneg fun _ _ => abs_nonneg _))))
    · exact (classMul θ u).out_eq.trans (congrArg (classMul θ) u.out_eq.symm)
  obtain ⟨g, B, C, hg, hg0, hgC, hgB⟩ := exists_growth R
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    (hD.eventually_isFraming_expConj h h' hL hF hg hgB hf)
  set κ := δ / 2
  have hκ : 0 < κ := half_pos hδ
  have h₁ := hδ' (y := κ) (by rw [Real.dist_0_eq_abs, abs_of_pos hκ]; exact half_lt_self hδ)
  have h₂ := hδ' (y := -κ) (by
    rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos hκ]
    exact half_lt_self hδ)
  let θ (t : ℝ) : ℝ := Real.exp (-(κ * g t))
  have hθ (t : ℝ) (ht : |t| ≤ R) : θ t = 1 := by simp [θ, hg0 t ht]
  have hw {ε₁ ε₂ : ℝ} (h : |ε₂ - ε₁| ≤ κ) := isWeightChange_exp hg hgC hgB h
  have hb (τ t : ℝ) : |deriv (fun t => τ * g t) t| ≤ |τ| * B := by
    rw [deriv_const_mul τ (hg.differentiable (by simp) t), abs_mul]
    exact mul_le_mul_of_nonneg_left (hgB t) (abs_nonneg τ)
  have hD₁ := hD.conj (contDiff_const.mul hg) (hb κ)
  have hD₂ := hD.conj (contDiff_const.mul hg) (hb (-κ))
  have key (ε₁ ε₂ : ℝ) (h1 : |ε₁ - ε| ≤ κ) (h2 : |ε₂ - ε| ≤ κ) (u : SectionClass A)
      (φ : ℝ → FramePair A) (hφ : φ ∈ testSections P)
      (hu : IsImage P ε₁ D u (Submodule.Quotient.mk φ)) :
      IsImage P ε₂ D u (Submodule.Quotient.mk φ) := by
    -- a solution for both weights
    let f₀ := timeMul (fun t => Real.exp (κ * g t)) φ
    have hf₀ : f₀ ∈ testSections P := timeMul_mem_testSections (contDiff_const.mul hg).exp hφ
    obtain ⟨⟨v, z⟩, ⟨hv, hvz⟩, -⟩ := h₁.2.2.2.2 (Submodule.Quotient.mk f₀)
      (testClass P ε 0 ⟨f₀, hf₀⟩).2 ((classBorder f).Q u)
    obtain ⟨h3, h4⟩ := Prod.mk.inj hvz
    let s := ∑ j, z j • (classBorder f).ψ j
    have hs : classMul θ s = s := by
      simp only [s, map_sum, map_smul]
      exact Finset.sum_congr rfl fun j _ => congrArg (z j • Submodule.Quotient.mk ·) (hRψ θ hθ j)
    have h5 : IsImage P ε (expConj (fun t => κ * g t) D) v (Submodule.Quotient.mk f₀ - s) :=
      (hD₁.isImage_iff hv).2 (eq_sub_of_add_eq h3)
    have h6 : classMul θ (Submodule.Quotient.mk f₀ - s) = Submodule.Quotient.mk φ - s := by
      rw [_root_.map_sub, hs]
      refine congrArg (· - s) (classMul_classMul (fun t => ?_) (Submodule.Quotient.mk φ))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h7 (ε' : ℝ) (h : |ε' - ε| ≤ κ) :
        IsImage P ε' D (classMul θ v) (Submodule.Quotient.mk φ - s) :=
      h6 ▸ (hw h).isImage hD₁.mem_testSections (fun ψ _ => (timeMul_expConj _ D ψ).symm) h5
    -- it is the given one
    have h8 : IsImage P ε₁ D (u - classMul θ v) s := by
      have h9 := hD.isImage_sub hu (h7 ε₁ h1)
      rwa [sub_sub_cancel] at h9
    have h9 : IsImage P ε (expConj (fun t => -κ * g t) D) (classMul θ (u - classMul θ v)) s := by
      have h10 := (hw (by rwa [abs_sub_comm] : |ε - ε₁| ≤ κ)).isImage
        (D' := expConj (fun t => -κ * g t) D) hD.mem_testSections (fun ψ _ => by
          have h11 := expConj_timeMul (fun t => -κ * g t) D ψ
          simpa only [neg_mul] using h11) h8
      exact hs ▸ h10
    have hmem {D : (ℝ → FramePair A) → ℝ → FramePair A} {ε : ℝ} {u w : SectionClass A}
        (h : IsImage P ε D u w) : u ∈ sobolevSubmodule P ε 1 := by
      obtain ⟨v, v', φ, hv, -, hφ, h1, -⟩ := h
      exact ⟨v, φ, hv, hφ, h1⟩
    have h10 : classMul θ (u - classMul θ v) = 0 ∧ z = 0 := by
      have h11 := (h₂.2.2.2.2 0 (sobolevSubmodule P ε 0).zero_mem 0).unique
        (y₁ := (classMul θ (u - classMul θ v), -z)) (y₂ := (0, 0)) ⟨hmem h9, ?_⟩
        ⟨(sobolevSubmodule P ε 1).zero_mem, ?_⟩
      · exact ⟨congrArg Prod.fst h11, neg_eq_zero.1 (congrArg Prod.snd h11)⟩
      · have h12 : classMul θ u ∈ sobolevSubmodule P ε 1 :=
          (hw (by rwa [abs_sub_comm] : |ε - ε₁| ≤ κ)).classMul_mem le_rfl (hmem hu)
        have h13 : -classMul θ (classMul θ v) ∈ sobolevSubmodule P ε 1 :=
          (sobolevSubmodule P ε 1).neg_mem
            ((hw (by rw [sub_self, abs_zero]; exact hκ.le)).classMul_mem le_rfl
              ((hw (by rw [sub_self, abs_zero]; exact hκ.le)).classMul_mem le_rfl hv))
        have h14 := h₂.2.2.1 _ h12 _ h13
        have h15 := h₂.2.2.2.1 (-1) _ ((sobolevSubmodule P ε 1).neg_mem h13)
        rw [neg_neg, neg_one_smul, neg_one_smul] at h15
        refine Prod.ext ?_ ?_
        · refine (congrArg (· + _) ((hD₂.isImage_iff (hmem h9)).1 h9)).trans ?_
          simp [s]
        · change (classBorder f).Q (classMul θ (u - classMul θ v)) +
            (classBorder f).M.mulVec (-z) = 0
          rw [_root_.map_sub, sub_eq_add_neg, h14, h15, hRQ θ hθ, hRQ θ hθ, hRQ θ hθ,
            Matrix.mulVec_neg, ← h4]
          abel
      · have h12 := hD₂.isImage_sub h9 h9
        rw [sub_self, sub_self] at h12
        have h13 := h₂.2.2.2.1 0 0 (sobolevSubmodule P ε 1).zero_mem
        rw [zero_smul, zero_smul] at h13
        exact Prod.ext (by simpa [Border.extend] using (hD₂.isImage_iff (hmem h12)).1 h12)
          (by simpa [Border.extend] using h13)
    obtain ⟨h11, rfl⟩ := h10
    have h12 : u = classMul θ v := by
      have h13 := classMul_classMul (θ := θ) (η := fun t => Real.exp (κ * g t)) (fun t => by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]) (u - classMul θ v)
      rw [h11, map_zero] at h13
      exact sub_eq_zero.1 h13.symm
    have h13 := h7 ε₂ h2
    have h14 : s = 0 := by simp [s]
    rwa [h14, sub_zero, ← h12] at h13
  filter_upwards [Metric.closedBall_mem_nhds ε hκ] with δ hδ u φ hφ
  rw [Metric.mem_closedBall, Real.dist_eq] at hδ
  exact ⟨key δ ε hδ (by rw [sub_self, abs_zero]; exact hκ.le) u φ hφ,
    key ε δ (by rw [sub_self, abs_zero]; exact hκ.le) hδ u φ hφ⟩

end InstantonFloer.Admissible

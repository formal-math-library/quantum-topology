/-
Slice terms in a slab with different functions of the time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Slab
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductForm
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductVolume

/-!
# The cut-off of a slice term

On a neck of a framed four-manifold the gradient of a function of the connections on the slices is a
perturbation, after multiplication by a function of the time.  Two of these perturbations differ by
the difference of the functions of the time.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsSlabTerm.toFun_apply`: the values of the perturbation.
* `FurtherProofs.PropertyP.Perturbation.IsSlabTerm.norm_toFun_le`,
  `FurtherProofs.PropertyP.Perturbation.IsSlabTerm.norm_toFun_sub_le`: bounds.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {hf : IsLocalFrameOn J E' ∞ f univ} {T : SliceTerm hf q} {S : Set ℝ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P P' : Perturbation (I := I) e q} {ρ ρ' : ℝ → ℝ} {A : Fin 4 → M → ℍ[ℝ]}

namespace Perturbation.IsSlabTerm

variable (h : IsProductPart G f e S τ R j) (hP : P.IsSlabTerm T S τ R j ρ)
include h hP

/-- **The values of the perturbation** in terms of those of the slice term. -/
theorem toFun_apply (hA : IsConnection I q A) {t : ℝ} (ht : t ∈ S) (k : Fin 3) (y : N) :
    P.toFun A k (j (t, y)) = ρ t • ∑ i, selfDualTurn (R y) i k •
      T.toFun (fun i y => productForm R j A i.succ (t, y)) i y := by
  have h1 := selfDualTurn_mem_orthogonalGroup (h.turn_mem y)
  have h2 : ∀ l, ∑ i, selfDualTurn (R y) i k * selfDualTurn (R y) i l = if k = l then 1 else 0 :=
    fun l => by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 h1) k) l
      rwa [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [Finset.smul_sum, smul_comm (ρ t), ← hP.toFun_eq _ y hA ht, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h2, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

omit h in
/-- The perturbation vanishes off the neck. -/
theorem toFun_eq_zero {x : M} (hx : τ x ∉ S) (k : Fin 3) : P.toFun A k x = 0 :=
  P.eq_zero k fun h1 => hx (hP.support_subset h1).1

variable (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hA : IsConnection I q A)
include he ht ht' hA

omit hP [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The values of the slice term in the frame of the manifold are bounded. -/
private theorem norm_sum_le {t : ℝ} (hts : t ∈ S) (k : Fin 3) (y : N) :
    ‖∑ i, selfDualTurn (R y) i k • T.toFun (fun i y => productForm R j A i.succ (t, y)) i y‖ ≤
      3 * T.bound := by
  have hc := (h.isConnectionPath he ht ht' hA (φ := fun _ => t) contDiff_const
    fun _ => hts).isConnection 0
  have h1 := selfDualTurn_mem_orthogonalGroup (h.turn_mem y)
  refine (norm_sum_le_of_le _ (n := fun _ => (T.bound : ℝ)) fun i _ => ?_).trans_eq (by simp)
  have h3 : ‖T.toFun (fun i y => productForm R j A i.succ (t, y)) i y‖ₑ ≤ T.bound :=
    (Finset.single_le_sum (f := fun i => ‖T.toFun _ i y‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (T.formSize_le y hc)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary h1 i k)).trans
    (by exact_mod_cast h3)

/-- The perturbation is bounded by the function of the time. -/
theorem norm_toFun_le (k : Fin 3) (x : M) :
    ‖P.toFun A k x‖ ≤ (τ ⁻¹' S).indicator (fun x => |ρ (τ x)| * (3 * T.bound)) x := by
  by_cases hx : τ x ∈ S
  · obtain ⟨y, hy⟩ := h.exists_eq hx
    rw [indicator_of_mem (show x ∈ τ ⁻¹' S from hx)]
    nth_rewrite 1 [← hy]
    rw [hP.toFun_apply h hA hx, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le h he ht ht' hA hx k y) (norm_nonneg _)
  · rw [hP.toFun_eq_zero hx, indicator_of_notMem (s := τ ⁻¹' S) hx, norm_zero]

/-- **The change of the perturbation** with the function of the time. -/
theorem norm_toFun_sub_le (hP' : P'.IsSlabTerm T S τ R j ρ') (k : Fin 3) (x : M) :
    ‖P.toFun A k x - P'.toFun A k x‖ ≤
      (τ ⁻¹' S).indicator (fun x => |ρ (τ x) - ρ' (τ x)| * (3 * T.bound)) x := by
  by_cases hx : τ x ∈ S
  · obtain ⟨y, hy⟩ := h.exists_eq hx
    rw [indicator_of_mem (show x ∈ τ ⁻¹' S from hx)]
    nth_rewrite 1 2 [← hy]
    rw [hP.toFun_apply h hA hx, hP'.toFun_apply h hA hx, ← sub_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le h he ht ht' hA hx k y) (norm_nonneg _)
  · rw [hP.toFun_eq_zero hx, hP'.toFun_eq_zero hx, indicator_of_notMem (s := τ ⁻¹' S) hx, sub_zero,
      norm_zero]

end Perturbation.IsSlabTerm

section Volume

variable [CompactSpace N] [BoundarylessManifold J N] (hf) (h : IsProductPart G f e S τ R j)
  (he : IsLocalFrameOn I E ∞ e univ) (hτ : Measurable τ)
include h hf he hτ

/-- The volume of a part of the neck. -/
theorem IsProductPart.frameVolume_preimage {V : Set ℝ} (hV : MeasurableSet V) (hVS : V ⊆ S) :
    frameVolume e (τ ⁻¹' V) = volume V * frameVolume f univ := by
  have := isLocallyFiniteMeasure_frameVolume hf
  obtain ⟨hm, h1⟩ := h.map_prod_restrict hf he hV hVS hτ
  rw [← Measure.restrict_apply_univ, ← h1, Measure.map_apply_of_aemeasurable hm .univ,
    preimage_univ, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]

/-- The norms of functions which are bounded on a part of the neck and vanish elsewhere. -/
theorem IsProductPart.eLpNorm_le {V : Set ℝ} (hV : MeasurableSet V) (hVS : V ⊆ S) {F : Type*}
    [NormedAddCommGroup F] {g : M → F} {C : ℝ≥0}
    (hg : ∀ x, ‖g x‖ ≤ (τ ⁻¹' V).indicator (fun _ => (C : ℝ)) x) {p : ℝ≥0∞} (hp : p ≠ 0)
    (hp' : p ≠ ⊤) : eLpNorm g p (frameVolume e) ≤
      C * (volume V * frameVolume f univ) ^ (1 / p.toReal) := by
  refine (eLpNorm_mono_real hg).trans ?_
  rw [eLpNorm_indicator_const (hτ hV) hp hp', h.frameVolume_preimage hf he hτ hV hVS]
  simp

/-- **The perturbation off the middle of the neck**, if the function of the time falls from `1` to
`0` in intervals of length one. -/
theorem Perturbation.IsSlabTerm.setIntegral_le (hP : P.IsSlabTerm T S τ R j ρ) (ht : IsTwist e q)
    (ht' : IsTwist f q) (hA : IsConnection I q A) {a b : ℝ} (hab : Icc (a - 1) (b + 1) ⊆ S)
    (hle : a ≤ b) (hρ : ∀ t, |ρ t| ≤ 1) (hρs : tsupport ρ ⊆ Icc (a - 1) (b + 1)) :
    ∫ x in (τ ⁻¹' Ioc a b)ᶜ, ∑ i, ‖P.toFun A i x‖ ^ 2 ∂frameVolume e ≤
      2 * (27 * T.bound ^ 2 * (frameVolume f univ).toReal) := by
  have := isLocallyFiniteMeasure_frameVolume hf
  have : IsFiniteMeasure (frameVolume f) := CompactSpace.isFiniteMeasure
  set V : Set ℝ := Icc (a - 1) a ∪ Icc b (b + 1) with hV
  have hVm : MeasurableSet V := measurableSet_Icc.union measurableSet_Icc
  have hVS : V ⊆ S := (union_subset (Icc_subset_Icc_right (by linarith))
    (Icc_subset_Icc_left (by linarith))).trans hab
  have hvol : (frameVolume e).real (τ ⁻¹' V) ≤ 2 * (frameVolume f univ).toReal := by
    rw [Measure.real, h.frameVolume_preimage hf he hτ hVm hVS, ENNReal.toReal_mul]
    refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
    refine ENNReal.toReal_le_of_le_ofReal zero_le_two ((measure_union_le _ _).trans_eq ?_)
    rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  have hfin : frameVolume e (τ ⁻¹' V) ≠ ⊤ := by
    rw [h.frameVolume_preimage hf he hτ hVm hVS]
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ?_ (measure_union_le _ _)) (measure_ne_top _ _)
    simp
  have hint : Integrable ((τ ⁻¹' V).indicator fun _ => 27 * (T.bound : ℝ) ^ 2) (frameVolume e) :=
    (integrableOn_const hfin).integrable_indicator (hτ hVm)
  have hnn : 0 ≤ (τ ⁻¹' V).indicator fun _ => 27 * (T.bound : ℝ) ^ 2 :=
    fun x => indicator_nonneg (fun _ _ => by positivity) x
  calc ∫ x in (τ ⁻¹' Ioc a b)ᶜ, ∑ i, ‖P.toFun A i x‖ ^ 2 ∂frameVolume e
      ≤ ∫ x in (τ ⁻¹' Ioc a b)ᶜ, (τ ⁻¹' V).indicator (fun _ => 27 * (T.bound : ℝ) ^ 2) x
          ∂frameVolume e := by
        refine integral_mono_of_nonneg (.of_forall fun x => by positivity) hint.integrableOn
          ((ae_restrict_iff' (hτ measurableSet_Ioc).compl).2 (.of_forall fun x hx => ?_))
        have hb := hP.norm_toFun_le h he ht ht' hA
        by_cases hxV : τ x ∈ V
        · have h1 : ∀ i, ‖P.toFun A i x‖ ^ 2 ≤ (3 * (T.bound : ℝ)) ^ 2 := fun i => by
            refine pow_le_pow_left₀ (norm_nonneg _) ((hb i x).trans ?_) 2
            rw [indicator_of_mem (show x ∈ τ ⁻¹' S from hVS hxV)]
            exact mul_le_of_le_one_left (by positivity) (hρ _)
          rw [indicator_of_mem (show x ∈ τ ⁻¹' V from hxV)]
          refine (Finset.sum_le_sum fun i _ => h1 i).trans_eq ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        · have h1 : ∀ i, P.toFun A i x = 0 := fun i => P.eq_zero i fun h2 => by
            have h3 := hρs (hP.support_subset h2).2
            rw [mem_compl_iff, mem_preimage, mem_Ioc, not_and_or, not_lt, not_le] at hx
            exact hxV (hx.imp (fun h4 => ⟨h3.1, h4⟩) fun h4 => ⟨h4.le, h3.2⟩)
          rw [indicator_of_notMem (show x ∉ τ ⁻¹' V from hxV)]
          simp [h1]
    _ ≤ ∫ x, (τ ⁻¹' V).indicator (fun _ => 27 * (T.bound : ℝ) ^ 2) x ∂frameVolume e :=
        setIntegral_le_integral hint (.of_forall hnn)
    _ ≤ 2 * (27 * T.bound ^ 2 * (frameVolume f univ).toReal) := by
        rw [integral_indicator_const _ (hτ hVm), smul_eq_mul]
        nlinarith [mul_le_mul_of_nonneg_right hvol (show 0 ≤ 27 * (T.bound : ℝ) ^ 2 by positivity)]

end Volume

/-- A smooth function of the time which vanishes near finitely many times. -/
theorem exists_gapFunction (F : Finset ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∀ u ∈ F, |t - u| ≤ s → ψ t = 0) ∧ ∀ t, (∀ u ∈ F, 2 * s ≤ |t - u|) → ψ t = 1 := by
  let β : ∀ u : ℝ, ContDiffBump u := fun u => ⟨s, 2 * s, hs, by linarith⟩
  have h01 : ∀ u t, 1 - β u t ∈ Icc (0 : ℝ) 1 := fun u t =>
    ⟨sub_nonneg.2 (β u).le_one, sub_le_self 1 (β u).nonneg⟩
  refine ⟨fun t => ∏ u ∈ F, (1 - β u t), contDiff_prod fun u _ => contDiff_const.sub (β u).contDiff,
    fun t => ⟨Finset.prod_nonneg fun u _ => (h01 u t).1,
      Finset.prod_le_one (fun u _ => (h01 u t).1) fun u _ => (h01 u t).2⟩,
    fun t u hu htu => Finset.prod_eq_zero hu ?_, fun t ht => Finset.prod_eq_one fun u hu => ?_⟩
  · rw [(β u).one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq]), sub_self]
  · rw [(β u).zero_of_le_dist (by rw [Real.dist_eq]; exact ht u hu), sub_zero]

end FurtherProofs.PropertyP

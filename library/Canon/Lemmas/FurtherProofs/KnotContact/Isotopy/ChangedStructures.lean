/-
Small changes of almost complex structures at all scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Interpolation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SeveralPlaces
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedFields
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearWeights

/-!
# Small changes at all scales

The structures of cobordisms that tend to the trivial one may be changed by fields of antilinear
maps.  If these tend to zero with all derivatives at all scales, the limit stays the same.

## Main results

* `KnotContact.isSmoothLimit_rescale`: fields that tend to zero at all scales.
* `KnotContact.IsNearTrivial.tendstoAtScales_vary`: the changed structures.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn punctured isOpen_punctured fibreScaling)

/-- A change of scale is an automorphism of the algebra of endomorphisms. -/
theorem exists_rescale_eq {c : ℝ} (hc : c ≠ 0) :
    ∃ φ : (Phase →L[ℝ] Phase) ≃A[ℝ] (Phase →L[ℝ] Phase),
      (∀ W x, rescale c W x = φ (W (scaleFibre c x))) ∧
        ∀ A, φ A.inverse = (φ A).inverse ∧ (A.IsInvertible → (φ A).IsInvertible) := by
  obtain ⟨e, he, he'⟩ := exists_equiv_scaleFibre hc
  refine ⟨e.symm.conjContinuousAlgEquiv, fun W x => ContinuousLinearMap.ext fun v => ?_,
    fun A => ?_⟩
  · exact ((he' _).trans (congrArg (fun v => scaleFibre c⁻¹ (W (scaleFibre c x) v)) (he v))).symm
  · simp only [ContinuousLinearEquiv.conjContinuousAlgEquiv_apply,
      ContinuousLinearMap.inverse_equiv_comp, ContinuousLinearMap.inverse_comp_equiv,
      ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
    exact ⟨rfl, id⟩

variable {W : Phase → Phase →L[ℝ] Phase} {x : Phase} {c : ℝ}

theorem IsCylindrical.rescale_eq {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J) (hc : 0 < c)
    (hx : x ∈ punctured) : rescale c J x = J x :=
  ContinuousLinearMap.ext fun v => (congrArg (scaleFibre c⁻¹) (hJ.apply_scale x c hx hc v)).trans
    (Compactness.scaleFibre_inv_scaleFibre hc.ne' _)

theorem rescale_rescale (c d : ℝ) (W : Phase → Phase →L[ℝ] Phase) :
    rescale c (rescale d W) = rescale (d * c) W := by
  refine funext fun x => ContinuousLinearMap.ext fun v => ?_
  change scaleFibre c⁻¹ (scaleFibre d⁻¹ (W (scaleFibre d (scaleFibre c x))
    (scaleFibre d (scaleFibre c v)))) = scaleFibre (d * c)⁻¹ (W (scaleFibre (d * c) x)
      (scaleFibre (d * c) v))
  simp only [scaleFibre_scaleFibre, mul_inv_rev]

theorem contDiffOn_rescale (hc : c ≠ 0) (hW : ContDiffOn ℝ ∞ W punctured) :
    ContDiffOn ℝ ∞ (rescale c W) punctured :=
  contDiffOn_const.clm_comp ((hW.comp (fibreScaling c).contDiff.contDiffOn
    fun _ hx => smul_ne_zero hc hx).clm_comp contDiffOn_const)

/-- Fields that tend to zero with all derivatives at all scales, uniformly where the covectors have
a size near one, do so everywhere. -/
theorem isSmoothLimit_rescale {V : ℕ → Phase → Phase →L[ℝ] Phase}
    (hV : ∀ n, ContDiffOn ℝ ∞ (V n) punctured)
    (hb : ∀ n, ∀ k ≤ n, ∀ c > 0, ∀ x : Phase, 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2 →
      ‖iteratedFDeriv ℝ k (rescale c (V n)) x‖ ≤ 1 / (n + 1)) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) :
    IsSmoothLimit punctured (fun n => rescale (s n) (V n)) fun _ => 0 := by
  have h0 {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) : IsSmoothLimit {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2}
      (fun n => rescale (s n) (V n)) fun _ => 0 := by
    refine ⟨IsVariedFamily.isOpen_shell, fun n => (contDiffOn_rescale (hs n).ne' (hV n)).mono
      fun x hx => norm_pos_iff.1 (one_half_pos.trans hx.1), contDiffOn_const, fun k => ?_⟩
    refine (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_).tendstoLocallyUniformlyOn
    filter_upwards [eventually_ge_atTop k,
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hk hn x hx
    simpa only [iteratedFDerivWithin_univ, iteratedFDeriv_fun_zero, Pi.zero_apply, dist_zero_left]
      using (hb n k hk _ (hs n) x hx.1).trans_lt hn
  refine ⟨isOpen_punctured, fun n => contDiffOn_rescale (hs n).ne' (hV n), contDiffOn_const,
    tendstoSmoothlyOn_of_locally fun x hx => ?_⟩
  have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hO := IsVariedFamily.isOpen_shell.preimage (fibreScaling ‖x.2‖⁻¹).continuous
  have h1 : IsSmoothLimit _ (fun n y => rescale (s n * ‖x.2‖) (V n) (fibreScaling ‖x.2‖⁻¹ y))
      fun _ => 0 := (h0 fun n => mul_pos (hs n) hr).comp
    (.const hO (fibreScaling ‖x.2‖⁻¹).contDiff.contDiffOn) (fun _ => mapsTo_preimage _ _)
      (mapsTo_preimage _ _)
  have h2 := h1.comp_left (g := fun B : Phase →L[ℝ] Phase =>
      (fibreScaling ‖x.2‖).comp (B.comp (fibreScaling ‖x.2‖⁻¹))) (by fun_prop)
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at h2
  refine ⟨_, _, ?_, h2, .of_forall fun n y _ => ?_⟩
  · have h3 : ‖‖x.2‖⁻¹ • x.2‖ = 1 := norm_smul_inv_norm hx
    rw [mem_preimage, mem_ofPred_eq, Compactness.fibreScaling_apply, scaleFibre, h3]
    norm_num
  · rw [← rescale_rescale]
    exact eq_rescale _ hr.ne' y

variable {K K' : ℕ → SpaceKnot} {p p' : ℕ → Space} {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
  {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}
  {C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)}

/-- The structures of the lower ends tend to `J₀`, too. -/
theorem IsNearTrivial.isSmoothLimit_lower (hC : IsNearTrivial C R J₀)
    (hJ : ∀ n, IsCylindrical (J n)) : IsSmoothLimit punctured J J₀ := by
  have h0 (n : ℕ) : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
  have h1 : TendstoSmoothlyOn univ punctured (fun n => rescale (1 / (n + 1)) (C n).acs) J₀ :=
    hC.tendsto_acs _ h0
  have h2 (n : ℕ) : ContDiffOn ℝ ∞ (rescale (1 / (n + 1)) (C n).acs) punctured :=
    contDiffOn_rescale (h0 n).ne' (C n).contDiffOn
  have h3 : ContDiffOn ℝ ∞ J₀ punctured := by
    have := h1.contDiffOn convex_univ isClosed_univ uniqueDiffOn_univ isOpen_punctured
      fun x hx => by
        obtain ⟨r, hr, hr'⟩ := Metric.isOpen_iff.1 isOpen_punctured x hx.1
        exact ⟨r, hr, .of_forall fun n => (h2 n).mono (inter_subset_left.trans hr')⟩
    rwa [inter_univ] at this
  have h4 : IsSmoothLimit punctured (fun n => rescale (1 / (n + 1)) (C n).acs) J₀ :=
    ⟨isOpen_punctured, h2, h3, h1⟩
  refine ⟨isOpen_punctured, fun n => (hJ n).contDiffOn, h3,
    tendstoSmoothlyOn_of_locally fun x hx => ?_⟩
  refine ⟨{y | y.2 ≠ 0 ∧ ‖y.2‖ < ‖x.2‖ + 1}, _, ⟨hx, lt_add_one _⟩, h4.mono
    (isOpen_punctured.inter (isOpen_lt continuous_snd.norm continuous_const)) fun y hy => hy.1, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈‖x.2‖⌉₊] with n hn y hy
  have h5 : ‖(scaleFibre (1 / (n + 1 : ℝ)) y).2‖ ≤ 2 := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg (h0 n).le, one_div_mul_eq_div,
      div_le_iff₀ (by positivity)]
    have := Nat.le_of_ceil_le hn
    linarith [hy.2]
  rw [← (hJ n).rescale_eq (h0 n) hy.1, rescale, rescale,
    hC.lower n _ (smul_ne_zero (h0 n).ne' hy.1) h5]


/-- Small changes of the structures do not change their limit. -/
theorem IsNearTrivial.tendstoAtScales_vary (hC : IsNearTrivial C R J₀)
    (hJ : ∀ n, IsCylindrical (J n)) {V A : ℕ → Phase → Phase →L[ℝ] Phase}
    (hV : ∀ s : ℕ → ℝ, (∀ n, 0 < s n) →
      IsSmoothLimit punctured (fun n => rescale (s n) (V n)) fun _ => 0)
    (hc : ∀ n, ∀ x ∈ punctured, IsContraction (J n x) (cayley (J n x) ((C n).acs x) + V n x))
    (hA : ∀ n, ∀ x ∈ punctured, A n x = uncayley (J n x) (cayley (J n x) ((C n).acs x) + V n x)) :
    TendstoAtScales A J₀ := by
  intro s hs
  have h1 := hC.isSmoothLimit_lower hJ
  have h2 : IsSmoothLimit punctured (fun n => rescale (s n) (C n).acs) J₀ :=
    ⟨isOpen_punctured, fun n => contDiffOn_rescale (hs n).ne' (C n).contDiffOn, h1.contDiffOn_lim,
      hC.tendsto_acs s hs⟩
  have hJ₀ : ∀ x ∈ punctured, (J₀ x + J₀ x).IsInvertible := fun x hx => by
    have h3 : (J₀ x).comp (J₀ x) = -ContinuousLinearMap.id ℝ Phase := tendsto_nhds_unique
      ((h1.clm_comp h1).tendsto.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
        (tendsto_const_nhds.congr fun n => ContinuousLinearMap.ext fun v =>
          ((hJ n).apply_apply x hx v).symm)
    refine isInvertible_of_injective fun v hv => ?_
    have h4 : J₀ x v = 0 := (smul_eq_zero.1 ((two_smul ℝ _).trans hv)).resolve_left two_ne_zero
    have h5 := DFunLike.congr_fun h3 v
    rw [ContinuousLinearMap.comp_apply, h4, map_zero] at h5
    exact neg_eq_zero.1 h5.symm
  choose φ hφ hφ' using fun n => exists_rescale_eq (hs n).ne'
  have hJφ (n : ℕ) {x : Phase} (hx : x ∈ punctured) : J n x = φ n (J n (scaleFibre (s n) x)) :=
    ((hJ n).rescale_eq (hs n) hx).symm.trans (hφ n _ x)
  have hsx (n : ℕ) {x : Phase} (hx : x ∈ punctured) : scaleFibre (s n) x ∈ punctured :=
    smul_ne_zero (hs n).ne' hx
  have hW (n : ℕ) {x : Phase} (hx : x ∈ punctured) : cayley (J n x) (rescale (s n) (C n).acs x) =
      φ n (cayley (J n (scaleFibre (s n) x)) ((C n).acs (scaleFibre (s n) x))) := by
    rw [hJφ n hx, hφ]
    simp only [cayley, ← ContinuousLinearMap.mul_def, map_mul, map_sub, map_add, hφ']
  have hB : IsOpen {q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) | (q.2 + q.1).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (continuous_snd.add continuous_fst)
  have hB' : IsOpen {q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) |
      (ContinuousLinearMap.id ℝ Phase - q.2).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (continuous_const.sub continuous_snd)
  have h3 (n : ℕ) : MapsTo (fun x => (J n x, rescale (s n) (C n).acs x)) punctured
      {q | (q.2 + q.1).IsInvertible} := fun x hx => by
    have h4 := (hφ' n _).2 (((hJ n).isCompatible (hsx n hx)).isInvertible_add
      ⟨(C n).apply_apply _ (hsx n hx), (C n).pairing_pos _ (hsx n hx)⟩)
    rwa [map_add, ← hJφ n hx, ← hφ] at h4
  have h4 := (IsSmoothLimit.const hB contDiffOn_cayley).comp (h1.prodMk h2) h3 hJ₀
  have h5 (n : ℕ) : MapsTo (fun x => (J n x, cayley (J n x) (rescale (s n) (C n).acs x) +
      rescale (s n) (V n) x)) punctured {q | (ContinuousLinearMap.id ℝ Phase - q.2).IsInvertible} :=
    fun x hx => by
      have h6 := (hφ' n _).2 (hc n _ (hsx n hx)).isInvertible_sub
      rwa [map_sub, map_add, ← hW n hx, ← hφ, ← ContinuousLinearMap.one_def, map_one] at h6
  have h6 := (IsSmoothLimit.const hB' contDiffOn_uncayley).comp
    (h1.prodMk ((h4.prodMk (hV s hs)).comp_left (contDiff_fst.add contDiff_snd))) h5 fun x hx => by
      rw [mem_ofPred_eq, cayley_self, add_zero, sub_zero]
      exact ⟨.refl ℝ Phase, rfl⟩
  simp only [cayley_self, add_zero, uncayley_zero] at h6
  refine h6.tendsto.congr isOpen_punctured fun n x hx => ?_
  change uncayley (J n x) _ = rescale (s n) (A n) x
  rw [hW n hx, hφ n (V n), hφ n (A n), hA n _ (hsx n hx), ← map_add, hJφ n hx]
  simp only [uncayley, ← ContinuousLinearMap.mul_def, map_mul, map_sub, map_add, hφ',
    ← ContinuousLinearMap.one_def, map_one]

end KnotContact

end

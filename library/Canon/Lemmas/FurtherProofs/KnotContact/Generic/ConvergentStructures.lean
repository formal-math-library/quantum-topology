/-
Convergent sequences of cylindrical structures.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilyUnion
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.SameTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariedStructure
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence

/-!
# Convergent sequences of cylindrical structures

If cylindrical structures converge with all derivatives, their targets and those of the limit are a
family, so curves for them have limits.  Sums of variations of one structure converge when the
coefficients do, and so do the varied structures.

## Main results

* `KnotContact.StructureTendsto.isFamily`: the family of targets.
* `KnotContact.StructureTendsto.tendstoTarget`: the targets converge.
* `KnotContact.IsVariationFamily.structureTendsto`: varied structures converge.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily cylindricalTargets TendstoTarget)

variable {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase} {R : ℝ}

/-- The targets converge. -/
theorem StructureTendsto.tendstoTarget (h : StructureTendsto R J J₀) {T : ℕ → Target} {T' : Target}
    (hT : ∀ n, T n ∈ cylindricalTargets (J n)) (hT' : T' ∈ cylindricalTargets J₀) :
    TendstoTarget T T' := by
  refine ⟨fun k => ?_, Compactness.tendstoSmoothlyOn_of_eqOn fun n => (hT n).2.trans hT'.2.symm⟩
  have key {F G : Phase → Phase →L[ℝ] Phase} (hFG : EqOn F G Compactness.punctured) {x : Phase}
      (hx : x ∈ Compactness.punctured) :
      iteratedFDerivWithin ℝ k G {x | x.2 ≠ 0} x = iteratedFDerivWithin ℝ k F univ x := by
    have h1 : iteratedFDerivWithin ℝ k F (univ ∩ Compactness.punctured) x =
        iteratedFDerivWithin ℝ k F univ x :=
      iteratedFDerivWithin_inter_open Compactness.isOpen_punctured hx
    rw [← h1, univ_inter]
    exact (iteratedFDerivWithin_congr hFG hx k).symm
  rw [inter_univ]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact Compactness.isOpen_punctured).2
    fun K hK hKc => ((h.tendsto k K hKc hK).congr (.of_forall fun n x hx => ?_)).congr_right
      fun x hx => ?_
  exacts [key (hT n).1 (hK hx), key hT'.1 (hK hx)]

theorem StructureTendsto.comp (h : StructureTendsto R J J₀) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) : StructureTendsto R (fun n => J (N n)) J₀ :=
  ⟨fun m C hC hC' U hU => hN.eventually (h.tendsto m C hC hC' U hU), fun n => h.far (N n)⟩

/-- The targets of a convergent sequence of cylindrical structures are a family. -/
theorem StructureTendsto.isFamily (h : StructureTendsto R J J₀) (hJ : ∀ n, IsCylindrical (J n))
    (hJ₀ : IsCylindrical J₀) :
    IsFamily {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)} :=
  (Compactness.isFamily_cylindricalTargets hJ₀).union
    (fun n => Compactness.isFamily_cylindricalTargets (hJ n)) fun _ _ hN hT =>
      ⟨⟨J₀, fun x => ‖x.2‖⁻¹⟩, ⟨eqOn_refl _ _, eqOn_refl _ _⟩,
        (h.comp hN.tendsto_atTop).tendstoTarget hT ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩

/-- Convergence near every point off the zero section. -/
theorem structureTendsto_of_tendstoNear
    (h : ∀ x : Phase, x.2 ≠ 0 → SmoothConvergence.TendstoNear atTop J J₀ x)
    (hR : ∀ n, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → J n x = J₀ x) : StructureTendsto R J J₀ := by
  refine ⟨fun m C hC hC' => (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hC).1
    fun U hU x hx => ?_, hR⟩
  obtain ⟨V, hV, hlim⟩ := (h x (hC' hx)).tendstoUniformlyOn_iteratedFDeriv
  refine ⟨V ∩ C, inter_mem (mem_nhdsWithin_of_mem_nhds hV) self_mem_nhdsWithin, ?_⟩
  filter_upwards [hlim m U hU] with n hn y hy
  have ho : IsOpen {x : Phase | x.2 ≠ 0} := Compactness.isOpen_punctured
  rw [iteratedFDerivWithin_of_isOpen m ho (hC' hy.2),
    iteratedFDerivWithin_of_isOpen m ho (hC' hy.2)]
  exact hn y hy.1

namespace IsVariationFamily

variable {O : Set Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase} {t : ℕ → Parameters} {t₀ : Parameters}

/-- The sums of a family of variations converge when the coefficients do. -/
theorem tendstoNear_combine (hJ : IsCylindrical J₀) (hμ : IsVariationFamily J₀ O μ)
    (ht : ∀ n, ‖t n‖ ≤ 1) (h : Tendsto t atTop (𝓝 t₀)) {x : Phase} (hx : x.2 ≠ 0) :
    SmoothConvergence.TendstoNear atTop (fun n => combine μ (t n)) (combine μ t₀) x := by
  have ht₀ : ‖t₀‖ ≤ 1 := le_of_tendsto' h.norm ht
  have h0 := fun n => hμ.isContactVariation_combine hJ (ht n)
  have h0' := hμ.isContactVariation_combine hJ ht₀
  set V : Set Phase := {x | 1 / 2 < ‖x.2‖ ∧ ‖x.2‖ < 2} with hV
  have hVo : IsOpen V := (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hV0 : V ⊆ {x | x.2 ≠ 0} := fun x hx hx0 => by
    have := hx.1
    rw [hx0, norm_zero] at this
    linarith
  have key {x : Phase} (hx : x ∈ V) :
      SmoothConvergence.TendstoNear atTop (fun n => combine μ (t n)) (combine μ t₀) x := by
    refine ⟨V, hVo, hx, .of_forall fun n => (h0 n).contDiffOn.mono hV0, h0'.contDiffOn.mono hV0,
      fun k j _ ε hε => ?_⟩
    obtain ⟨C, hC⟩ := hμ.hasUniformDerivBounds_combine.2 j le_top
    have h1 : Tendsto (fun n => ‖t n - t₀‖ * C) atTop (𝓝 0) := by
      simpa using (tendsto_iff_norm_sub_tendsto_zero.1 h).mul_const C
    filter_upwards [h1.eventually_lt_const hε] with n hn y hy
    set s : Parameters := ‖t n - t₀‖⁻¹ • (t n - t₀) with hs
    have hs1 : ‖s‖ ≤ 1 := by
      rw [hs, norm_smul, norm_inv, norm_norm]
      exact inv_mul_le_one
    have hs2 : ‖t n - t₀‖ • s = t n - t₀ := by
      rcases eq_or_ne (t n - t₀) 0 with h2 | h2
      · simp [h2]
      · exact smul_inv_smul₀ (norm_ne_zero_iff.2 h2) _
    have h2 : combine μ (t n) - combine μ t₀ =ᶠ[𝓝 y] ‖t n - t₀‖ • combine μ s := by
      filter_upwards [hVo.mem_nhds hy] with z hz
      have h3 := hμ.combine_add t₀ (t n - t₀) (hV0 hz)
      rw [add_sub_cancel] at h3
      rw [Pi.sub_apply, Pi.smul_apply, h3, add_sub_cancel_left, ← combine_smul, hs2]
    have h3 := (hμ.isContactVariation_combine hJ hs1).contDiffOn.contDiffAt
      (Compactness.isOpen_punctured.mem_nhds (hV0 hy))
    rw [(h2.iteratedFDeriv ℝ j).eq_of_nhds,
      iteratedFDeriv_const_smul_apply (h3.of_le (by exact_mod_cast le_top)), norm_smul, norm_norm]
    refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans_lt hn
    have h4 := hC ⟨s, by simpa using hs1⟩ y hy
    rwa [iteratedFDerivWithin_of_isOpen j hVo hy] at h4
  -- translate `x` to a covector of length one
  set c : ℝ := ‖x.2‖⁻¹ with hc
  have hc0 : 0 < c := inv_pos.2 (norm_pos_iff.2 hx)
  have hcx : ‖(scaleFibre c x).2‖ = 1 := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc0.le, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  have h1 : SmoothConvergence.TendstoNear atTop (fun n => combine μ (t n)) (combine μ t₀)
      (Compactness.fibreScaling c x) := key (x := scaleFibre c x) ⟨by rw [hcx]; norm_num, by
        rw [hcx]; norm_num⟩
  have h2 := ((h1.comp_right isOpen_univ (mem_univ x)
    (Compactness.fibreScaling c).contDiff.contDiffOn).comp isOpen_univ
      (Φ := fun B : Phase →L[ℝ] Phase => (Compactness.fibreScaling c⁻¹).comp
        (B.comp (Compactness.fibreScaling c))) (by fun_prop) (mem_univ _))
  have h3 {W : Phase → Phase →L[ℝ] Phase} (hW : IsContactVariation J₀ W) : EqOn W
      ((fun B : Phase →L[ℝ] Phase => (Compactness.fibreScaling c⁻¹).comp
        (B.comp (Compactness.fibreScaling c))) ∘ (W ∘ Compactness.fibreScaling c))
          {x | x.2 ≠ 0} := fun y hy => ContinuousLinearMap.ext fun v => by
    show W y v = scaleFibre c⁻¹ (W (scaleFibre c y) (scaleFibre c v))
    rw [hW.apply_scale y c hy hc0 v, Compactness.scaleFibre_inv_scaleFibre hc0.ne']
  exact h2.congr (Compactness.isOpen_punctured.mem_nhds hx) (.of_forall fun n => h3 (h0 n)) (h3 h0')

/-- Varied structures converge when the coefficients do. -/
theorem structureTendsto (hJ : IsCylindrical J₀) (hμ : IsVariationFamily J₀ O μ)
    (hO : ∀ x ∈ O, ‖x.1‖ < R) (ht : ∀ n, ‖t n‖ ≤ 1) (h : Tendsto t atTop (𝓝 t₀)) :
    StructureTendsto R (fun n => vary J₀ (combine μ (t n))) (vary J₀ (combine μ t₀)) := by
  refine structureTendsto_of_tendstoNear (fun x hx => ?_) fun n x hx hR => ?_
  · have h1 := ((hμ.isContactVariation_combine hJ (le_of_tendsto' h.norm ht)).isContraction hJ
      hx).isInvertible_sub
    have ho : IsOpen {p : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) |
        (ContinuousLinearMap.id ℝ Phase - p.2).IsInvertible} :=
      ContinuousLinearEquiv.isOpen.preimage (continuous_const.sub continuous_snd)
    refine ((SmoothConvergence.tendstoNear_const Compactness.isOpen_punctured hx
      hJ.contDiffOn).prodMk (hμ.tendstoNear_combine hJ ht h hx)).comp ho
        (Φ := fun p => uncayley p.1 p.2) (fun p ⟨e, he⟩ => ContDiffAt.contDiffWithinAt ?_) h1
    have h2 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (ContinuousLinearMap.id ℝ Phase - p.2) :=
      he ▸ contDiffAt_map_inverse e
    exact (h2.comp p (contDiffAt_const.sub contDiffAt_snd)).clm_comp
      ((contDiffAt_const.add contDiffAt_snd).clm_comp contDiffAt_fst)
  · have h1 : x ∉ O := fun h => (hO x h).not_ge hR
    rw [vary, vary, hμ.combine_eq_zero _ hx h1, hμ.combine_eq_zero _ hx h1]

end IsVariationFamily

end KnotContact

end

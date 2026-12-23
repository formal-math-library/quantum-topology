/-
Square roots in complex line bundles.
-/
import Canon.Manifold.SpinCovering
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.VectorBundle.Basic

/-!
# Square roots in line bundles

On a complex line bundle let `q` be a continuous function which is quadratic and without zeros on
the nonzero vectors of the lines.  The vectors with `q w = 1` form a double cover of the base.  So
over a simply connected base there is a continuous section on which `q` is one.  The model of the
lines is any vector space with a coordinate.

## Main results

* `FurtherTheory.SkeinFloer.isDoubleCovering_quadratic`
* `FurtherTheory.SkeinFloer.exists_section_quadratic`
-/

open Bundle Topology Set

noncomputable section

namespace FurtherTheory.SkeinFloer

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (χ : F ≃L[ℂ] ℂ) {B : Type*}
  [TopologicalSpace B] {W : B → Type*} [∀ b, AddCommGroup (W b)] [∀ b, Module ℂ (W b)]
  [∀ b, TopologicalSpace (W b)] [TopologicalSpace (TotalSpace F W)] [FiberBundle F W]
  [VectorBundle ℂ F W] {q : TotalSpace F W → ℂ}

/-- Near each point the coordinate of the line can be rescaled so that `q` becomes the square. -/
theorem exists_scale_quadratic (hq : Continuous q)
    (hsq : ∀ b (c : ℂ) (w : W b), q ⟨b, c • w⟩ = c ^ 2 * q ⟨b, w⟩)
    (h0 : ∀ b (w : W b), w ≠ 0 → q ⟨b, w⟩ ≠ 0) (b₀ : B) :
    ∃ N, IsOpen N ∧ b₀ ∈ N ∧ N ⊆ (trivializationAt F W b₀).baseSet ∧ ∃ c : B → ℂ,
      ContinuousOn c N ∧ ∀ b ∈ N, c b ≠ 0 ∧ ∀ y : F,
        q ⟨b, (trivializationAt F W b₀).symm b y⟩ = (χ y / c b) ^ 2 := by
  set e := trivializationAt F W b₀
  have hb₀ : b₀ ∈ e.baseSet := mem_baseSet_trivializationAt F W b₀
  let h : B → ℂ := fun b => q ⟨b, e.symm b (χ.symm 1)⟩
  have hh : ContinuousOn h e.baseSet := hq.comp_continuousOn (e.continuousOn_symm.comp
    (f := fun b => (b, χ.symm 1)) (Continuous.continuousOn (by fun_prop)) fun b hb => ⟨hb, trivial⟩)
  have hlin : ∀ b ∈ e.baseSet, ∀ y : F, e.symm b y = χ y • e.symm b (χ.symm 1) := fun b hb y => by
    rw [← e.coe_symmₗ (R := ℂ) hb, ← map_smul, ← map_smul, smul_eq_mul, mul_one,
      χ.symm_apply_apply]
  have hne : ∀ b ∈ e.baseSet, h b ≠ 0 := fun b hb => h0 b _ fun hz => by
    have h1 := e.apply_mk_symm hb (χ.symm 1)
    rw [hz, ← zero_smul ℂ (e.symm b (χ.symm 1)), ← map_zero χ, ← hlin b hb,
      e.apply_mk_symm hb] at h1
    exact zero_ne_one (χ.symm.injective ((map_zero χ.symm).trans (congrArg Prod.snd h1)))
  have hu : ContinuousOn (fun b => h b / h b₀) e.baseSet := hh.div_const _
  obtain ⟨z₀, hz₀⟩ : ∃ z : ℂ, z ^ 2 = h b₀ := ⟨_, Complex.cpow_nat_inv_pow (h b₀) two_ne_zero⟩
  have hz0 : z₀ ≠ 0 := fun hz => hne b₀ hb₀ (by rw [← hz₀, hz]; norm_num)
  refine ⟨_, hu.isOpen_inter_preimage e.open_baseSet Complex.isOpen_slitPlane,
    ⟨hb₀, by simp [div_self (hne b₀ hb₀)]⟩, inter_subset_left,
    fun b => ((h b / h b₀) ^ ((2 : ℕ) : ℂ)⁻¹ * z₀)⁻¹, ?_, fun b hb => ?_⟩
  · refine ContinuousOn.inv₀ ((ContinuousOn.cpow (hu.mono inter_subset_left) continuousOn_const
      fun b hb => hb.2).mul continuousOn_const) fun b hb => mul_ne_zero (fun hz => ?_) hz0
    have := Complex.cpow_nat_inv_pow (h b / h b₀) two_ne_zero
    rw [hz] at this
    exact div_ne_zero (hne b hb.1) (hne b₀ hb₀) (by rw [← this]; norm_num)
  · have h2 := Complex.cpow_nat_inv_pow (h b / h b₀) two_ne_zero
    have h3 : ((h b / h b₀) ^ ((2 : ℕ) : ℂ)⁻¹ * z₀) ^ 2 = h b := by
      rw [mul_pow, h2, hz₀, div_mul_cancel₀ _ (hne b₀ hb₀)]
    refine ⟨inv_ne_zero fun hz => hne b hb.1 (by rw [← h3, hz]; norm_num), fun y => ?_⟩
    rw [hlin b hb.1, hsq, div_inv_eq_mul, mul_pow, h3]

include χ in
/-- **Double covers of square roots.** -/
theorem isDoubleCovering_quadratic (hq : Continuous q)
    (hsq : ∀ b (c : ℂ) (w : W b), q ⟨b, c • w⟩ = c ^ 2 * q ⟨b, w⟩)
    (h0 : ∀ b (w : W b), w ≠ 0 → q ⟨b, w⟩ ≠ 0) :
    IsDoubleCovering fun w : {w : TotalSpace F W // q w = 1} => w.1.proj := by
  have hpair : {z : ℂ | z ^ 2 = 1} = {1, -1} := ext fun z => by simp
  have : Finite ↥{z : ℂ | z ^ 2 = 1} := by rw [hpair]; infer_instance
  have key : ∀ b₀ : B, IsEvenlyCovered (fun w : {w : TotalSpace F W // q w = 1} => w.1.proj) b₀
      ↥{z : ℂ | z ^ 2 = 1} := by
    intro b₀
    obtain ⟨N, hN, hb₀, hNe, c, hc, hcq⟩ := exists_scale_quadratic χ hq hsq h0 b₀
    set e := trivializationAt F W b₀
    have hp : Continuous fun w : {w : TotalSpace F W // q w = 1} => w.1.proj :=
      (FiberBundle.continuous_proj F W).comp continuous_subtype_val
    refine ⟨inferInstance, N, hb₀, hN, hN.preimage hp, ⟨⟨fun w => (⟨w.1.1.proj, w.2⟩,
      ⟨χ (e w.1.1).2 / c w.1.1.proj, ?_⟩), fun x => ⟨⟨⟨x.1.1, e.symm x.1.1
        (χ.symm (x.2 * c x.1.1))⟩, ?_⟩, x.1.2⟩, ?_, ?_⟩, ?_, ?_⟩, fun _ => rfl⟩
    · show (χ (e w.1.1).2 / c w.1.1.proj) ^ 2 = 1
      rw [← (hcq _ w.2).2, e.symm_proj_apply _ (hNe w.2)]
      exact w.1.2
    · rw [(hcq _ x.1.2).2, χ.apply_symm_apply, mul_div_cancel_right₀ _ (hcq _ x.1.2).1]
      exact x.2.2
    · refine fun w => Subtype.ext (Subtype.ext ?_)
      show (⟨w.1.1.proj, e.symm w.1.1.proj (χ.symm (χ (e w.1.1).2 / c w.1.1.proj *
        c w.1.1.proj))⟩ : TotalSpace F W) = w.1.1
      rw [div_mul_cancel₀ _ (hcq _ w.2).1, χ.symm_apply_apply, e.symm_proj_apply _ (hNe w.2)]
    · refine fun x => Prod.ext rfl (Subtype.ext ?_)
      show χ (e ⟨x.1.1, e.symm x.1.1 (χ.symm (x.2.1 * c x.1.1))⟩).2 / c x.1.1 = x.2.1
      rw [e.apply_mk_symm (hNe x.1.2), χ.apply_symm_apply,
        mul_div_cancel_right₀ _ (hcq _ x.1.2).1]
    · refine ((hp.comp continuous_subtype_val).subtype_mk _).prodMk
        (Continuous.subtype_mk (Continuous.div ?_ ?_ ?_) _)
      · exact χ.continuous.comp (continuous_snd.comp (e.continuousOn.comp_continuous (by fun_prop)
          fun w => e.mem_source.2 (hNe w.2)))
      · exact hc.comp_continuous (hp.comp continuous_subtype_val) fun w => w.2
      · exact fun w => (hcq _ w.2).1
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      refine e.continuousOn_symm.comp_continuous (f := fun x : N × ↥{z : ℂ | z ^ 2 = 1} =>
        (x.1.1, χ.symm (x.2.1 * c x.1.1))) ?_ fun x => ⟨hNe x.1.2, trivial⟩
      exact (by fun_prop : Continuous fun x : N × ↥{z : ℂ | z ^ 2 = 1} => x.1.1).prodMk
        (χ.symm.continuous.comp ((by fun_prop : Continuous fun x : N × ↥{z : ℂ | z ^ 2 = 1} =>
          x.2.1).mul (hc.comp_continuous (by fun_prop) fun x => x.1.2)))
  refine ⟨fun b => (key b).to_isEvenlyCovered_preimage, fun b => ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (key b).fiberHomeomorph.toEquiv, hpair,
    Nat.card_coe_set_eq, ncard_pair (by norm_num)]

include χ in
/-- **Square roots over simply connected spaces.** -/
theorem exists_section_quadratic [SimplyConnectedSpace B] [LocallyPathConnectedSpace B]
    (hq : Continuous q) (hsq : ∀ b (c : ℂ) (w : W b), q ⟨b, c • w⟩ = c ^ 2 * q ⟨b, w⟩)
    (h0 : ∀ b (w : W b), w ≠ 0 → q ⟨b, w⟩ ≠ 0) :
    ∃ s : ∀ b, W b, (Continuous fun b => (⟨b, s b⟩ : TotalSpace F W)) ∧ ∀ b, q ⟨b, s b⟩ = 1 := by
  obtain ⟨hcov, hcard⟩ := isDoubleCovering_quadratic χ hq hsq h0
  obtain ⟨b₀⟩ : Nonempty B := inferInstance
  obtain ⟨w₀, hw₀⟩ := nonempty_of_ncard_ne_zero (by rw [hcard b₀]; norm_num :
    ((fun w : {w : TotalSpace F W // q w = 1} => w.1.proj) ⁻¹' {b₀}).ncard ≠ 0)
  obtain ⟨r, ⟨-, hr⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id B)
    (a₀ := b₀) (e₀ := w₀) hw₀
  have hr' : ∀ b, (r b).1.proj = b := fun b => congrFun hr b
  have hmk : ∀ b, (⟨b, hr' b ▸ (r b).1.snd⟩ : TotalSpace F W) = (r b).1 := fun b => by
    have h : ∀ (z : TotalSpace F W) (hz : z.proj = b), (⟨b, hz ▸ z.snd⟩ : TotalSpace F W) = z := by
      rintro z rfl
      rfl
    exact h _ _
  refine ⟨fun b => hr' b ▸ (r b).1.snd, ?_, fun b => ?_⟩
  · simp only [hmk]
    exact continuous_subtype_val.comp r.continuous
  · rw [hmk]
    exact (r b).2

end FurtherTheory.SkeinFloer

end

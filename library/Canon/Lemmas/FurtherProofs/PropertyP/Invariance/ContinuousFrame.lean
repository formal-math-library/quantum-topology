import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Relative
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The kernel changes continuously with the operator

* `FurtherProofs.PropertyP.Invariance.IsRegular`: the operator is onto with a kernel of
  dimension one.
* `FurtherProofs.PropertyP.Invariance.IsRegular.exists_smul_eq`: the kernel is spanned by any of
  its non-zero vectors.
* `FurtherProofs.PropertyP.Invariance.prod_eq_add`: another functional changes the bordered
  operator by one of rank one.
* `FurtherProofs.PropertyP.Invariance.IsRegular.isInvertible`: a functional which does not vanish
  on the kernel borders the operator to an invertible one.
* `FurtherProofs.PropertyP.Invariance.IsRegular.exists_continuousAt`: the kernel changes
  continuously with the operator.
-/

open Filter Topology Module

namespace FurtherProofs.PropertyP.Invariance

variable {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Regular

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {L : X →L[ℝ] F} {l : X →L[ℝ] ℝ}
  {k : X}

/-- The operator is onto with a kernel of dimension one. -/
def IsRegular (L : X →L[ℝ] F) : Prop := Function.Surjective L ∧ finrank ℝ L.ker = 1

/-- The kernel is spanned by any of its non-zero vectors. -/
theorem IsRegular.exists_smul_eq (h : IsRegular L) {w : X} (hk : L k = 0) (hk0 : k ≠ 0)
    (hw : L w = 0) : ∃ c : ℝ, w = c • k := by
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h.2
  obtain ⟨c, hc⟩ := hv ⟨w, hw⟩
  obtain ⟨d, hd⟩ := hv ⟨k, hk⟩
  have hc' : c • (v : X) = w := congrArg Subtype.val hc
  have hd' : d • (v : X) = k := congrArg Subtype.val hd
  have hd0 : d ≠ 0 := fun h0 => hk0 (by rw [← hd', h0, zero_smul])
  exact ⟨c * d⁻¹, by rw [← hd', smul_smul, mul_assoc, inv_mul_cancel₀ hd0, mul_one, hc']⟩

theorem prod_eq_add (L : X →L[ℝ] F) (l l' : X →L[ℝ] ℝ) :
    L.prod l' = L.prod l + (l' - l).smulRight ((0, 1) : F × ℝ) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp

variable [CompleteSpace X] [CompleteSpace F]

/-- A functional which does not vanish on the kernel borders the operator to an invertible one. -/
theorem IsRegular.isInvertible (h : IsRegular L) (hk : L k = 0) (hl : l k ≠ 0) :
    (L.prod l).IsInvertible := by
  have hk0 : k ≠ 0 := fun h0 => hl (by rw [h0, map_zero])
  have hinj : Function.Injective (L.prod l) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (L w, l w) = 0 from hw)
    obtain ⟨c, rfl⟩ := h.exists_smul_eq hk hk0 h1
    rw [map_smul, smul_eq_mul] at h2
    rw [(mul_eq_zero.1 h2).resolve_right hl, zero_smul]
  have hsurj : Function.Surjective (L.prod l) := by
    rintro ⟨y, r⟩
    obtain ⟨w, hw⟩ := h.1 y
    refine ⟨w + ((r - l w) / l k) • k, Prod.ext ?_ ?_⟩
    · show L _ = y
      rw [map_add, map_smul, hk, smul_zero, add_zero, hw]
    · show l _ = r
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hl]
      exact add_sub_cancel _ _
  exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 hinj) (LinearMap.range_eq_top.2 hsurj),
    ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- **The kernel changes continuously with the operator.** -/
theorem IsRegular.exists_continuousAt (h : IsRegular L) (hk : L k = 0) (hl : l k ≠ 0) :
    ∃ v : (X →L[ℝ] F) → X, ContinuousAt v L ∧ v L = k ∧
      ∀ᶠ L' in 𝓝 L, L' (v L') = 0 ∧ l (v L') = l k := by
  have hinv := h.isInvertible hk hl
  have hcont : Continuous fun L' : X →L[ℝ] F => L'.prod l := by
    have h1 : Continuous fun L' : X →L[ℝ] F =>
        .inl ℝ F ℝ ∘L L' + (0 : X →L[ℝ] F).prod l := by
      fun_prop
    exact h1.congr fun L' => ContinuousLinearMap.ext fun x => by simp
  obtain ⟨e, he⟩ := id hinv
  have hcinv : ContinuousAt ContinuousLinearMap.inverse (L.prod l) := by
    rw [← he]
    exact (contDiffAt_map_inverse (n := 0) e).continuousAt
  refine ⟨fun L' => (L'.prod l).inverse (0, l k),
    (hcinv.comp_of_eq hcont.continuousAt rfl).clm_apply continuousAt_const, ?_, ?_⟩
  · refine hinv.injective ?_
    rw [hinv.self_apply_inverse, ContinuousLinearMap.prod_apply, hk]
  · filter_upwards [hcont.continuousAt.eventually hinv.eventually_nhds] with L' h3
    exact Prod.mk.inj (h3.self_apply_inverse (0, l k))

end Regular

end FurtherProofs.PropertyP.Invariance

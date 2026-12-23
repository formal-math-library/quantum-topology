/-
Heights of the complement of a tube from heights of the two parts.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Slit.Proofs.Relative
import Canon.Lemmas.FurtherProofs.ContactClass.TubeSide.Proofs.Normal
import Canon.Lemmas.FurtherProofs.SmallFacts.Proofs.ScaledFunction

/-!
# The two parts joined

A surface in a closed three-manifold bounds a side that contains a tube.  A low height between the
tube and the surface, and a function that leaves the surface on the other side and has no low
critical points there, are joined to a height of the complement of the tube.

## Main results

* `FurtherProofs.ContactClass.exists_isSideHeight_of_rise`: a function that rises at the edge of
  the tube is made normal there.
* `FurtherProofs.ContactClass.IsLowHeight.exists_isSideHeight`: the two parts joined.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.ContactClass

open Canon HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {k h f w G : M → ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point where a function rises is not critical. -/
private theorem not_isCriticalPoint {F : M → ℝ} {x : M} {v : TangentSpace (𝓡 3) x}
    (hv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F x v) : ¬IsCriticalPoint (𝓡 3) F x := fun hc =>
  hv.ne' (DFunLike.congr_fun hc.2 v)

/-- A function that rises at the edge of a tube is made normal there. -/
theorem exists_isSideHeight_of_rise [CompactSpace M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hneg : ∀ x, k x = 0 → G x < 0)
    (hin : ∀ x, k x = 0 → ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x v)
    (hcrit : ∀ x, 0 < k x → IsCriticalPoint (𝓡 3) G x →
      IsNondegenerateCriticalPoint (𝓡 3) G x ∧ G x ≠ 0 ∧ (G x < 0 ↔ IsLowCritical G x)) :
    ∃ F, IsSideHeight k (fun x => k x - 1) F ∧ ∀ x, 0 < k x → (F x < 0 ↔ G x < 0) := by
  -- a small multiple of the function
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  let c : ℝ := (4 * (|B| + 1))⁻¹
  have hc : 0 < c := by positivity
  have hcG : ∀ x, |c * G x| < 1 / 4 := fun x => by
    have h1 : |G x| < |B| + 1 := by
      have := hB x (mem_univ x)
      rw [Real.norm_eq_abs] at this
      exact lt_add_of_le_of_pos (this.trans (le_abs_self B)) zero_lt_one
    have h2 : c * (|B| + 1) = 1 / 4 := by simp only [c]; field_simp
    rw [abs_mul, abs_of_pos hc, ← h2]
    exact mul_lt_mul_of_pos_left h1 hc
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => c * G x := contMDiff_const.mul hG
  have hcd : ∀ x v, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => c * G x) x v =
      c * differential (𝓡 3) 𝓘(ℝ, ℝ) G x v := fun x v =>
    DFunLike.congr_fun ((hG.mdifferentiable (by simp) x).hasMFDerivAt.const_smul c).mfderiv v
  have hkd : ∀ x, differential (𝓡 3) 𝓘(ℝ, ℝ) (fun x => k x - 1) x =
      differential (𝓡 3) 𝓘(ℝ, ℝ) k x := fun x =>
    (isCritical_congr_const_add (c := -1) hk (.of_forall fun y => by ring)).1
  have hkn : ∀ x v, differential (𝓡 3) 𝓘(ℝ, ℝ) (-k) x v = -differential (𝓡 3) 𝓘(ℝ, ℝ) k x v :=
    fun x v => by
      rw [differential, mfderiv_neg]
      rfl
  -- a band at the edge
  obtain ⟨γ, hγ, hband⟩ := exists_forall_abs_le hk.continuous ((isOpen_exists_rise hk.neg hG).inter
    (isOpen_lt hG.continuous continuous_const)) fun x hx => ⟨(hin x hx).imp fun v hv =>
      ⟨(hkn x v).symm ▸ neg_neg_of_pos hv.1, hv.2⟩, hneg x hx⟩
  let β : ℝ := min γ (1 / 2)
  have hβ : 0 < β := lt_min hγ one_half_pos
  have hβ1 : β ≤ 1 / 2 := min_le_right _ _
  obtain ⟨F, hF, hF1, hF2, hF3⟩ := exists_join hk (hk.sub contMDiff_const) hcs
    (f := fun x => k x - 1) (half_lt_self hβ) fun x _ h2 => by linarith [(abs_lt.1 (hcG x)).1]
  have hγx : ∀ x, 0 < k x → k x ≤ β → (∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) (-k) x v < 0 ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x v) ∧ G x < 0 := fun x h1 h2 =>
    hband x (abs_le.2
        ⟨neg_le_iff_add_nonneg.2 (add_nonneg h1.le hγ.le), h2.trans (min_le_left _ _)⟩)
  have hcneg : ∀ x, c * G x < 0 ↔ G x < 0 := fun x =>
    ⟨fun h => neg_of_mul_neg_right h hc.le, mul_neg_of_pos_of_neg hc⟩
  have hlt : ∀ x, 0 < k x → IsCriticalPoint (𝓡 3) F x → β < k x := fun x hx hcx => by
    by_contra! hβx
    obtain ⟨⟨v, hv, hGv⟩, -⟩ := hγx x hx hβx
    rw [hkn, Left.neg_neg_iff] at hv
    refine not_isCriticalPoint (v := v) ?_ hcx
    rcases lt_or_ge (k x) (β / 2) with h1 | h1
    · have h2 : F =ᶠ[𝓝 x] fun y => k y - 1 :=
        (hk.continuous.continuousAt.eventually_lt_const h1).mono fun y hy => hF1 y hy.le
      have h3 : differential (𝓡 3) 𝓘(ℝ, ℝ) F x = differential (𝓡 3) 𝓘(ℝ, ℝ) (fun y => k y - 1) x :=
        h2.mfderiv_eq
      rwa [h3, hkd]
    · exact (hF3 x h1 hβx).2.2 v hv (by rwa [hkd]) (by rw [hcd]; exact mul_pos hc hGv)
  have hfar : ∀ x, 0 < k x → IsCriticalPoint (𝓡 3) F x →
      IsNondegenerateCriticalPoint (𝓡 3) F x ∧ F x ≠ 0 ∧ (F x < 0 ↔ IsLowCritical F x) := by
    intro x hx hcx
    have h1 := hlt x hx hcx
    have h2 : F =ᶠ[𝓝 x] fun y => 0 + c * G y :=
      (hk.continuous.continuousAt.eventually_const_lt h1).mono fun y hy =>
        (hF2 y hy.le).trans (zero_add _).symm
    have hGx := hG.mdifferentiable (by simp) x
    obtain ⟨h4, h5, h6⟩ := hcrit x hx (((isCriticalPoint_iff_of_eventuallyEq h2).trans
      (isCriticalPoint_affine_iff hGx 0 hc.ne')).1 hcx)
    refine ⟨(isNondegenerateCriticalPoint_affine h4 0 hc.ne').congr_of_eventuallyEq h2, ?_, ?_⟩
    · exact (hF2 x h1.le).trans_ne (mul_ne_zero hc.ne' h5)
    · rw [(isCritical_congr_const_add hcs h2).2.2.2,
        SmallFacts.isLowCritical_const_mul_iff hGx hc, ← h6, hF2 x h1.le, hcneg]
  refine ⟨F, ⟨hF, ?_, fun x hx => ?_, fun x hx hcx => (hfar x hx hcx).1,
    fun x hx hcx => (hfar x hx hcx).2.1, fun x hx hcx => (hfar x hx hcx).2.2⟩, fun x hx => ?_⟩
  · filter_upwards [(isOpen_lt hk.continuous continuous_const).mem_nhdsSet.2
      (fun x hx => (mem_ofPred.1 hx).trans_lt (half_pos hβ))] with x hx
    exact hF1 x (le_of_lt hx)
  · have h1 := abs_lt.1 (hcG x)
    rcases le_total (k x) (β / 2) with h2 | h2
    · rw [hF1 x h2, abs_lt]
      constructor <;> linarith
    · rcases le_total (k x) β with h3 | h3
      · have h4 := hF3 x h2 h3
        exact abs_lt.2 ⟨by linarith [h4.1], by linarith [h4.2.1]⟩
      · rw [hF2 x h3]
        exact (hcG x).trans_le (by norm_num)
  · rcases le_total β (k x) with h3 | h3
    · rw [hF2 x h3, hcneg]
    · have h4 := (hγx x hx h3).2
      refine iff_of_true ?_ h4
      rcases le_total (k x) (β / 2) with h2 | h2
      · rw [hF1 x h2]
        linarith
      · exact (hF3 x h2 h3).2.1.trans_lt ((hcneg x).2 h4)

/-- **The two parts joined.** -/
theorem IsLowHeight.exists_isSideHeight [CompactSpace M] (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hkh : ∀ x, k x ≤ 0 → 0 < h x) (hf : IsLowHeight k h f)
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ w)
    (hwh : ∀ x, h x = 0 → ∃ v, differential (𝓡 3) 𝓘(ℝ, ℝ) h x v < 0 ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) w x v)
    (hwc : ∀ x, h x < 0 → IsCriticalPoint (𝓡 3) w x →
      IsNondegenerateCriticalPoint (𝓡 3) w x ∧ ¬IsLowCritical w x) :
    ∃ F, IsSideHeight k (fun x => k x - 1) F ∧ ∀ x, 0 < k x → (F x < 0 ↔ 0 < h x) := by
  obtain ⟨f₁, hf₁, hneg, ε, hε, hfh⟩ := hf.exists_eq_neg hk hh hkh
  have hhn : ∀ x v, differential (𝓡 3) 𝓘(ℝ, ℝ) (-h) x v = -differential (𝓡 3) 𝓘(ℝ, ℝ) h x v :=
    fun x v => by
      rw [differential, mfderiv_neg]
      rfl
  -- a band beyond the surface
  obtain ⟨γ, hγ, hband⟩ := exists_forall_abs_le hh.continuous (isOpen_exists_rise hh hw) hwh
  let β : ℝ := min γ ε
  have hβ : 0 < β := lt_min hγ hε
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (f := fun x => |w x| + |h x|)
    (hw.continuous.abs.add hh.continuous.abs).continuousOn
  have hB' : ∀ x, |h x| < B + 1 + w x := fun x => by
    have := (le_abs_self _).trans (hB x (mem_univ x))
    linarith [neg_abs_le (w x)]
  have hws : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => B + 1 + w x := contMDiff_const.add hw
  have hfe : ∀ x, h x ≤ 0 → f₁ =ᶠ[𝓝 x] -h := fun x hx =>
    (hh.continuous.continuousAt.eventually_lt_const (hx.trans_lt hε)).mono fun y hy => hfh y hy.le
  obtain ⟨G, hG, hG1, hG2, hG3⟩ := exists_join hh.neg hf₁.contMDiff hws (half_lt_self hβ)
    fun x h1 h2 => by
      rw [hfh x (by linarith)]
      exact (neg_le.2 (neg_abs_le (h x))).trans (hB' x).le
  have hGf : ∀ x, -h x < β / 2 → G =ᶠ[𝓝 x] fun y => 0 + f₁ y := fun x hx =>
    (hh.continuous.neg.continuousAt.eventually_lt_const hx).mono fun y hy =>
      (hG1 y hy.le).trans (zero_add _).symm
  have hG0 : ∀ x, 0 ≤ h x → G x = f₁ x := fun x hx => hG1 x
      (neg_le_iff_add_nonneg.2 (add_nonneg (div_nonneg hβ.le zero_le_two) hx))
  have hGpos : ∀ x, h x < 0 → 0 < G x := fun x hx => by
    have h1 : 0 < f₁ x := by
      rw [hfh x (hx.le.trans hε.le)]
      exact neg_pos.2 hx
    rcases le_total (-h x) (β / 2) with h2 | h2
    · rwa [hG1 x h2]
    · rcases le_total (-h x) β with h3 | h3
      · exact h1.trans_le (hG3 x h2 h3).1
      · rw [hG2 x h3]
        exact (abs_nonneg _).trans_lt (hB' x)
  have hcrit : ∀ x, 0 < k x → IsCriticalPoint (𝓡 3) G x →
      IsNondegenerateCriticalPoint (𝓡 3) G x ∧ G x ≠ 0 ∧ (G x < 0 ↔ IsLowCritical G x) := by
    intro x hkx hcx
    rcases lt_trichotomy (h x) 0 with h1 | h1 | h1
    · have h2 : β < -h x := by
        by_contra! h2
        obtain ⟨v, hv, hwv⟩ := hband x (abs_le.2
            ⟨neg_le.2 (h2.trans (min_le_left γ ε)), h1.le.trans hγ.le⟩)
        have hfv : 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f₁ x v := by
          rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f₁ x = _ from (hfe x h1.le).mfderiv_eq]
          exact (hhn x v).symm ▸ neg_pos.2 hv
        refine not_isCriticalPoint (v := v) ?_ hcx
        rcases lt_or_ge (-h x) (β / 2) with h3 | h3
        · rwa [(isCritical_congr_const_add hf₁.contMDiff (hGf x h3)).1]
        · refine (hG3 x h3 h2).2.2 v ((hhn x v).symm ▸ neg_pos.2 hv) hfv ?_
          rwa [(isCritical_congr_const_add (c := B + 1) hw (.of_forall fun y => rfl)).1]
      have h3 : G =ᶠ[𝓝 x] fun y => B + 1 + w y :=
        (hh.continuous.neg.continuousAt.eventually_const_lt h2).mono fun y hy => hG2 y hy.le
      obtain ⟨-, h4, h5, h6⟩ := isCritical_congr_const_add hw h3
      obtain ⟨h7, h8⟩ := hwc x h1 (h4.1 hcx)
      exact ⟨h5 h7, (hGpos x h1).ne', iff_of_false (hGpos x h1).not_gt fun h => h8 (h6.1 h)⟩
    · obtain ⟨v, -, hv⟩ := hf₁.exists_outer x h1
      rw [← (isCritical_congr_const_add hf₁.contMDiff (hGf x (by linarith))).1] at hv
      exact absurd hcx (not_isCriticalPoint hv)
    · obtain ⟨-, h2, h3, h4⟩ := isCritical_congr_const_add hf₁.contMDiff (hGf x
        (neg_lt_iff_pos_add.2 (add_pos (div_pos hβ zero_lt_two) h1)))
      obtain ⟨h5, h6⟩ := hf₁.isLow x hkx h1 (h2.1 hcx)
      have h7 : G x < 0 := hG0 x h1.le ▸ hneg x h1
      exact ⟨h3 h5, h7.ne, iff_of_true h7 (h4.2 h6)⟩
  have hin : ∀ x, k x = 0 → ∃ v, 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x v ∧
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) G x v := fun x hx => by
    have h1 := hkh x hx.le
    rw [(isCritical_congr_const_add hf₁.contMDiff (hGf x
        (neg_lt_iff_pos_add.2 (add_pos (div_pos hβ zero_lt_two) h1)))).1]
    exact hf₁.exists_inner x hx
  obtain ⟨F, hF, hFG⟩ := exists_isSideHeight_of_rise hk hG
    (fun x hx => hG0 x (hkh x hx.le).le ▸ hneg x (hkh x hx.le)) hin hcrit
  refine ⟨F, hF, fun x hx => (hFG x hx).trans ⟨fun h1 => ?_, fun h1 => hG0 x h1.le ▸ hneg x h1⟩⟩
  by_contra! h2
  rcases h2.lt_or_eq with h3 | h3
  · exact (hGpos x h3).not_gt h1
  · rw [hG0 x h3.ge, hfh x (h2.trans hε.le), h3, neg_zero] at h1
    exact h1.false

end FurtherProofs.ContactClass

end

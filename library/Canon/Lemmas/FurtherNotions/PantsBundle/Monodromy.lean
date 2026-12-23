/-
Monodromies of bundles over the pair of pants, from two trivialisations.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Basic

/-!
# The monodromy of a bundle with two trivialisations

## Main statements

* `Bundle.exists_transport_of_crossing`: the fibre is moved along a path that leaves the domain of a
  trivialisation at one time.
* `FurtherNotions.PantsBundle.isMonodromy_of_cut`: the monodromy round a hole of the pair of pants, from
  the change of trivialisations at a cut.
-/

open Set Filter Topology Bundle
open scoped unitInterval

/-- **Transport across a cut**: a path runs in the domain of the trivialisation `α`, except at the
time `t₀`, when it crosses from one component of the common domain with `β` to another.  If the
change of trivialisations is `k` before and the identity after the crossing, then the fibre can be
moved along the path, and in the trivialisation `α` it ends by `k`. -/
theorem Bundle.exists_transport_of_crossing {Z B F : Type*} [TopologicalSpace Z]
    [TopologicalSpace B] [TopologicalSpace F] {p : Z → B} (α β : Trivialization F p) {γ : I → B}
    (hγ : Continuous γ) (k : F ≃ₜ F) {t₀ : I} (h0 : 0 < t₀) (h1 : t₀ < 1)
    (hα : ∀ t, t ≠ t₀ → γ t ∈ α.baseSet) (hβ : γ t₀ ∈ β.baseSet)
    (hlt : ∀ᶠ t in 𝓝 t₀, t < t₀ → ∀ z, p z = γ t → (β z).2 = k (α z).2)
    (hgt : ∀ᶠ t in 𝓝 t₀, t₀ < t → ∀ z, p z = γ t → (β z).2 = (α z).2) :
    ∃ L : C(I × F, Z), (∀ t y, p (L (t, y)) = γ t) ∧ (∀ t, Function.Injective fun y => L (t, y)) ∧
      (∀ y, (α (L (0, y))).2 = y) ∧ ∀ y, (α (L (1, y))).2 = k y := by
  let A (q : B × F) : Z := α.toOpenPartialHomeomorph.symm q
  let C (q : B × F) : Z := β.toOpenPartialHomeomorph.symm q
  let L (x : I × F) : Z := if x.1 < t₀ then A (γ x.1, x.2) else if t₀ < x.1 then A (γ x.1, k x.2)
    else C (γ x.1, k x.2)
  have hA {t : I} (ht : t ≠ t₀) (y : F) : α (A (γ t, y)) = (γ t, y) := α.apply_symm_apply' (hα t ht)
  have hpA {t : I} (ht : t ≠ t₀) (y : F) : p (A (γ t, y)) = γ t := α.proj_symm_apply' (hα t ht)
  have hL1 {t : I} (ht : t < t₀) (y : F) : L (t, y) = A (γ t, y) := if_pos ht
  have hL2 {t : I} (ht : t₀ < t) (y : F) : L (t, y) = A (γ t, k y) :=
    (if_neg ht.not_gt).trans (if_pos ht)
  have hL3 (y : F) : L (t₀, y) = C (γ t₀, k y) :=
    (if_neg (lt_irrefl _)).trans (if_neg (lt_irrefl _))
  have hLc : Continuous L := by
    have hcont (e : Trivialization F p) {t : I} (ht : γ t ∈ e.baseSet) {f : F → F}
        (hf : Continuous f) (y : F) : ContinuousAt
          (fun x : I × F => e.toOpenPartialHomeomorph.symm (γ x.1, f x.2)) (t, y) :=
      ContinuousAt.comp (f := fun x : I × F => (γ x.1, f x.2))
        (e.toOpenPartialHomeomorph.continuousAt_symm (e.mem_target.2 ht)) (by fun_prop)
    have hC {t : I} (ht : γ t ∈ β.baseSet) {z : Z} (hz : p z = γ t) : C (γ t, (β z).2) = z := by
      have hz' : z ∈ β.source := β.mem_source.2 (hz ▸ ht)
      rw [← hz, β.mk_proj_snd hz']
      exact β.left_inv hz'
    refine continuous_iff_continuousAt.2 fun ⟨t, y⟩ => ?_
    rcases lt_trichotomy t t₀ with h | rfl | h
    · refine (hcont α (hα t h.ne) continuous_id y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds (show (t, y).1 ∈ Iio t₀ from h)]
        with x hx
      exact hL1 hx x.2
    · refine (hcont β hβ k.continuous y).congr_of_eventuallyEq ?_
      have hfst : Tendsto Prod.fst (𝓝 (t, y)) (𝓝 t) := continuous_fst.continuousAt
      filter_upwards [hfst.eventually hlt, hfst.eventually hgt,
        (β.open_baseSet.preimage (hγ.comp continuous_fst)).mem_nhds
          (show (t, y) ∈ (γ ∘ Prod.fst) ⁻¹' β.baseSet from hβ)] with ⟨s, w⟩ h1 h2 h3
      rcases lt_trichotomy s t with h | rfl | h
      · rw [hL1 h, ← hC h3 (hpA h.ne w), h1 h _ (hpA h.ne w), hA h.ne]
      · exact hL3 w
      · rw [hL2 h, ← hC h3 (hpA h.ne' _), h2 h _ (hpA h.ne' _), hA h.ne']
    · refine (hcont α (hα t h.ne') k.continuous y).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds (show (t, y).1 ∈ Ioi t₀ from h)]
        with x hx
      exact hL2 hx x.2
  refine ⟨⟨L, hLc⟩, fun t y => ?_, fun t => ?_, fun y => ?_, fun y => ?_⟩
  · change p (L (t, y)) = _
    rcases lt_trichotomy t t₀ with h | rfl | h
    · rw [hL1 h, hpA h.ne]
    · rw [hL3]
      exact β.proj_symm_apply' hβ
    · rw [hL2 h, hpA h.ne']
  · change Function.Injective fun y => L (t, y)
    rcases lt_trichotomy t t₀ with h | rfl | h
    · refine Function.LeftInverse.injective (g := fun z => (α z).2) fun y => ?_
      simp only [hL1 h, hA h.ne]
    · refine Function.LeftInverse.injective (g := fun z => k.symm (β z).2) fun y => ?_
      have h : β (C (γ t, k y)) = _ := β.apply_symm_apply' hβ
      simp only [hL3, h, k.symm_apply_apply]
    · refine Function.LeftInverse.injective (g := fun z => k.symm (α z).2) fun y => ?_
      simp only [hL2 h, hA h.ne', k.symm_apply_apply]
  · change (α (L (0, y))).2 = y
    rw [hL1 h0, hA h0.ne]
  · change (α (L (1, y))).2 = k y
    rw [hL2 h1, hA h1.ne']

namespace FurtherNotions.PantsBundle

/-- The circle round the hole at `c`, for `c = 1` or `c = -1`, with the time counted from the
moment when it passes the lowest point. -/
theorem circle_eq {c : ℝ} (hc : c = 1 ∨ c = -1) (t : ℝ) :
    (c : ℂ) * (1 - Complex.exp (2 * Real.pi * t * Complex.I)) =
      ⟨c + Real.sin (2 * Real.pi * (t - (1 / 2 - c / 4))),
        -Real.cos (2 * Real.pi * (t - (1 / 2 - c / 4)))⟩ := by
  have h : Complex.exp (2 * Real.pi * t * Complex.I) =
      ⟨Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)⟩ := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  rw [h]
  rcases hc with rfl | rfl
  · rw [show 2 * Real.pi * (t - (1 / 2 - 1 / 4)) = 2 * Real.pi * t - Real.pi / 2 by ring,
      Real.sin_sub_pi_div_two, Real.cos_sub_pi_div_two]
    exact Complex.ext (by simp; ring) (by simp)
  · rw [show 2 * Real.pi * (t - (1 / 2 - -1 / 4)) = 2 * Real.pi * t + Real.pi / 2 - 2 * Real.pi by
      ring, Real.sin_sub_two_pi, Real.cos_sub_two_pi, Real.sin_add_pi_div_two,
      Real.cos_add_pi_div_two]
    exact Complex.ext (by simp; ring) (by simp)

/-- The circle round a hole through the origin is in the pair of pants. -/
theorem circle_mem_pants {c : ℝ} (hc : c = 1 ∨ c = -1) (t : ℝ) :
    (c : ℂ) * (1 - Complex.exp (2 * Real.pi * t * Complex.I)) ∈ pants := by
  have h : ‖Complex.exp (2 * Real.pi * t * Complex.I)‖ = 1 := by
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  generalize Complex.exp (2 * Real.pi * t * Complex.I) = e at h
  have h1 := norm_sub_le 1 e
  have h2 := norm_sub_norm_le 2 e
  norm_num [h] at h1 h2
  rcases hc with rfl | rfl
  · refine ⟨?_, ?_, ?_⟩
    · norm_num
      linarith
    · rw [show ((1 : ℝ) : ℂ) * (1 - e) + 1 = 2 - e by push_cast; ring]
      linarith
    · rw [show ((1 : ℝ) : ℂ) * (1 - e) - 1 = -e by push_cast; ring, norm_neg, h]
      norm_num
  · refine ⟨?_, ?_, ?_⟩
    · rw [show ((-1 : ℝ) : ℂ) * (1 - e) = -(1 - e) by push_cast; ring, norm_neg]
      linarith
    · rw [show ((-1 : ℝ) : ℂ) * (1 - e) + 1 = e by push_cast; ring, h]
      norm_num
    · rw [show ((-1 : ℝ) : ℂ) * (1 - e) - 1 = -(2 - e) by push_cast; ring, norm_neg]
      linarith

variable {F : Type} [TopologicalSpace F] {E : Type} [TopologicalSpace E] {p : E → pants}

/-- **The monodromy in a trivialisation over the pair of pants with two cuts**, downwards from the
holes: if the change to a trivialisation over the cut at `c` is `k` on the left of the cut and the
identity on the right, then the monodromy round the hole at `c` is `k`. -/
theorem isMonodromy_of_cut {α β : Trivialization F p} {c : ℝ} (hc : c = 1 ∨ c = -1) (k : F ≃ₜ F)
    (hα : ∀ z : pants, |(z : ℂ).re| ≠ 1 ∨ 0 < (z : ℂ).im → z ∈ α.baseSet)
    (hβ : ∀ z : pants, |(z : ℂ).re| = 1 → (z : ℂ).im < 0 → z ∈ β.baseSet)
    (hl : ∀ z, (p z : ℂ).im < 0 → (p z : ℂ).re ∈ Ioo (c - 1 / 2) c → (β z).2 = k (α z).2)
    (hr : ∀ z, (p z : ℂ).im < 0 → (p z : ℂ).re ∈ Ioo c (c + 1 / 2) → (β z).2 = (α z).2) :
    IsMonodromy α c k := by
  let γ (t : I) : pants := ⟨_, circle_mem_pants hc t⟩
  have hγ : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  let s (t : I) : ℝ := 2 * Real.pi * (t - (1 / 2 - c / 4))
  have hs : Continuous s := by fun_prop
  have hre (t : I) : (γ t : ℂ).re = c + Real.sin (s t) := congrArg Complex.re (circle_eq hc t)
  have him (t : I) : (γ t : ℂ).im = -Real.cos (s t) := congrArg Complex.im (circle_eq hc t)
  let t₀ : I := ⟨1 / 2 - c / 4, by rcases hc with rfl | rfl <;> norm_num⟩
  have ht₀ : s t₀ = 0 := by simp [s, t₀]
  have hnear : ∀ᶠ t in 𝓝 t₀, 0 < Real.cos (s t) ∧ |Real.sin (s t)| < 1 / 2 ∧ |s t| < Real.pi := by
    refine ((isOpen_lt continuous_const (Real.continuous_cos.comp hs)).inter
      ((isOpen_lt (Real.continuous_sin.comp hs).abs continuous_const).inter
        (isOpen_lt hs.abs continuous_const))).mem_nhds ⟨?_, ?_, ?_⟩
    · simp [ht₀]
    · simp [ht₀]
    · simp [ht₀, Real.pi_pos]
  have hαt (t : I) (ht : t ≠ t₀) : γ t ∈ α.baseSet := by
    refine hα _ (or_iff_not_imp_left.2 fun h => ?_)
    rw [him, Left.neg_pos_iff]
    refine not_le.1 fun h' => ht (Subtype.ext ?_)
    have h0 : Real.sin (s t) = 0 := by
      have h1 := Real.neg_one_le_sin (s t)
      have h2 := Real.sin_le_one (s t)
      rw [not_ne_iff, hre] at h
      rcases hc with rfl | rfl <;> rcases eq_or_eq_neg_of_abs_eq h with h | h <;> linarith
    have h1 : Real.cos (s t) = 1 := by
      have := Real.sin_sq_add_cos_sq (s t)
      nlinarith
    have h2 : s t = 0 := by
      have h3 := t.2.1
      have h4 := t.2.2
      have h5 := Real.pi_pos
      refine (Real.cos_eq_one_iff_of_lt_of_lt ?_ ?_).1 h1 <;>
        rcases hc with rfl | rfl <;> simp only [s] <;> nlinarith
    have h3 : (t : ℝ) - (1 / 2 - c / 4) = 0 := by
      simpa [s, Real.pi_ne_zero] using h2
    exact sub_eq_zero.1 h3
  obtain ⟨L, h1, h2, h3, h4⟩ := Bundle.exists_transport_of_crossing α β hγ k (t₀ := t₀)
    (show (0 : ℝ) < 1 / 2 - c / 4 by rcases hc with rfl | rfl <;> norm_num)
    (show 1 / 2 - c / 4 < (1 : ℝ) by rcases hc with rfl | rfl <;> norm_num) hαt
    (hβ _ (by rw [hre, ht₀]; rcases hc with rfl | rfl <;> simp) (by rw [him, ht₀]; simp))
    (hnear.mono fun t h ht z hz => hl z (by rw [hz, him]; exact neg_neg_of_pos h.1) (by
      have h0 : s t < 0 := mul_neg_of_pos_of_neg Real.two_pi_pos (sub_neg.2 ht)
      have h1 := Real.sin_neg_of_neg_of_neg_pi_lt h0 (abs_lt.1 h.2.2).1
      have h2 := (abs_lt.1 h.2.1).1
      rw [hz, hre]
      constructor <;> linarith))
    (hnear.mono fun t h ht z hz => hr z (by rw [hz, him]; exact neg_neg_of_pos h.1) (by
      have h0 : 0 < s t := mul_pos Real.two_pi_pos (sub_pos.2 ht)
      have h1 := Real.sin_pos_of_pos_of_lt_pi h0 (abs_lt.1 h.2.2).2
      have h2 := (abs_lt.1 h.2.1).2
      rw [hz, hre]
      constructor <;> linarith))
  exact ⟨L, fun t y => congrArg Subtype.val (h1 t y), h2, h3, h4⟩

end FurtherNotions.PantsBundle

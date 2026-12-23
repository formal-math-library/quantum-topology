/-
The sum principle in the flat model for a knot with a flattening chart at its two crossings.
-/
import Canon.Lemmas.Knot.ConeTrick
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SumPrinciple.FlatCircle
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# The sum principle in the flat model, general germ

A knot `k` of `ℝ³` lies in `x < 0` at the parameters with `cos t < 0` and in `x > 0` at those with
`cos t > 0`, so that it crosses the plane `x = 0` at two points.  A *closing circle* of `k` is a
trivial knot `w` with the same property that agrees with `k` at the parameters with
`|cos t| < ε`; the closures of the two halves of `k` are the knots that follow `k` on one half of
the parameter circle and `w` on the other.

Suppose that a smooth injective map `Λ` of `ℝ³` with positive Jacobian determinant, preserving
the sides of the plane, carries `k` to the unit circle near the two crossings (a *flattening
chart*).  Then

* `k` is a connected sum of two knots `k₁`, `k₂` such that, for every closing circle, the closure
  of the left half of `k` is isotopic to `k₁` and that of the right half to `k₂`
  (`Knot.exists_isConnectedSum_forall_closure_of_flat_chart`);
* if `Λ` is onto, `k` has a closing circle (`Knot.exists_closing_of_flat_chart`);
* a closing circle of `k` and the two closures, reparametrised by a change of parameter `φ` that
  preserves the sign of `cos`, are a closing circle and the closures of the reparametrised knot
  (`Knot.exists_closing_of_reparam`).
-/

open scoped Manifold ContDiff Topology

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- The image of a link under a smooth injective map with positive Jacobian determinant is a
link, isotopic to the given one. -/
theorem exists_comp_isotopic_of_det_pos {J : F → F} (hJ : ContDiff ℝ ∞ J)
    (hinj : Function.Injective J) (hdet : ∀ x, 0 < (fderiv ℝ J x).det) (L : Link 𝓘(ℝ, F) F n) :
    ∃ L' : Link 𝓘(ℝ, F) F n, (∀ i t, L' i t = J (L i t)) ∧ L'.IsotopicB L := by
  have hd : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) J x) := by
    intro x
    rw [mfderiv_eq_fderiv]
    exact ((fderiv ℝ J x).toContinuousLinearEquivOfDetNeZero (hdet x).ne').injective
  exact ⟨L.map J hJ.contMDiff hinj hd, fun _ _ => rfl,
    isotopic_of_injective_of_det_pos hJ hinj hdet L _ fun _ _ => rfl⟩

end Link

/-- A `2π`-periodic property of a real parameter that holds near every parameter with `cos t = 0`
holds at all parameters with `|cos t| < ε`, for some `ε > 0`. -/
theorem exists_pos_forall_abs_cos_lt {p : ℝ → Prop} (hper : Function.Periodic p (2 * Real.pi))
    (h : ∀ t, Real.cos t = 0 → ∀ᶠ s in 𝓝 t, p s) : ∃ ε > 0, ∀ t, |Real.cos t| < ε → p t := by
  have h2π : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  -- it is enough to look at one period
  have hred : ∀ ε : ℝ, (∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), |Real.cos t| < ε → p t) →
      ∀ t, |Real.cos t| < ε → p t := by
    intro ε hε t ht
    have hmem := toIcoMod_mem_Ico h2π 0 t
    have heq : toIcoMod h2π 0 t = t - toIcoDiv h2π 0 t * (2 * Real.pi) := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    have hcos : Real.cos (toIcoMod h2π 0 t) = Real.cos t := by
      rw [heq, Real.cos_sub_int_mul_two_pi]
    have hp : p (toIcoMod h2π 0 t) = p t := by
      rw [heq]
      exact (hper.int_mul (toIcoDiv h2π 0 t)).sub_eq t
    rw [← hp]
    refine hε _ ⟨hmem.1, ?_⟩ (by rw [hcos]; exact ht)
    have := hmem.2
    linarith
  set K : Set ℝ := closure {t | ¬p t} ∩ Set.Icc 0 (2 * Real.pi) with hK
  have hKc : IsCompact K := isCompact_Icc.inter_left isClosed_closure
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨1, one_pos, hred 1 fun t ht _ => ?_⟩
    by_contra hpt
    have : t ∈ K := ⟨subset_closure hpt, ht⟩
    rw [hKe] at this
    exact this
  · obtain ⟨t₀, ht₀, hmin⟩ := hKc.exists_isMinOn hKn
      (continuous_abs.comp Real.continuous_cos).continuousOn
    have hpos : 0 < |Real.cos t₀| := by
      rw [abs_pos]
      intro h0
      have hev := h t₀ h0
      have hfr : ∃ᶠ s in 𝓝 t₀, ¬p s := mem_closure_iff_frequently.1 ht₀.1
      exact hfr (hev.mono fun s hs hns => hns hs)
    refine ⟨|Real.cos t₀|, hpos, hred _ fun t ht hlt => ?_⟩
    by_contra hpt
    have hle : |Real.cos t₀| ≤ |Real.cos t| := hmin ⟨subset_closure hpt, ht⟩
    exact absurd hlt (not_lt.2 hle)

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {Λ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {η : ℝ}

/-- A map of `ℝ³` that preserves the half-space `x > 0` and the plane `x = 0` preserves the
half-space `x < 0`. -/
theorem apply_zero_neg_of_forall_iff (hΛpos : ∀ x, 0 < (Λ x) 0 ↔ 0 < x 0)
    (hΛzero : ∀ x, (Λ x) 0 = 0 ↔ x 0 = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    (Λ x) 0 < 0 ↔ x 0 < 0 := by
  have h1 := hΛpos x
  have h2 := hΛzero x
  constructor
  · intro h
    by_contra hx
    rcases (not_lt.1 hx).lt_or_eq with h3 | h3
    · exact absurd (h1.2 h3) (not_lt.2 h.le)
    · exact absurd (h2.2 h3.symm) h.ne
  · intro h
    by_contra hx
    rcases (not_lt.1 hx).lt_or_eq with h3 | h3
    · exact absurd (h1.1 h3) (not_lt.2 h.le)
    · exact absurd (h2.1 h3.symm) h.ne

/-- **The sum principle in the flat model.**  Let the knot `k` lie in `x < 0` where `cos t < 0`
and in `x > 0` where `cos t > 0`, and let `Λ` be a smooth injective map of `ℝ³` with positive
Jacobian determinant that preserves the sides of the plane `x = 0` and carries `k` to the unit
circle at the parameters with `|cos t| < η`.  Then `k` is a connected sum of knots `k₁` and `k₂`
such that, for every closing circle `w` of `k`, the left half of `k` closed by the right half of
`w` is isotopic to `k₁` and the right half of `k` closed by the left half of `w` is isotopic to
`k₂`. -/
theorem exists_isConnectedSum_forall_closure_of_flat_chart (hΛ : ContDiff ℝ ∞ Λ)
    (hΛi : Function.Injective Λ) (hΛd : ∀ x, 0 < (fderiv ℝ Λ x).det)
    (hΛpos : ∀ x, 0 < (Λ x) 0 ↔ 0 < x 0) (hΛzero : ∀ x, (Λ x) 0 = 0 ↔ x 0 = 0)
    (hη : 0 < η) (hΛk : ∀ t, |Real.cos t| < η → Λ (k 0 t) = unknotCurve t)
    (hkneg : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0) (hkpos : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0) :
    ∃ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum k₁ k₂ k ∧
      ∀ (w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ), 0 < ε →
        (∀ t, |Real.cos t| < ε → k 0 t = w 0 t) →
        (∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) → (∀ t, 0 < Real.cos t → 0 < (w 0 t) 0) →
        w.IsotopicB unknot →
        (∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then k 0 t else w 0 t) →
        (∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else k 0 t) →
        κ₁.IsotopicB k₁ ∧ κ₂.IsotopicB k₂ := by
  have hΛneg := apply_zero_neg_of_forall_iff hΛpos hΛzero
  obtain ⟨k', hk', hkk'⟩ := Link.exists_comp_isotopic_of_det_pos hΛ hΛi hΛd k
  have hk'germ : ∀ t, |Real.cos t| < η → k' 0 t = unknotCurve t := fun t ht => by
    rw [hk', hΛk t ht]
  have hk'neg : ∀ t, Real.cos t < 0 → (k' 0 t) 0 < 0 := fun t ht => by
    rw [hk']
    exact (hΛneg _).2 (hkneg t ht)
  have hk'pos : ∀ t, 0 < Real.cos t → 0 < (k' 0 t) 0 := fun t ht => by
    rw [hk']
    exact (hΛpos _).2 (hkpos t ht)
  obtain ⟨k₁, k₂, hk₁, hk₂, hs⟩ := exists_isSumPosition_of_circle_germ k' hη hk'germ hk'neg hk'pos
  refine ⟨k₁, k₂, (IsConnectedSum.of_isSumPosition hs).congr (Link.IsotopicB.refl k₁)
    (Link.IsotopicB.refl k₂) hkk', ?_⟩
  intro w κ₁ κ₂ ε hε hkw hwneg hwpos hwu hκ₁ hκ₂
  obtain ⟨w', hw', hww'⟩ := Link.exists_comp_isotopic_of_det_pos hΛ hΛi hΛd w
  obtain ⟨κ₁', hκ₁', hκκ₁'⟩ := Link.exists_comp_isotopic_of_det_pos hΛ hΛi hΛd κ₁
  obtain ⟨κ₂', hκ₂', hκκ₂'⟩ := Link.exists_comp_isotopic_of_det_pos hΛ hΛi hΛd κ₂
  have hδ : 0 < min η ε := lt_min hη hε
  have hk'δ : ∀ t, |Real.cos t| < min η ε → k' 0 t = unknotCurve t := fun t ht =>
    hk'germ t (lt_of_lt_of_le ht (min_le_left _ _))
  have hw'δ : ∀ t, |Real.cos t| < min η ε → w' 0 t = unknotCurve t := fun t ht => by
    rw [hw', ← hkw t (lt_of_lt_of_le ht (min_le_right _ _)),
      hΛk t (lt_of_lt_of_le ht (min_le_left _ _))]
  have hw'neg : ∀ t, Real.cos t < 0 → (w' 0 t) 0 < 0 := fun t ht => by
    rw [hw']
    exact (hΛneg _).2 (hwneg t ht)
  have hw'pos : ∀ t, 0 < Real.cos t → 0 < (w' 0 t) 0 := fun t ht => by
    rw [hw']
    exact (hΛpos _).2 (hwpos t ht)
  have hκ₁'' : ∀ t, κ₁' 0 t = if Real.cos t ≤ 0 then k' 0 t else w' 0 t := by
    intro t
    rw [hκ₁', hκ₁ t, hk', hw']
    split_ifs <;> rfl
  have hκ₂'' : ∀ t, κ₂' 0 t = if Real.cos t ≤ 0 then w' 0 t else k' 0 t := by
    intro t
    rw [hκ₂', hκ₂ t, hk', hw']
    split_ifs <;> rfl
  exact ⟨hκκ₁'.symm.trans (isotopic_left_closure_of_circle_germ hδ hk'δ hw'δ hk'neg hw'neg hw'pos
      (hww'.trans hwu) hκ₁'' hk₁),
    hκκ₂'.symm.trans (isotopic_right_closure_of_circle_germ hδ hk'δ hw'δ hk'pos hw'neg hw'pos
      (hww'.trans hwu) hκ₂'' hk₂)⟩

/-- A knot with a flattening chart `Λ` that is onto has a closing circle: the preimage of the
unit circle under `Λ`. -/
theorem exists_closing_of_flat_chart (hΛ : ContDiff ℝ ∞ Λ) (hΛb : Function.Bijective Λ)
    (hΛd : ∀ x, 0 < (fderiv ℝ Λ x).det) (hΛpos : ∀ x, 0 < (Λ x) 0 ↔ 0 < x 0)
    (hΛzero : ∀ x, (Λ x) 0 = 0 ↔ x 0 = 0)
    (hΛk : ∀ t, |Real.cos t| < η → Λ (k 0 t) = unknotCurve t) :
    ∃ w : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, (∀ t, |Real.cos t| < η → k 0 t = w 0 t) ∧
      (∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) ∧ (∀ t, 0 < Real.cos t → 0 < (w 0 t) 0) ∧
      w.IsotopicB unknot := by
  obtain ⟨w, hw⟩ := Link.exists_eq_comp_of_forall_mem_range hΛ hΛb.1 (fun x => (hΛd x).ne')
    unknot fun i t => hΛb.2 _
  have hw0 : ∀ t, Λ (w 0 t) = unknotCurve t := fun t => hw 0 t
  refine ⟨w, fun t ht => hΛb.1 (by rw [hΛk t ht, hw0]), fun t ht => ?_, fun t ht => ?_,
    (Link.isotopic_of_injective_of_det_pos hΛ hΛb.1 hΛd w unknot fun i t => (hw i t).symm).symm⟩
  · refine (apply_zero_neg_of_forall_iff hΛpos hΛzero _).1 ?_
    rw [hw0, unknotCurve_apply_zero]
    exact ht
  · refine (hΛpos _).1 ?_
    rw [hw0, unknotCurve_apply_zero]
    exact ht

/-- **Closures and changes of parameter.**  Let `w` be a closing circle of the knot `k`, with
closures `κ₁` and `κ₂`, and let `φ` be an orientation-preserving change of parameter that
preserves the sign of `cos`.  Then the reparametrised knot `k ∘ φ` has a closing circle whose
closures are isotopic to `κ₁` and `κ₂`: the reparametrised circle `w ∘ φ`. -/
theorem exists_closing_of_reparam {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφd : ∀ t, 0 < deriv φ t) (hφper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi)
    (hφneg : ∀ t, Real.cos t < 0 → Real.cos (φ t) < 0)
    (hφzero : ∀ t, Real.cos t = 0 → Real.cos (φ t) = 0)
    (hφpos : ∀ t, 0 < Real.cos t → 0 < Real.cos (φ t))
    {j w κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hj : ∀ t, j 0 t = k 0 (φ t)) {ε : ℝ}
    (hε : 0 < ε) (hkw : ∀ t, |Real.cos t| < ε → k 0 t = w 0 t)
    (hwneg : ∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) (hwpos : ∀ t, 0 < Real.cos t → 0 < (w 0 t) 0)
    (hwu : w.IsotopicB unknot)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then k 0 t else w 0 t)
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else k 0 t) :
    ∃ (w' κ₁' κ₂' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (ε' : ℝ), 0 < ε' ∧
      (∀ t, |Real.cos t| < ε' → j 0 t = w' 0 t) ∧
      (∀ t, Real.cos t < 0 → (w' 0 t) 0 < 0) ∧ (∀ t, 0 < Real.cos t → 0 < (w' 0 t) 0) ∧
      w'.IsotopicB unknot ∧
      (∀ t, κ₁' 0 t = if Real.cos t ≤ 0 then j 0 t else w' 0 t) ∧
      (∀ t, κ₂' 0 t = if Real.cos t ≤ 0 then w' 0 t else j 0 t) ∧
      κ₁'.IsotopicB κ₁ ∧ κ₂'.IsotopicB κ₂ := by
  have hper : Function.Periodic (fun t => k 0 (φ t) = w 0 (φ t)) (2 * Real.pi) := by
    intro t
    show (k 0 (φ (t + 2 * Real.pi)) = w 0 (φ (t + 2 * Real.pi))) = (k 0 (φ t) = w 0 (φ t))
    rw [hφper, k.periodic 0, w.periodic 0]
  have hloc : ∀ t, Real.cos t = 0 → ∀ᶠ s in 𝓝 t, k 0 (φ s) = w 0 (φ s) := by
    intro t ht
    have hc : Continuous fun s => |Real.cos (φ s)| :=
      continuous_abs.comp (Real.continuous_cos.comp hφ.continuous)
    have hlt : |Real.cos (φ t)| < ε := by
      rw [hφzero t ht, abs_zero]
      exact hε
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with s hs
    exact hkw _ hs
  obtain ⟨ε', hε', hgerm⟩ := exists_pos_forall_abs_cos_lt hper hloc
  have hle : ∀ t, Real.cos (φ t) ≤ 0 ↔ Real.cos t ≤ 0 := by
    intro t
    constructor
    · intro h
      by_contra h'
      exact absurd (hφpos t (not_le.1 h')) (not_lt.2 h)
    · intro h
      rcases h.lt_or_eq with h' | h'
      · exact (hφneg t h').le
      · exact (hφzero t h').le
  refine ⟨w.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hφd) (fun _ => hφper),
    κ₁.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hφd) (fun _ => hφper),
    κ₂.reparam (fun _ => φ) (fun _ => hφ) (fun _ => hφd) (fun _ => hφper), ε', hε',
    fun t ht => ?_, fun t ht => hwneg _ (hφneg t ht), fun t ht => hwpos _ (hφpos t ht),
    (Link.isotopic_reparam w _ _ _ _).symm.trans hwu, fun t => ?_, fun t => ?_,
    (Link.isotopic_reparam κ₁ _ _ _ _).symm, (Link.isotopic_reparam κ₂ _ _ _ _).symm⟩
  · rw [hj t]
    exact hgerm t ht
  · rw [Link.reparam_apply, Link.reparam_apply, hκ₁, hj t]
    simp only [hle t]
  · rw [Link.reparam_apply, Link.reparam_apply, hκ₂, hj t]
    simp only [hle t]

end Knot

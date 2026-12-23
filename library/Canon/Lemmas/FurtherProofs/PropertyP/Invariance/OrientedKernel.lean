/-
The orientation of the kernel of an almost complex linear operator of index one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Bordered
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Oriented kernels

Let `L : ℝ × E → F` be onto with a kernel of dimension one, and let its restriction to `E` be
complex linear up to a limit of operators of finite rank.  A functional `l` which does not vanish
on the kernel borders `L` to an invertible operator, whose sign orients the kernel.

## Main definitions

* `Invariance.IsRegular L`: the operator is onto with a kernel of dimension one.
* `Invariance.IsPositive J J' L k`: the vector `k` is positive in the kernel.

## Main results

* `Invariance.IsPositive.borderSign_eq`: the sign of a functional is its sign on a positive vector.
* `Invariance.IsPositive.exists_continuousAt`: positive vectors change continuously.
* `Invariance.IsPositive.sign_fst`: if the restriction of `L` to `E` is invertible, its sign is that
  of the first coordinate of a positive vector.
* `Invariance.IsPositive.map`: complex linear isomorphisms carry positive vectors along.
-/

open Filter Topology Module

namespace FurtherProofs.PropertyP.Invariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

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
      ring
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

/-- The vector `k` of the kernel of `L` is positive. -/
def IsPositive (J : E →L[ℝ] E) (J' : F →L[ℝ] F) (L : ℝ × E →L[ℝ] F) (k : ℝ × E) : Prop :=
  L k = 0 ∧ k ≠ 0 ∧ ∀ l : ℝ × E →L[ℝ] ℝ, 0 < l k → borderSign J J' (L.prod l) = 1

variable {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {L : ℝ × E →L[ℝ] F} {l l' : ℝ × E →L[ℝ] ℝ} {k : ℝ × E}
  [CompleteSpace E] [CompleteSpace F]

variable (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
  (h : IsRegular L) (hL : IsAlmostComplex J J' (L ∘L .inr ℝ ℝ E))

include hJ hJ' h hL

/-- **The sign of a functional is its sign on the vector where another functional is one.** -/
theorem borderSign_eq_mul_sign (hk : L k = 0) (hl : l k = 1) (hl' : l' k ≠ 0) :
    borderSign J J' (L.prod l') = borderSign J J' (L.prod l) * SignType.sign (l' k) := by
  have h1 := h.isInvertible hk (by rw [hl]; exact one_ne_zero)
  have h2 := h.isInvertible hk hl'
  have h3 := prod_eq_add L l l'
  have h4 : (L.prod l).inverse (0, 1) = k := by
    refine h1.injective ?_
    rw [h1.self_apply_inverse]
    exact (Prod.ext hk hl).symm
  have hid : (.id ℝ ℝ : ℝ →L[ℝ] ℝ).IsInvertible := ⟨.refl ℝ ℝ, rfl⟩
  have h5 : L.prod l' - L.prod l ∈ approximable _ _ := by
    rw [h3, add_sub_cancel_left]
    exact finiteRank_le_approximable (smulRight_mem_finiteRank _ _)
  have h6 : (L.prod l').prodMap (.id ℝ ℝ) - (L.prod l).prodMap (.id ℝ ℝ) =
      (L.prod l' - L.prod l).prodMap (0 : ℝ →L[ℝ] ℝ) := by
    ext <;> simp
  rw [borderSign, borderSign, ← complexSign_mul_relSign (borderComplex_comp_self hJ)
    (borderComplex'_comp_self hJ') (h1.prodMap hid) (h2.prodMap hid)
    (isAlmostComplex_prodMap_id hL) (h6 ▸ prodMap_mem_approximable h5 (zero_mem _)),
    relSign_prodMap h1 h2 h5 hid hid (by simp), relSign_self, mul_one, h3,
    relSign_add_smulRight h1 (h3 ▸ h2), h4]
  simp [hl]

/-- A vector of the kernel is positive if some functional which is positive on it has sign one. -/
theorem isPositive_of_borderSign (hk : L k = 0) (hlk : 0 < l k)
    (hl : borderSign J J' (L.prod l) = 1) : IsPositive J J' L k := by
  have key : ∀ m : ℝ × E →L[ℝ] ℝ, 0 < m k → borderSign J J' (L.prod m) =
      borderSign J J' (L.prod ((l k)⁻¹ • l)) := fun m hm => by
    rw [borderSign_eq_mul_sign hJ hJ' h hL (l := (l k)⁻¹ • l) (l' := m) hk (by simp [hlk.ne'])
      hm.ne', sign_pos hm]
    simp
  exact ⟨hk, fun h0 => hlk.ne' (by rw [h0, map_zero]),
    fun m hm => (key m hm).trans ((key l hlk).symm.trans hl)⟩

/-- A non-zero vector of the kernel or its opposite is positive. -/
theorem isPositive_or_isPositive_neg (hk : L k = 0) (hk0 : k ≠ 0) :
    IsPositive J J' L k ∨ IsPositive J J' L (-k) := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk0
  have hl0 : l k ≠ 0 := by rw [hl]; exact one_ne_zero
  rcases borderSign_eq_one_or hJ hJ' (h.isInvertible hk hl0) hL with h1 | h1
  · exact Or.inl (isPositive_of_borderSign hJ hJ' h hL hk (by rw [hl]; exact one_pos) h1)
  · refine Or.inr (isPositive_of_borderSign hJ hJ' h hL (l := -l) (by rw [map_neg, hk, neg_zero])
      (by simp [hl]) ?_)
    rw [borderSign_neg hJ hJ' (h.isInvertible hk hl0) hL, h1, neg_neg]

/-- **The sign of a functional is its sign on a positive vector.** -/
theorem IsPositive.borderSign_eq (hk : IsPositive J J' L k) (hl : l k ≠ 0) :
    borderSign J J' (L.prod l) = SignType.sign (l k) := by
  obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk.2.1
  rw [borderSign_eq_mul_sign hJ hJ' h hL hk.1 hm hl, hk.2.2 m (by rw [hm]; exact one_pos), one_mul]

/-- Positive vectors are positive multiples of each other. -/
theorem IsPositive.exists_smul_eq (hk : IsPositive J J' L k) {k' : ℝ × E}
    (hk' : IsPositive J J' L k') : ∃ c : ℝ, 0 < c ∧ k' = c • k := by
  obtain ⟨c, rfl⟩ := h.exists_smul_eq hk.1 hk.2.1 hk'.1
  obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk.2.1
  refine ⟨c, ?_, rfl⟩
  have hc : c ≠ 0 := fun h0 => hk'.2.1 (by rw [h0, zero_smul])
  have h1 := hk'.borderSign_eq hJ hJ' h hL (l := m) (by simpa [hm] using hc)
  rw [hk.borderSign_eq hJ hJ' h hL (l := m) (by simp [hm]), map_smul, hm, sign_one] at h1
  refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hc.symm
  simp [sign_neg hneg] at h1

/-- **Positive vectors change continuously with the operator.** -/
theorem IsPositive.exists_continuousAt (hk : IsPositive J J' L k) :
    ∃ v : (ℝ × E →L[ℝ] F) → ℝ × E, ContinuousAt v L ∧ v L = k ∧ ∀ᶠ L' in 𝓝 L, IsRegular L' →
      IsAlmostComplex J J' (L' ∘L .inr ℝ ℝ E) → IsPositive J J' L' (v L') := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hk.2.1
  have hl0 : l k ≠ 0 := by rw [hl]; exact one_ne_zero
  have hinv := h.isInvertible hk.1 hl0
  obtain ⟨v, hvc, hvL, hv⟩ := h.exists_continuousAt hk.1 hl0
  have hcont : Continuous fun L' : ℝ × E →L[ℝ] F => L'.prod l := by
    have h1 : Continuous fun L' : ℝ × E →L[ℝ] F =>
        .inl ℝ F ℝ ∘L L' + (0 : ℝ × E →L[ℝ] F).prod l := by
      fun_prop
    exact h1.congr fun L' => ContinuousLinearMap.ext fun x => by simp
  refine ⟨v, hvc, hvL, ?_⟩
  filter_upwards [hcont.continuousAt.eventually (eventually_borderSign_eq hJ hJ' hinv hL), hv]
    with L' h2 h3 h4 h5
  have h6 : 0 < l (v L') := by rw [h3.2, hl]; exact one_pos
  exact isPositive_of_borderSign hJ hJ' h4 h5 h3.1 h6
    ((h2 h5).trans (hk.2.2 l (by rw [hl]; exact one_pos)))

/-- **The sign at a regular value of the first coordinate.**  If the restriction of `L` to `E` is
invertible, its sign is that of the first coordinate of a positive vector. -/
theorem IsPositive.sign_fst (hk : IsPositive J J' L k) (hinv : (L ∘L .inr ℝ ℝ E).IsInvertible) :
    complexSign J J' (L ∘L .inr ℝ ℝ E) = SignType.sign k.1 ∧ k.1 ≠ 0 := by
  have hk1 : k.1 ≠ 0 := fun h0 => hk.2.1 (Prod.ext h0 (hinv.injective (by
    have h1 : ((0, k.2) : ℝ × E) = k := Prod.ext h0.symm rfl
    exact ((congrArg L h1).trans hk.1).trans (map_zero _).symm)))
  exact ⟨(borderSign_fst hJ hJ' (h.isInvertible hk.1 hk1) hL).symm.trans
    (hk.borderSign_eq hJ hJ' h hL hk1), hk1⟩

/-- **Complex linear isomorphisms carry positive vectors along.** -/
theorem IsPositive.map (hk : IsPositive J J' L k) {U : E →L[ℝ] E} (hU : IsComplexIso J J U)
    {V : F →L[ℝ] F} (hV : IsComplexIso J' J' V) {L' : ℝ × E →L[ℝ] F}
    (hL' : ∀ w, L' (w.1, U w.2) = V (L w)) : IsPositive J J' L' (k.1, U k.2) := by
  refine ⟨by rw [hL', hk.1, map_zero], fun h0 => hk.2.1 ?_, fun l hl => ?_⟩
  · rw [Prod.mk_eq_zero] at h0
    exact Prod.ext h0.1 (hU.isInvertible.injective (h0.2.trans (map_zero U).symm))
  · set l₀ : ℝ × E →L[ℝ] ℝ := l ∘L (ContinuousLinearMap.id ℝ ℝ).prodMap U
    have hl₀ : 0 < l₀ k := hl
    have h1 : L'.prod l = V.prodMap (.id ℝ ℝ) ∘L L.prod l₀ ∘L .prodMap (.id ℝ ℝ) U.inverse := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h2 : U (U.inverse x.2) = x.2 := hU.isInvertible.self_apply_inverse x.2
      have h3 := hL' (x.1, U.inverse x.2)
      simp only [h2] at h3
      refine Prod.ext h3 ?_
      show l x = l (x.1, U (U.inverse x.2))
      rw [h2]
    rw [h1, borderSign_comp hJ hJ' hV hU.inverse (h.isInvertible hk.1 hl₀.ne') hL]
    exact hk.2.2 l₀ hl₀

end FurtherProofs.PropertyP.Invariance

/-
The almost complex structures tamed by `dp ∧ dq` form a convex set in suitable coordinates.
-/
import Canon.KnotContact.CylindricalStructure
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Tamed structures

For a linear complex structure `J₀` compatible with `dp ∧ dq` the Cayley transform
`J ↦ (J - J₀) (J + J₀)⁻¹` identifies the tamed complex structures with the `J₀`-antilinear maps of
norm less than one, a convex set.  So tamed structures can be interpolated, without change where
they agree.

## Main definitions

* `KnotContact.IsTamed J`: `J` is a complex structure tamed by `dp ∧ dq`.
* `KnotContact.IsCompatible J`: it is also an isometry of `dp ∧ dq`.
* `KnotContact.interpolate J₀ t J J'`: a tamed structure between `J` and `J'`.

## Main results

* `KnotContact.IsCompatible.isContraction_cayley`, `KnotContact.IsCompatible.isTamed_uncayley`,
  `KnotContact.IsCompatible.isContraction_combination`: the convex set.
* `KnotContact.IsCompatible.isTamed_interpolate`
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

variable {J₀ J J' : Phase →L[ℝ] Phase}

theorem liouvillePairing_swap (v w : Phase) : liouvillePairing w v = -liouvillePairing v w := by
  simp [liouvillePairing]

theorem liouvillePairing_add_left (u v w : Phase) :
    liouvillePairing (u + v) w = liouvillePairing u w + liouvillePairing v w := by
  simp only [liouvillePairing, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  ring

theorem liouvillePairing_add_right (u v w : Phase) :
    liouvillePairing u (v + w) = liouvillePairing u v + liouvillePairing u w := by
  simp only [liouvillePairing, Prod.fst_add, Prod.snd_add, inner_add_left, inner_add_right]
  ring

theorem liouvillePairing_neg_left (v w : Phase) :
    liouvillePairing (-v) w = -liouvillePairing v w := by
  simp only [liouvillePairing, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right]
  ring

theorem liouvillePairing_neg_right (v w : Phase) :
    liouvillePairing v (-w) = -liouvillePairing v w := by
  simp only [liouvillePairing, Prod.fst_neg, Prod.snd_neg, inner_neg_left, inner_neg_right]
  ring

theorem liouvillePairing_smul_left (c : ℝ) (v w : Phase) :
    liouvillePairing (c • v) w = c * liouvillePairing v w := by
  simp only [liouvillePairing, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem liouvillePairing_smul_right (c : ℝ) (v w : Phase) :
    liouvillePairing v (c • w) = c * liouvillePairing v w := by
  simp only [liouvillePairing, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
    real_inner_smul_right]
  ring

/-- A linear complex structure tamed by `dp ∧ dq`. -/
structure IsTamed (J : Phase →L[ℝ] Phase) : Prop where
  apply_apply : ∀ v, J (J v) = -v
  pairing_pos : ∀ v, v ≠ 0 → 0 < liouvillePairing v (J v)

/-- A linear complex structure compatible with `dp ∧ dq`. -/
structure IsCompatible (J : Phase →L[ℝ] Phase) : Prop extends IsTamed J where
  pairing_map : ∀ v w, liouvillePairing (J v) (J w) = liouvillePairing v w

/-- An antilinear map of norm less than one. -/
structure IsContraction (J₀ W : Phase →L[ℝ] Phase) : Prop where
  anticommute : ∀ v, W (J₀ v) = -J₀ (W v)
  pairing_lt : ∀ v, v ≠ 0 → liouvillePairing (W v) (J₀ (W v)) < liouvillePairing v (J₀ v)

/-- The Cayley transform. -/
def cayley (J₀ J : Phase →L[ℝ] Phase) : Phase →L[ℝ] Phase := (J - J₀).comp (J + J₀).inverse

/-- The inverse of the Cayley transform. -/
def uncayley (J₀ W : Phase →L[ℝ] Phase) : Phase →L[ℝ] Phase :=
  (ContinuousLinearMap.id ℝ Phase - W).inverse.comp
    ((ContinuousLinearMap.id ℝ Phase + W).comp J₀)

/-- An injective endomorphism is invertible. -/
theorem isInvertible_of_injective {A : Phase →L[ℝ] Phase} (h : ∀ v, A v = 0 → v = 0) :
    A.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (A : Phase →ₗ[ℝ] Phase)
    ((injective_iff_map_eq_zero _).2 h)).toContinuousLinearEquiv, by ext v <;> rfl⟩

theorem IsCompatible.isInvertible_add (h₀ : IsCompatible J₀) (h : IsTamed J) :
    (J + J₀).IsInvertible := by
  refine isInvertible_of_injective fun v hv => ?_
  by_contra hne
  have h1 : liouvillePairing v ((J + J₀) v) = 0 := by rw [hv]; simp [liouvillePairing]
  rw [add_apply, liouvillePairing_add_right] at h1
  linarith [h.pairing_pos v hne, h₀.pairing_pos v hne]

theorem IsContraction.isInvertible_sub {W : Phase →L[ℝ] Phase} (hW : IsContraction J₀ W) :
    (ContinuousLinearMap.id ℝ Phase - W).IsInvertible := by
  refine isInvertible_of_injective fun v hv => ?_
  by_contra hne
  have h1 : W v = v := (sub_eq_zero.1 hv).symm
  have h2 := hW.pairing_lt v hne
  rw [h1] at h2
  exact lt_irrefl _ h2

/-- The identity behind the Cayley transform. -/
theorem IsCompatible.pairing_sub (h₀ : IsCompatible J₀) (v w : Phase) :
    liouvillePairing (w + J₀ v) (J₀ (w + J₀ v)) - liouvillePairing (w - J₀ v) (J₀ (w - J₀ v)) =
      4 * liouvillePairing v w := by
  have h1 : liouvillePairing (J₀ v) (J₀ w) = liouvillePairing v w := h₀.pairing_map v w
  simp only [sub_eq_add_neg, map_add, map_neg, h₀.apply_apply, liouvillePairing_add_left,
    liouvillePairing_add_right, liouvillePairing_neg_left, liouvillePairing_neg_right, h1]
  rw [liouvillePairing_swap v w]
  ring

/-- The Cayley transform of a tamed structure. -/
theorem IsCompatible.isContraction_cayley (h₀ : IsCompatible J₀) (h : IsTamed J) :
    IsContraction J₀ (cayley J₀ J) := by
  have h1 := h₀.isInvertible_add h
  constructor
  · intro v
    obtain ⟨u, rfl⟩ : ∃ u, (J + J₀) u = v := ⟨(J + J₀).inverse v, h1.self_apply_inverse v⟩
    have h2 : J₀ ((J + J₀) u) = (J + J₀) (J u) := by
      simp only [add_apply, map_add, h₀.apply_apply, h.apply_apply]
      abel
    rw [h2]
    simp only [cayley, ContinuousLinearMap.comp_apply, h1.inverse_apply_self,
      sub_apply, map_sub, h₀.apply_apply, h.apply_apply]
    abel
  · intro v hv
    obtain ⟨u, rfl⟩ : ∃ u, (J + J₀) u = v := ⟨(J + J₀).inverse v, h1.self_apply_inverse v⟩
    have hu : u ≠ 0 := by
      rintro rfl
      exact hv (map_zero _)
    have h2 := h₀.pairing_sub u (J u)
    simp only [cayley, ContinuousLinearMap.comp_apply, h1.inverse_apply_self]
    have h3 := h.pairing_pos u hu
    simp only [sub_apply, add_apply]
    linarith

/-- The inverse Cayley transform of a contraction is tamed. -/
theorem IsCompatible.isTamed_uncayley (h₀ : IsCompatible J₀) {W : Phase →L[ℝ] Phase}
    (hW : IsContraction J₀ W) : IsTamed (uncayley J₀ W) := by
  have h1 := hW.isInvertible_sub
  have hinj : ∀ v w, v - W v = w - W w → v = w := by
    intro v w hvw
    rw [← h1.inverse_apply_self v, ← h1.inverse_apply_self w]
    exact congrArg _ hvw
  have h2 : ∀ v, uncayley J₀ W v - W (uncayley J₀ W v) = J₀ v + W (J₀ v) := fun v =>
    h1.self_apply_inverse _
  constructor
  · intro v
    apply hinj
    have h3 : J₀ (uncayley J₀ W v - W (uncayley J₀ W v)) = J₀ (J₀ v + W (J₀ v)) :=
      congrArg J₀ (h2 v)
    have h4 : J₀ (W (J₀ v)) = W v := by
      rw [← neg_neg (J₀ (W (J₀ v))), ← hW.anticommute, h₀.apply_apply, map_neg, neg_neg]
    rw [h2, hW.anticommute, ← sub_eq_add_neg, ← map_sub, h3, map_add, h₀.apply_apply, h4, map_neg]
    abel
  · intro v hv
    have h3 : uncayley J₀ W v - J₀ v = W (uncayley J₀ W v + J₀ v) := by
      apply hinj
      have h4 : (uncayley J₀ W v + J₀ v) - W (uncayley J₀ W v + J₀ v) = J₀ v + J₀ v := by
        rw [map_add, add_sub_add_comm, h2]
        abel
      rw [← map_sub, h4, map_sub, sub_sub_sub_comm, h2, map_add]
      abel
    have h5 : uncayley J₀ W v + J₀ v ≠ 0 := by
      intro h
      have h6 : uncayley J₀ W v - J₀ v = 0 := by rw [h3, h, map_zero]
      have h7 : J₀ v = 0 := by
        have h8 : (2 : ℝ) • J₀ v = (uncayley J₀ W v + J₀ v) - (uncayley J₀ W v - J₀ v) := by
          rw [two_smul]
          abel
        rw [h, h6, sub_zero] at h8
        exact (smul_eq_zero.1 h8).resolve_left two_ne_zero
      apply hv
      rw [← neg_eq_zero, ← h₀.apply_apply, h7, map_zero]
    have h9 := h₀.pairing_sub v (uncayley J₀ W v)
    have h10 := hW.pairing_lt _ h5
    rw [h3] at h9
    linarith

/-- A tamed structure is recovered from its Cayley transform. -/
theorem IsCompatible.uncayley_cayley (h₀ : IsCompatible J₀) (h : IsTamed J) :
    uncayley J₀ (cayley J₀ J) = J := by
  have h1 := h₀.isInvertible_add h
  have h2 := (h₀.isContraction_cayley h).isInvertible_sub
  have h3 : ∀ u, cayley J₀ J (J u + J₀ u) = J u - J₀ u := fun u =>
    congrArg (J - J₀) (h1.inverse_apply_self u)
  refine DFunLike.ext _ _ fun v => ?_
  have h4 : J₀ v + cayley J₀ J (J₀ v) = J v - cayley J₀ J (J v) := by
    rw [← sub_eq_zero, sub_sub_eq_add_sub]
    have h5 := h3 v
    rw [map_add] at h5
    rw [add_assoc, add_comm (cayley J₀ J (J₀ v)), h5]
    abel
  rw [← h2.inverse_apply_self (J v)]
  exact congrArg _ h4

/-- Contractions form a convex set. -/
theorem IsCompatible.isContraction_combination (h₀ : IsCompatible J₀) {W W' : Phase →L[ℝ] Phase}
    (hW : IsContraction J₀ W) (hW' : IsContraction J₀ W') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsContraction J₀ ((1 - t) • W + t • W') := by
  constructor
  · intro v
    simp only [add_apply, smul_apply, hW.anticommute, hW'.anticommute, map_add,
      map_smul, smul_neg, neg_add]
  · intro v hv
    have h1 := hW.pairing_lt v hv
    have h2 := hW'.pairing_lt v hv
    have h3 : 0 ≤ liouvillePairing (W v - W' v) (J₀ (W v - W' v)) := by
      rcases eq_or_ne (W v - W' v) 0 with h | h
      · rw [h]
        simp [liouvillePairing]
      · exact (h₀.pairing_pos _ h).le
    simp only [add_apply, smul_apply, map_add, map_smul, sub_eq_add_neg, map_neg,
      liouvillePairing_add_left, liouvillePairing_add_right,
      liouvillePairing_neg_left, liouvillePairing_neg_right, liouvillePairing_smul_left,
      liouvillePairing_smul_right] at h3 ⊢
    nlinarith [mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) h3, ht.1, ht.2,
      mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left h2.le ht.1]

/-- The tamed structure between `J` and `J'`. -/
def interpolate (J₀ : Phase →L[ℝ] Phase) (t : ℝ) (J J' : Phase →L[ℝ] Phase) :
    Phase →L[ℝ] Phase :=
  uncayley J₀ ((1 - t) • cayley J₀ J + t • cayley J₀ J')

theorem IsCompatible.isTamed_interpolate (h₀ : IsCompatible J₀) (h : IsTamed J) (h' : IsTamed J')
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsTamed (interpolate J₀ t J J') :=
  h₀.isTamed_uncayley (h₀.isContraction_combination (h₀.isContraction_cayley h)
    (h₀.isContraction_cayley h') ht)

theorem IsCompatible.interpolate_zero (h₀ : IsCompatible J₀) (h : IsTamed J) :
    interpolate J₀ 0 J J' = J := by
  have h1 : (1 - (0 : ℝ)) • cayley J₀ J + (0 : ℝ) • cayley J₀ J' = cayley J₀ J := by module
  rw [interpolate, h1, h₀.uncayley_cayley h]

theorem IsCompatible.interpolate_one (h₀ : IsCompatible J₀) (h' : IsTamed J') :
    interpolate J₀ 1 J J' = J' := by
  have h1 : (1 - (1 : ℝ)) • cayley J₀ J + (1 : ℝ) • cayley J₀ J' = cayley J₀ J' := by module
  rw [interpolate, h1, h₀.uncayley_cayley h']

theorem IsCompatible.interpolate_self (h₀ : IsCompatible J₀) (h : IsTamed J) (t : ℝ) :
    interpolate J₀ t J J = J := by
  have h1 : (1 - t) • cayley J₀ J + t • cayley J₀ J = cayley J₀ J := by module
  rw [interpolate, h1, h₀.uncayley_cayley h]

end KnotContact

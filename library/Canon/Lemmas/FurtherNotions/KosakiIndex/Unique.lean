/-
Uniqueness of the inverse of a conditional expectation.
-/
import Canon.Lemmas.FurtherNotions.KosakiIndex.Cyclic
import Canon.Lemmas.VonNeumann.NormalHom.SupProjection

/-!
# Uniqueness of the inverse of a conditional expectation

The identity is a sum of projections `p` onto the closures of cyclic subspaces `N η`, hence a
positive `a` in the commutant of `N` is the sum of the operators `√a p √a`.  These are operators of
Connes for vector functionals, so the formula of Kosaki determines the value at `a`.

## Main results

* `FurtherNotions.kosakiIndex.IsInverseWeight.eq_inverseWeight`: the inverse is unique.
-/

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}

/-- For an orthogonal family of projections with supremum `1` the operator `s²` is the supremum of
the sums of the operators `s p s`. -/
theorem isLUB_conj_sum {P : Set (H →L[ℂ] H)} (hP : ∀ p ∈ P, IsStarProjection p)
    (horth : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) (h1 : IsSupProjection P 1) {s : H →L[ℂ] H}
    (hs : star s = s) :
    IsLUB {y | ∃ F : Finset (H →L[ℂ] H), ↑F ⊆ P ∧ y = s * (∑ p ∈ F, p) * s} (s * s) := by
  constructor
  · rintro _ ⟨F, hF, rfl⟩
    have hQ := (isStarProjection_sum (fun p hp => hP p (hF hp))
      fun p hp q hq => horth p (hF hp) q (hF hq)).1
    have h := star_left_conjugate_le_conjugate hQ.le_one s
    rwa [hs, mul_one] at h
  · intro u hu
    have hu0 : 0 ≤ u := hu ⟨∅, by simp, by simp⟩
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    refine ⟨(IsSelfAdjoint.of_nonneg hu0).sub (by rw [IsSelfAdjoint, star_mul, hs]), fun v => ?_⟩
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, sub_apply, inner_sub_left, map_sub, sub_nonneg]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨F, hF, hFv⟩ := exists_finset_norm_apply_sub_sum_lt h1 hP horth (s v)
      (ε := ε / (‖s v‖ + 1)) (by positivity)
    have h2 := hFv F hF subset_rfl
    set Q := ∑ p ∈ F, p
    have h3 : RCLike.re ⟪(s * Q * s) v, v⟫_ℂ ≤ RCLike.re ⟪u v, v⟫_ℂ := by
      have h4 := ((ContinuousLinearMap.nonneg_iff_isPositive _).1
        (sub_nonneg.2 (hu ⟨F, hF, rfl⟩))).re_inner_nonneg_left v
      rwa [sub_apply, inner_sub_left, map_sub, sub_nonneg] at h4
    have hss : ∀ x, ⟪s x, v⟫_ℂ = ⟪x, s v⟫_ℂ := fun x => by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hs]
    have h5 : ⟪(s * s) v, v⟫_ℂ = ⟪(s * Q * s) v, v⟫_ℂ + ⟪s v - Q (s v), s v⟫_ℂ := by
      rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hss, hss, inner_sub_left]
      ring
    have h6 : RCLike.re ⟪s v - Q (s v), s v⟫_ℂ ≤ ε := by
      refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      calc ‖s v - Q (s v)‖ * ‖s v‖ ≤ ε / (‖s v‖ + 1) * (‖s v‖ + 1) := by
            gcongr
            · exact h2.le
            · linarith
        _ = ε := div_mul_cancel₀ _ (by positivity)
    rw [h5, map_add]
    exact add_le_add h3 h6

/-- The identity is the supremum of an orthogonal family of projections onto the closures of
cyclic subspaces. -/
theorem exists_cyclicProjection_family (N : VonNeumannAlgebra H) :
    ∃ P : Set (H →L[ℂ] H), (∀ p ∈ P, ∃ η, p = cyclicProjection N η) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p * q = 0) ∧ IsSupProjection P 1 := by
  obtain ⟨P, hP, horth, hmax⟩ :=
    exists_isStarProjection_maximal fun g => ∃ η, g = cyclicProjection N η
  obtain ⟨e, heN, he⟩ := exists_supProjection N.commutant (P := P) fun p hp => by
    obtain ⟨η, rfl⟩ := (hP p hp).2
    exact cyclicProjection_mem N η
  refine ⟨P, fun p hp => (hP p hp).2, horth, ?_⟩
  suffices h : e = 1 by rw [← h]; exact he
  refine (sub_eq_zero.1 (ContinuousLinearMap.ext fun v => ?_)).symm
  -- a vector orthogonal to the family spans a further cyclic subspace
  set η := (1 - e) v with hη
  have heη : e η = 0 := by
    rw [hη, ← mul_apply_eq_comp, mul_sub, mul_one, he.isStarProjection.isIdempotentElem.eq,
      sub_self, zero_apply]
  have heg : e * cyclicProjection N η = 0 := by
    refine ContinuousLinearMap.ext fun u => ?_
    refine closure_minimal (t := {y : H | e y = 0}) ?_ (isClosed_eq e.continuous continuous_const)
      ((Bicommutant.orbitClosure N.toStarSubalgebra η).starProjection_apply_mem u)
    rintro _ ⟨x, hx, rfl⟩
    show e (x η) = 0
    rw [← mul_apply_eq_comp, ← mem_commutant_iff.1 heN x hx, mul_apply_eq_comp, heη, map_zero]
  have h0 := hmax _ (isStarProjection_cyclicProjection N η) ⟨η, rfl⟩ fun p hp => by
    have hg := congrArg star heg
    rw [star_mul, star_zero, he.isStarProjection.isSelfAdjoint.star_eq,
      (isStarProjection_cyclicProjection N η).isSelfAdjoint.star_eq] at hg
    rw [← he.mul_eq p hp, ← mul_assoc, hg, zero_mul]
  have h1 := cyclicProjection_apply (one_mem N) η
  rw [h0, zero_apply, one_apply_eq_self] at h1
  exact h1.symm

/-- A normal weight on the commutant of `N` is determined by its values at the operators of Connes
for vector functionals. -/
theorem IsNormalWeight.eq_of_forall_cyclicProjection {φ ψ : (H →L[ℂ] H) → ℝ≥0∞}
    (hφ : IsNormalWeight N.commutant φ) (hψ : IsNormalWeight N.commutant ψ)
    (h : ∀ η, ∀ w ∈ N.commutant, φ (w * cyclicProjection N η * star w) =
      ψ (w * cyclicProjection N η * star w)) {a : H →L[ℂ] H} (haN : a ∈ N.commutant)
    (ha : 0 ≤ a) : φ a = ψ a := by
  obtain ⟨P, hP, horth, h1⟩ := exists_cyclicProjection_family N
  set s := CFC.sqrt a
  have hs : star s = s := (CFC.sqrt_nonneg a).isSelfAdjoint
  have hsN : s ∈ N.commutant := sqrt_mem _ haN
  have hss : s * s = a := CFC.sqrt_mul_sqrt_self a ha
  have hPp : ∀ p ∈ P, IsStarProjection p := fun p hp => by
    obtain ⟨η, rfl⟩ := hP p hp
    exact isStarProjection_cyclicProjection N η
  have hPN : ∀ p ∈ P, p ∈ N.commutant := fun p hp => by
    obtain ⟨η, rfl⟩ := hP p hp
    exact cyclicProjection_mem N η
  have hlub := isLUB_conj_sum hPp horth h1 hs
  rw [hss] at hlub
  set S := {y | ∃ F : Finset (H →L[ℂ] H), ↑F ⊆ P ∧ y = s * (∑ p ∈ F, p) * s} with hS
  have hSN : S ⊆ N.commutant := by
    rintro _ ⟨F, hF, rfl⟩
    exact mul_mem (mul_mem hsN (sum_mem fun p hp => hPN p (hF hp))) hsN
  have hS0 : ∀ y ∈ S, 0 ≤ y := by
    rintro _ ⟨F, hF, rfl⟩
    have h2 := star_left_conjugate_nonneg
      (Finset.sum_nonneg fun p hp => (hPp p (hF hp)).nonneg) s
    rwa [hs] at h2
  have hne : S.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hdir : DirectedOn (· ≤ ·) S := by
    classical
    have hle : ∀ F G : Finset (H →L[ℂ] H), ↑G ⊆ P → F ⊆ G →
        s * (∑ p ∈ F, p) * s ≤ s * (∑ p ∈ G, p) * s := fun F G hG hFG => by
      have h2 := star_left_conjugate_le_conjugate (Finset.sum_le_sum_of_subset_of_nonneg hFG
        fun p hp _ => (hPp p (hG hp)).nonneg) s
      rwa [hs] at h2
    rintro _ ⟨F, hF, rfl⟩ _ ⟨G, hG, rfl⟩
    have hFG : ↑(F ∪ G) ⊆ P := by simpa using ⟨hF, hG⟩
    exact ⟨_, ⟨F ∪ G, hFG, rfl⟩, hle _ _ hFG Finset.subset_union_left,
      hle _ _ hFG Finset.subset_union_right⟩
  rw [hφ.map_isLUB hSN hS0 hne hdir hlub, hψ.map_isLUB hSN hS0 hne hdir hlub]
  refine iSup_congr fun y => iSup_congr fun hy => ?_
  obtain ⟨F, hF, rfl⟩ := hy
  have hmem : ∀ p ∈ F, s * p * s ∈ N.commutant := fun p hp =>
    mul_mem (mul_mem hsN (hPN p (hF hp))) hsN
  have hpos : ∀ p ∈ F, 0 ≤ s * p * s := fun p hp => by
    have h2 := star_left_conjugate_nonneg (hPp p (hF hp)).nonneg s
    rwa [hs] at h2
  rw [Finset.mul_sum, Finset.sum_mul, hφ.map_sum F hmem hpos, hψ.map_sum F hmem hpos]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨η, rfl⟩ := hP p (hF hp)
  have h2 := h η s hsN
  rwa [hs] at h2

/-- **The inverse of a conditional expectation is unique.** -/
theorem IsInverseWeight.eq_inverseWeight {T : (H →L[ℂ] H) → H → ℝ≥0∞}
    (hT : IsInverseWeight N M E T) {a : H →L[ℂ] H} (haN : a ∈ N.commutant) (ha : 0 ≤ a) :
    T a = inverseWeight M E a := by
  obtain ⟨hE, -, hf, hT, h⟩ := hT
  funext ζ
  refine (hT.2.2.1 ζ).eq_of_forall_cyclicProjection (isNormalWeight_inverseWeight hE ζ)
    (fun η w hw => ?_) haN ha
  have hp := isStarProjection_cyclicProjection N η
  have hmem : w * cyclicProjection N η * star w ∈ N.commutant :=
    mul_mem (mul_mem hw (cyclicProjection_mem N η)) (star_mem hw)
  have hpos : 0 ≤ w * cyclicProjection N η * star w :=
    star_right_conjugate_nonneg hp.nonneg w
  rw [h _ (isNormalWeight_vectorWeight N η) (w η) _ hmem hpos (spatialForm_vectorWeight η hw),
    inverseWeight_eq_spatialForm hE hf (isNormalWeight_vectorWeight N η) hpos
      (spatialForm_vectorWeight η hw)]

end FurtherNotions.kosakiIndex

end

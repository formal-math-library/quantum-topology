/-
The congruence at a crossing of two decorated bundles of different components.
-/
import Canon.Lemmas.LMOV.Congruence.BlockDecomposition
import Canon.Lemmas.LMOV.Congruence.ThetaHooks
import Canon.Lemmas.LMOV.Configuration.Basic

/-!
# The mixed crossing of two bundles

Under a functional that sees the two bundles exchanged, a product on the bundles has the value of
a trace at the product of the factors.  So the twisted Casimir part of the skein difference of
the bundles contributes a multiple of `e ^ 4` next to two decorations, and the other part is the
congruence modulo `e ^ 4` of the power sum element.

* `LMOV.Congruence.exists_mixed_crossing`.
-/

noncomputable section

namespace LMOV.Congruence

open Finset HeckeAlgebraB HeckeAlgebraB.ContentRep Configuration

variable {R : Type*} [CommRing R] {s : Rˣ} {m : ℕ}

/-- Products of elements on the two bundles. -/
theorem onBundles_mul_onBundles (a b p q : Hk s (m + 1)) :
    onBundles s a b * onBundles s p q = onBundles s (a * p) (b * q) := by
  rw [onBundles, onBundles, onBundles, slot_mul s (show 0 + (m + 1) ≤ _ by omega),
    slot_mul s (show m + 1 + (m + 1) ≤ _ from le_rfl)]
  simp only [mul_assoc]
  rw [← mul_assoc (slot _ _ _ (m + 1) b),
    ← (commute_slot _ _ (le_of_eq (Nat.zero_add _)) p b).eq, mul_assoc]

/-- Products on the bundles are linear in the first factor. -/
theorem onBundles_smul_left (c : R) (x y : Hk s (m + 1)) :
    onBundles s (c • x) y = c • onBundles s x y := by
  simp only [onBundles, slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega), map_smul,
    smul_mul_assoc]

/-- Products on the bundles are linear in the second factor. -/
theorem onBundles_smul_right (c : R) (x y : Hk s (m + 1)) :
    onBundles s x (c • y) = c • onBundles s x y := by
  simp only [onBundles, slot_of_le _ _ (show m + 1 + (m + 1) ≤ (m + 1) + (m + 1) from le_rfl),
    map_smul, mul_smul_comm]

/-- Double sums of products on the bundles. -/
theorem sum_onBundles_mul {ι : Type*} (t : Finset ι) (F G : ι → Hk s (m + 1))
    (h : Hk s ((m + 1) + (m + 1))) :
    ∑ u ∈ t, ∑ v ∈ t, onBundles s (F u) (G v) * h =
      onBundles s (∑ u ∈ t, F u) (∑ v ∈ t, G v) * h := by
  simp only [onBundles, slot_sum s (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega),
    slot_sum s (show m + 1 + (m + 1) ≤ (m + 1) + (m + 1) from le_rfl), sum_mul, mul_sum]
  exact sum_comm

/-- **A swap trace on elements of the bundles** is a trace at the product. -/
theorem _root_.LMOV.Configuration.IsSwapTrace.apply_onBundles
    {τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R} (hτ : IsSwapTrace τ)
    (x y : Hk s (m + 1)) : τ (onBundles s x y) = τ (onBundles s (x * y) 1) := by
  have h := hτ 1 y (onBundles s x 1)
  rw [onBundles_mul_onBundles, onBundles_mul_onBundles, one_mul, mul_one, one_mul] at h
  exact h

/-- The trace at the product is a trace. -/
theorem _root_.LMOV.Configuration.IsSwapTrace.trace_comm
    {τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R} (hτ : IsSwapTrace τ)
    (x y : Hk s (m + 1)) : τ (onBundles s (x * y) 1) = τ (onBundles s (y * x) 1) := by
  have h := hτ x 1 (onBundles s y 1)
  rw [onBundles_mul_onBundles, onBundles_mul_onBundles, one_mul, mul_one, one_mul,
    hτ.apply_onBundles y x] at h
  exact h

/-- The twisted Casimir sums next to two decorations. -/
theorem _root_.LMOV.Configuration.IsSwapTrace.apply_mul_bundleCasimir
    {τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R}
    (hτ : IsSwapTrace τ) (X : Hk s (m + 1)) (h : Hk s ((m + 1) + (m + 1))) :
    τ (onBundles s X X * bundleCasimir s h) = τ (onBundles s (casimir s X) (casimir s X) * h) := by
  rw [casimir, ← sum_onBundles_mul univ (fun w => permCross s w * X * permCross s w⁻¹)
      (fun w => permCross s w * X * permCross s w⁻¹), bundleCasimir, mul_sum, map_sum,
    Fintype.sum_prod_type, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun u => ?_
  rw [map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun v => ?_
  rw [← mul_assoc, ← mul_assoc, ← hτ (permCross s u⁻¹) (permCross s v⁻¹), ← mul_assoc,
    onBundles_mul_onBundles, onBundles_mul_onBundles]
  simp only [Equiv.inv_apply, inv_inv, mul_assoc]

/-- The sum `∑ X_w ⊗ X_(w⁻¹)` next to two decorations. -/
theorem _root_.LMOV.Configuration.IsSwapTrace.apply_mul_swapCasimir
    {τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R}
    (hτ : IsSwapTrace τ) (X c : Hk s (m + 1)) (hc : ∀ g, Commute c g) :
    τ (onBundles s X X * (onBundles s c 1 * swapCasimir s m)) =
      τ (onBundles s (c * casimir s X * X) 1) := by
  let φ : Hk s (m + 1) →ₗ[R] R :=
    τ.comp (((LinearMap.mulRight R (slot _ _ ((m + 1) + (m + 1)) (m + 1) (1 : Hk s (m + 1))))).comp
      ((incl _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega)).comp
        (shift _ _ 0)).toLinearMap)
  have hφ : ∀ g, τ (onBundles s g 1) = φ g := fun g => by
    rw [onBundles, slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega)]
    rfl
  rw [swapCasimir, mul_sum, mul_sum, map_sum, hτ.trace_comm (c * casimir s X) X, hφ, casimir,
    mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [← mul_assoc (onBundles s X X), onBundles_mul_onBundles, onBundles_mul_onBundles, mul_one,
    hτ.apply_onBundles, ← hφ]
  simp only [mul_assoc]

/-- **The crossing of two decorated bundles of different components.** -/
theorem exists_mixed_crossing [IsDomain R] [IsPrincipalIdealRing R] [Algebra ℚ R] {K : Type*}
    [Field K] [CharZero K] {f : R →+* K} (hf : Function.Injective f)
    {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {n : ℕ} {ε : R} {X : Hk s n}
    (hs : IsRootParam s n ε) (hX : IsPowerSumElt s f ht n X)
    (hh : ∀ a, a + 1 < n → ∃ h : Hk s (a + 1), casimir s h = 1) :
    ∃ ym : Hk s (n + n), ∀ τ : Hk s (n + n) →ₗ[R] R, IsSwapTrace τ →
      ε ^ (n - 1) * τ (onBundles s (skeinZ s • X) (skeinZ s • X) *
          ((bundleCross s (n + n) n n : Hk s (n + n)) -
            ((bundleCross s (n + n) n n)⁻¹ : (Hk s (n + n))ˣ))) =
        (n : R) * skeinE s n ^ 2 * τ (onBundles s (skeinZ s • X) 1) +
          skeinE s n ^ 4 * τ ym := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  obtain ⟨h, hh⟩ := exists_bundleCross_sub_inv s m fun a ha => hh a (by omega)
  obtain ⟨Y, hY⟩ := hX.exists_casimir_eq hf hs
  let FTi : Hk s (m + 1) := ((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ)
  let A : Hk s (m + 1) :=
    (ε ^ m * (-(-skeinZ s) ^ (m + 1)) * skeinZ s ^ 2) • (FTi * casimir s X * X) -
      (((m + 1 : ℕ) : R) * skeinZ s * skeinE s (m + 1) ^ 2) • X
  obtain ⟨y, hy⟩ := exists_forall_trace_eq_mul s (skeinE s (m + 1) ^ 4) A fun c hc => by
    obtain ⟨r, hr⟩ := hX.pow_four_dvd_casimir_sub hf hs hc
    refine ⟨ε ^ m * r, ?_⟩
    have he : ε ^ m * ε ^ m = 1 := by rw [← mul_pow, hs.mul_self, one_pow]
    simp only [A, mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← mul_assoc, FTi]
    linear_combination ε ^ m * hr +
      ((m + 1 : ℕ) : R) * skeinZ s * skeinE s (m + 1) ^ 2 *
        stdTrace s (m + 1) (c * X) * he
  refine ⟨onBundles s y 1 + (ε ^ m * skeinZ s ^ 2) • (onBundles s Y Y * h), fun τ hτ => ?_⟩
  let φ : Hk s (m + 1) →ₗ[R] R :=
    { toFun := fun g => τ (onBundles s g 1)
      map_add' := fun g g' => by
        rw [← map_add, onBundles, onBundles, onBundles, ← add_mul,
          slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega),
          slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega),
          slot_of_le _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega), map_add, map_add]
      map_smul' := fun r g => by rw [onBundles_smul_left, map_smul, RingHom.id_apply] }
  have e := hy φ fun a b => hτ.trace_comm a b
  simp only [A, map_sub, map_smul, smul_eq_mul] at e
  rw [Nat.add_sub_cancel, hh, onBundles_smul_left, onBundles_smul_right, onBundles_smul_left,
    mul_add]
  simp only [smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul]
  rw [hτ.apply_mul_swapCasimir X _ (commute_bundleTwist_inv s), hτ.apply_mul_bundleCasimir, hY,
    onBundles_smul_left, onBundles_smul_right]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, onBundles_smul_left]
  simp only [hY, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul] at e
  have e' : ∀ g, φ g = τ (onBundles s g 1) := fun _ => rfl
  simp only [e', FTi] at e
  linear_combination e

end LMOV.Congruence

end

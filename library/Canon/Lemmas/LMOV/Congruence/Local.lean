/-
The self-crossing of a bundle with a power sum decoration, by traces expanded along the centre.
-/
import Canon.Lemmas.LMOV.Congruence.Mixed

/-!
# The local identity of a self-crossing

For a functional invariant under the elements on two bundles the skein difference of the crossing
of the bundles, with the decoration `z • X` on the first, is the value at the decoration on both
bundles modulo `e ^ 2`, after the weight `ε ^ (n - 1)`, uniformly in the functional.  Over a
principal ideal domain the centre is free, so every trace is the combination of the traces
`tr (b i ·)`, `b` a basis of the centre, with its values at fixed elements as coefficients; this
makes congruences between traces at central elements uniform also on two bundles.

## Main results

* `LMOV.Congruence.exists_trace_expansion`, `LMOV.Congruence.exists_forall_bundleTrace_eq`:
  the expansion, on one bundle and on two.
* `LMOV.Congruence.onBundles_mul_swapCasimir`: the elements pass through the Casimir sum of two
  bundles to the other bundle.
* `LMOV.Congruence.bundleTrace_mul_bundleCasimir`: the value of the twisted Casimir part.
* `LMOV.Congruence.exists_selfCrossing`: the identity.
-/

noncomputable section

namespace LMOV.Congruence

open HeckeAlgebraB HeckeAlgebraB.ContentRep Configuration

section Expansion

variable {R : Type*} [CommRing R] (s : Rˣ) {m : ℕ}

/-- The pairing of the crossings along permutations. -/
theorem sum_stdTrace_mul_stdTrace_permCross (a b : Hk s (m + 1)) :
    ∑ u, stdTrace s (m + 1) (a * permCross s u) * stdTrace s (m + 1) (b * permCross s u⁻¹) =
      stdTrace s (m + 1) (a * b) := by
  conv_rhs => rw [← sum_stdTrace_smul_permCross s b]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- The elements on two bundles, linearly in the first bundle. -/
def onBundlesLeft (b : Hk s (m + 1)) : Hk s (m + 1) →ₗ[R] Hk s ((m + 1) + (m + 1)) :=
  (LinearMap.mulRight R (slot _ _ ((m + 1) + (m + 1)) (m + 1) b)).comp
    ((incl _ _ (show 0 + (m + 1) ≤ (m + 1) + (m + 1) by omega)).comp (shift _ _ 0)).toLinearMap

/-- The linear map is the element on two bundles. -/
theorem onBundlesLeft_apply (a b : Hk s (m + 1)) :
    onBundlesLeft s b a = onBundles s a b := by
  rw [onBundlesLeft, onBundles, slot_of_le _ _ (show 0 + (m + 1) ≤ _ by omega)]
  rfl

/-- The elements on two bundles, linearly in the second bundle. -/
def onBundlesRight (a : Hk s (m + 1)) : Hk s (m + 1) →ₗ[R] Hk s ((m + 1) + (m + 1)) :=
  (LinearMap.mulLeft R (slot _ _ ((m + 1) + (m + 1)) 0 a)).comp
    ((incl _ _ (le_refl ((m + 1) + (m + 1)))).comp (shift _ _ (m + 1))).toLinearMap

/-- The linear map is the element on two bundles. -/
theorem onBundlesRight_apply (a b : Hk s (m + 1)) :
    onBundlesRight s a b = onBundles s a b := by
  rw [onBundlesRight, onBundles, slot_of_le _ _ (le_refl ((m + 1) + (m + 1)))]
  rfl

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **Traces expand along a basis of the centre.** -/
theorem exists_trace_expansion (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (b y : ι → Hk s (m + 1)),
      (∀ i g, b i * g = g * b i) ∧ ∀ φ : Hk s (m + 1) →ₗ[R] R, (∀ x x', φ (x * x') = φ (x' * x)) →
        ∀ a, φ a = ∑ i, stdTrace s (m + 1) (b i * a) * φ (y i) := by
  obtain ⟨_, _⟩ := free_finite s (m := m)
  have := free_center s (m := m)
  have : Module.Finite R (Subalgebra.center R (Hk s (m + 1))) :=
    inferInstanceAs (Module.Finite R (Subalgebra.center R (Hk s (m + 1))).toSubmodule)
  let B := Module.finBasis R (Subalgebra.center R (Hk s (m + 1)))
  choose y hy using fun i => exists_forall_center_eq_stdTrace s (B.coord i)
  refine ⟨_, inferInstance, fun i => (B i : Hk s (m + 1)), y,
    fun i g => (Subalgebra.mem_center_iff.1 (B i).2 g).symm, fun φ hφ a => ?_⟩
  obtain ⟨c, hc, hφc⟩ := exists_central_forall_eq_stdTrace s φ hφ
  let c' : Subalgebra.center R (Hk s (m + 1)) :=
    ⟨c, Subalgebra.mem_center_iff.2 fun g => (hc g).eq.symm⟩
  have e : (c : Hk s (m + 1)) = ∑ i, B.repr c' i • (B i : Hk s (m + 1)) := by
    have h := congrArg (Subalgebra.center R (Hk s (m + 1))).val (B.sum_repr c')
    simp only [map_sum, map_smul] at h
    exact h.symm
  rw [hφc a]
  conv_lhs => rw [e]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, hφc (y i), ← B.coord_apply, hy, mul_comm]

/-- **Uniform divisibility on two bundles.** A combination of elements on two bundles whose
traces against pairs of central elements are divisible by `r` has all its values divisible by
`r`, uniformly, under the functionals invariant under the elements on the bundles. -/
theorem exists_forall_bundleTrace_eq {κ : Type*} [Fintype κ] (A B : κ → Hk s (m + 1)) (r : R)
    (h : ∀ c d, (∀ g, c * g = g * c) → (∀ g, d * g = g * d) →
      r ∣ ∑ k, stdTrace s (m + 1) (c * A k) * stdTrace s (m + 1) (d * B k)) :
    ∃ y, ∀ τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R, IsBundleTrace τ →
      ∑ k, τ (onBundles s (A k) (B k)) = r * τ y := by
  obtain ⟨ι, _, b, y, hb, he⟩ := exists_trace_expansion s m
  choose w hw using fun i : ι × ι => h (b i.1) (b i.2) (hb i.1) (hb i.2)
  refine ⟨∑ i : ι × ι, w i • onBundles s (y i.1) (y i.2), fun τ hτ => ?_⟩
  have hF : ∀ a a', τ (onBundles s a a') = ∑ i : ι × ι,
      stdTrace s (m + 1) (b i.1 * a) * stdTrace s (m + 1) (b i.2 * a') *
        τ (onBundles s (y i.1) (y i.2)) := by
    intro a a'
    have h1 := he (τ.comp (onBundlesLeft s a')) (fun x x' => by
      simp only [LinearMap.comp_apply, onBundlesLeft_apply]
      have hx := hτ x 1 (onBundles s x' a')
      rwa [onBundles_mul_onBundles, onBundles_mul_onBundles, one_mul, mul_one] at hx) a
    simp only [LinearMap.comp_apply, onBundlesLeft_apply] at h1
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 := he (τ.comp (onBundlesRight s (y i))) (fun x x' => by
      simp only [LinearMap.comp_apply, onBundlesRight_apply]
      have hx := hτ 1 x (onBundles s (y i) x')
      rwa [onBundles_mul_onBundles, onBundles_mul_onBundles, one_mul, mul_one] at hx) a'
    simp only [LinearMap.comp_apply, onBundlesRight_apply] at h2
    rw [h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun k _ => hF (A k) (B k)]
  rw [Finset.sum_comm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, hw, map_smul, smul_eq_mul, mul_assoc]

end Expansion

section Swap

variable {R : Type*} [CommRing R] (s : Rˣ) {m : ℕ}

/-- **An element passes through the Casimir sum of two bundles to the other bundle.** -/
theorem onBundles_mul_swapCasimir (g : Hk s (m + 1)) :
    onBundles s g 1 * swapCasimir s m = swapCasimir s m * onBundles s 1 g := by
  simp only [swapCasimir, Finset.mul_sum, Finset.sum_mul, onBundles_mul_onBundles, one_mul,
    mul_one]
  calc ∑ u, onBundles s (g * permCross s u) (permCross s u⁻¹)
      = ∑ u, ∑ w, stdTrace s (m + 1) (g * permCross s u * permCross s w⁻¹) •
          onBundles s (permCross s w) (permCross s u⁻¹) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        conv_lhs =>
          rw [← onBundlesLeft_apply, ← sum_stdTrace_smul_permCross s (g * permCross s u)]
        simp only [map_sum, map_smul, onBundlesLeft_apply]
    _ = ∑ w, ∑ u, stdTrace s (m + 1) (permCross s w⁻¹ * g * permCross s u) •
          onBundles s (permCross s w) (permCross s u⁻¹) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u _ => ?_
        rw [stdTrace_comm s _ (g * permCross s u), mul_assoc (permCross s w⁻¹)]
    _ = ∑ w, onBundles s (permCross s w) (permCross s w⁻¹ * g) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        conv_rhs =>
          rw [← onBundlesRight_apply, ← sum_stdTrace_smul_permCross s (permCross s w⁻¹ * g)]
        simp only [map_sum, map_smul, onBundlesRight_apply]
        exact Fintype.sum_equiv (Equiv.inv _) _ _ fun u => by simp

/-- **The value of the twisted Casimir part.** -/
theorem bundleTrace_mul_bundleCasimir {τ : Hk s ((m + 1) + (m + 1)) →ₗ[R] R}
    (hτ : IsBundleTrace τ) (a : Hk s (m + 1)) (h : Hk s ((m + 1) + (m + 1))) :
    τ (onBundles s a 1 * bundleCasimir s h) =
      τ (h * swapCasimir s m * onBundles s 1 (casimir s a)) := by
  have hcas : casimir s a = ∑ v, permCross s v⁻¹ * a * permCross s v := by
    rw [casimir]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun v => by simp
  have hsum : ∀ v : Equiv.Perm (Fin (m + 1)),
      h * swapCasimir s m * onBundles s 1 (permCross s v⁻¹ * a * permCross s v) =
        ∑ u, h * onBundles s (permCross s v⁻¹) (permCross s u⁻¹) *
          onBundles s (a * permCross s u) (permCross s v) := by
    intro v
    rw [show onBundles s 1 (permCross s v⁻¹ * a * permCross s v) =
      onBundles s 1 (permCross s v⁻¹ * a) * onBundles s 1 (permCross s v) by
        rw [onBundles_mul_onBundles, one_mul],
      ← mul_assoc, mul_assoc h, ← onBundles_mul_swapCasimir]
    simp only [swapCasimir, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [mul_assoc, onBundles_mul_onBundles, one_mul, mul_one]
  rw [hcas, ← onBundlesRight_apply s 1, map_sum, Finset.mul_sum, map_sum, bundleCasimir,
    Finset.mul_sum, map_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [onBundlesRight_apply, hsum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← mul_assoc, ← mul_assoc, onBundles_mul_onBundles, one_mul, mul_assoc, hτ]

end Swap

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Algebra ℚ R] {s : Rˣ}
  {K : Type*} [Field K] [CharZero K] {f : R →+* K}
  {ht : Admissible (Units.map (f : R →* K) (s ^ 2))} {n : ℕ} {ε : R} {X : Hk s n}

/-- **The self-crossing.** -/
theorem exists_selfCrossing (hf : Function.Injective f) (hs : IsRootParam s n ε)
    (hX : IsPowerSumElt s f ht n X) :
    ∃ ys, ∀ τ : Hk s (n + n) →ₗ[R] R, IsBundleTrace τ →
      ε ^ (n - 1) * τ (onBundles s (skeinZ s • X) 1 *
          ((bundleCross s (n + n) n n : Hk s (n + n)) -
            ((bundleCross s (n + n) n n)⁻¹ : (Hk s (n + n))ˣ))) =
        τ (onBundles s (skeinZ s • X) (skeinZ s • X)) + skeinE s n ^ 2 * τ ys := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hs.two_le; omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨h, hB⟩ := exists_bundleCross_sub_inv s m fun a ha =>
    exists_casimir_eq_one s f ht hf hs (by omega)
  obtain ⟨Y, hY⟩ := hX.exists_casimir_eq hf hs
  set FTi : Hk s (m + 1) := (((bundleTwist s (m + 1))⁻¹ : (Hk s (m + 1))ˣ) : Hk s (m + 1))
    with hFTi
  set k : R := ε ^ m * skeinZ s * -(-skeinZ s) ^ (m + 1) with hk
  let A : Option (Equiv.Perm (Fin (m + 1))) → Hk s (m + 1) := fun o =>
    o.elim ((-(skeinZ s * skeinZ s)) • X) fun u => k • (X * FTi * permCross s u)
  let B : Option (Equiv.Perm (Fin (m + 1))) → Hk s (m + 1) := fun o =>
    o.elim X fun u => permCross s u⁻¹
  obtain ⟨y₀, hy₀⟩ := exists_forall_bundleTrace_eq s A B (skeinE s (m + 1) ^ 2) fun c d hc hd => by
    have h1 := hX.sq_dvd_twist_inv_sub hf hs (c := c * d)
      fun g => by rw [mul_assoc, hd, ← mul_assoc, hc, mul_assoc]
    have h2 := hX.sq_dvd_mul_sub hf hs hc hd
    rw [hX.stdTrace_eq hf hs] at h2
    rw [← mul_assoc, ← hFTi] at h1
    have h3 : ∑ u, stdTrace s (m + 1) (c * (X * FTi * permCross s u)) *
        stdTrace s (m + 1) (d * permCross s u⁻¹) = stdTrace s (m + 1) (FTi * c * d * X) := by
      simp only [← mul_assoc c]
      rw [sum_stdTrace_mul_stdTrace_permCross, stdTrace_comm, ← mul_assoc, ← mul_assoc,
        stdTrace_comm, ← hc d, mul_assoc FTi]
      simp only [mul_assoc]
    have hε : ε ^ m * ε ^ m = 1 := by rw [← mul_pow, hs.mul_self, one_pow]
    obtain ⟨p, hp⟩ := h1
    obtain ⟨q, hq⟩ := h2
    refine ⟨ε ^ m * skeinZ s ^ 2 * (-skeinZ s) ^ m * p + skeinZ s ^ 2 * q, ?_⟩
    simp only [Fintype.sum_option, A, B, Option.elim_none, Option.elim_some, mul_smul_comm,
      map_smul, smul_eq_mul, mul_assoc k, ← Finset.mul_sum]
    rw [h3, hk, pow_succ (-skeinZ s) m]
    linear_combination (ε ^ m * skeinZ s ^ 2 * (-skeinZ s) ^ m) * hp + skeinZ s ^ 2 * hq +
      (skeinZ s ^ 2 * (-skeinZ s) ^ m * stdTrace s (m + 1) (c * d * X)) * hε
  refine ⟨y₀ + (ε ^ m * skeinZ s) • (h * swapCasimir s m * onBundles s 1 Y), fun τ hτ => ?_⟩
  have hcas := bundleTrace_mul_bundleCasimir s hτ X h
  rw [hY, onBundles_smul_right, mul_smul_comm, map_smul, smul_eq_mul] at hcas
  have hmain : onBundles s X 1 * (onBundles s FTi 1 * swapCasimir s m) =
      ∑ u, onBundles s (X * FTi * permCross s u) (permCross s u⁻¹) := by
    simp only [swapCasimir, Finset.mul_sum, onBundles_mul_onBundles, one_mul, mul_assoc]
  have h0 := hy₀ τ hτ
  simp only [Fintype.sum_option, A, B, Option.elim_none, Option.elim_some, onBundles_smul_left,
    map_smul, smul_eq_mul] at h0
  rw [← Finset.mul_sum, ← map_sum, ← hmain] at h0
  rw [hB, onBundles_smul_left, smul_mul_assoc, map_smul, smul_eq_mul, mul_add,
    mul_smul_comm, map_add, map_smul, smul_eq_mul, hcas, onBundles_smul_left,
    onBundles_smul_right, map_smul, map_smul, map_add, map_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul]
  rw [hk] at h0
  linear_combination h0

end LMOV.Congruence

end

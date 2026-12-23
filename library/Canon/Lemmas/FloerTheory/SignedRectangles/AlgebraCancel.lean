/-
Lemmas only: the composite of two standard pairs with alternating weights is zero.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Plus.CyclicOperators
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Cancellation at the middle corner

The composite classes over one lower class are paired by the reflection of their labels in one
half, which changes the parity of the label.  So weights alternating in the label cancel a count
that is symmetric under the reflection.  Over any commutative ring the symmetry follows from
commuting operators of the loops once the two basic triangles are known, with a unit `σ` for
their relative sign; the weights are then `(-σ⁻¹) ^ k`.

## Main results

* `FloerTheory.SignedRectangles.finsum_label_smul_eq_zero`: symmetric fibres cancel.
* `FloerTheory.SignedRectangles.finsum_label_neg_zpow_smul_eq_zero`: with a relative sign.
* `FloerTheory.SignedRectangles.reflect_twist_of_operators`: the symmetry with a relative sign.
-/

namespace FloerTheory.SignedRectangles

open FloerAnalysis.Surgery (eq_reflect_of_operators)

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A symmetric family cancels against weights that are antisymmetric, over any coefficients. -/
theorem finsum_smul_eq_zero_of_reflect (a : ℤ → R) (c : ℤ → M)
    (ha : ∀ k, a (1 - k) = -a k) (hc : ∀ k, c (1 - k) = c k)
    (hfin : (Function.support fun k => a k • c k).Finite) : ∑ᶠ k, a k • c k = 0 := by
  have hodd : ∀ k, a (1 - k) • c (1 - k) = -(a k • c k) := fun k => by rw [ha, hc, neg_smul]
  rw [finsum_eq_sum _ hfin]
  refine Finset.sum_involution (fun k _ => 1 - k) (fun k _ => by simp [hodd])
    (fun k _ _ => by omega) (fun k hk => ?_) fun k _ => sub_sub_cancel 1 k
  simpa [hodd] using hk

/-- **Symmetric fibres cancel.**  Configurations with labels whose counts are symmetric in the
label add up to zero with antisymmetric weights. -/
theorem finsum_label_smul_eq_zero {T : Type*} [Finite T] (lab : T → ℤ) (w : T → M) (a : ℤ → R)
    (ha : ∀ k, a (1 - k) = -a k)
    (hc : ∀ k, ∑ᶠ t : {t // lab t = 1 - k}, w t.1 = ∑ᶠ t : {t // lab t = k}, w t.1) :
    ∑ᶠ t, a (lab t) • w t = 0 := by
  classical
  have := Fintype.ofFinite T
  have hsupp : Function.support (fun k => a k • ∑ᶠ t : {t // lab t = k}, w t.1) ⊆
      ↑(Finset.univ.image lab) := by
    intro k hk
    by_contra h
    have : IsEmpty {t // lab t = k} :=
      ⟨fun t => h (Finset.mem_image.2 ⟨t.1, Finset.mem_univ _, t.2⟩)⟩
    simp [finsum_of_isEmpty] at hk
  have hzero := finsum_smul_eq_zero_of_reflect a (fun k => ∑ᶠ t : {t // lab t = k}, w t.1) ha hc
    ((Finset.univ.image lab).finite_toSet.subset hsupp)
  rw [finsum_eq_sum_of_support_subset _ hsupp] at hzero
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image lab) (g := lab) fun t ht => Finset.mem_image_of_mem _ ht]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans hzero
  rw [finsum_eq_sum_of_fintype, Finset.smul_sum,
    ← Finset.sum_subtype (Finset.univ.filter fun t => lab t = k) (by simp) fun t => a k • w t]
  exact Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2]

/-- **Cancellation with a relative sign.**  If the counts of the labels are symmetric after the
twist by the powers of a unit, the weights `(-σ⁻¹) ^ k` cancel them. -/
theorem finsum_label_neg_zpow_smul_eq_zero {T : Type*} [Finite T] (lab : T → ℤ) (w : T → M)
    (σ : Rˣ)
    (hc : ∀ k, ((σ ^ (-(1 - k)) : Rˣ) : R) • ∑ᶠ t : {t // lab t = 1 - k}, w t.1 =
      ((σ ^ (-k) : Rˣ) : R) • ∑ᶠ t : {t // lab t = k}, w t.1) :
    ∑ᶠ t, (((-σ⁻¹) ^ lab t : Rˣ) : R) • w t = 0 := by
  have key : ∀ k : ℤ, (((-σ⁻¹) ^ k : Rˣ) : R) =
      (((-1 : Rˣ) ^ k : Rˣ) : R) * ((σ ^ (-k) : Rˣ) : R) := fun k => by
    rw [← Units.val_mul, ← inv_zpow', ← mul_zpow, neg_one_mul]
  refine Eq.trans (finsum_congr fun t => ?_) (finsum_label_smul_eq_zero lab
    (fun t => ((σ ^ (-lab t) : Rˣ) : R) • w t) (fun k => (((-1 : Rˣ) ^ k : Rˣ) : R))
    (fun k => ?_) fun k => ?_)
  · rw [key, mul_smul]
  · rw [zpow_sub, zpow_one, ← zpow_neg, neg_one_mul, Units.val_neg, ← inv_zpow', inv_neg_one]
  · have out : ∀ j, ∑ᶠ t : {t // lab t = j}, ((σ ^ (-lab t.1) : Rˣ) : R) • w t.1 =
        ((σ ^ (-j) : Rˣ) : R) • ∑ᶠ t : {t // lab t = j}, w t.1 := fun j => by
      rw [smul_finsum' _ (Set.toFinite _)]
      exact finsum_congr fun t => by rw [t.2]
    simpa only [out] using hc k

universe v

variable {ι : Type*} {N W X : Type v} [AddCommGroup N] [Module R N] [AddCommGroup W] [Module R W]
  [AddCommGroup X] [Module R X]

/-- **The labelled product is symmetric up to a relative sign.**  As in
`eq_reflect_of_operators`, but with `c 1 = σ • θ`: the family `σ ^ (-k) • c k` is symmetric. -/
theorem reflect_twist_of_operators (EN : ι → Module.End R N) (EW : ι → Module.End R W)
    (EX : ι → Module.End R X) (hcN : ∀ i j, Commute (EN i) (EN j))
    (hcW : ∀ i j, Commute (EW i) (EW j)) (hcX : ∀ i j, Commute (EX i) (EX j)) {θ : N} {w : W}
    (x₀ x₁ : X)
    (hN : ∀ p : Submodule R N, θ ∈ p → (∀ i, ∀ v ∈ p, EN i v ∈ p) → p = ⊤)
    (hW : ∀ p : Submodule R W, w ∈ p → (∀ i, ∀ v ∈ p, EW i v ∈ p) → p = ⊤)
    (c : ℤ → N) (G : ℤ → N →ₗ[R] W) (hG : ∀ l i v, G l (EN i v) = EW i (G l v))
    (a : ℤ → X) (P : ℤ → X →ₗ[R] W) (hP : ∀ m i v, P m (EX i v) = EW i (P m v))
    (ha : ∀ n, ∀ p : Submodule R X, (if Even n then x₀ else x₁) ∈ p →
      (∀ i, ∀ v ∈ p, EX i v ∈ p) → a n ∈ p)
    (h : ∀ k l, G l (c k) = P (k - l) (a (k + l))) (σ : Rˣ) (h₀ : c 0 = θ)
    (h₁ : c 1 = (σ : R) • θ)
    (hG₀ : Function.Bijective (G 0)) (hG₁ : Function.Bijective (G 1)) (k : ℤ) :
    ((σ ^ (-(1 - k)) : Rˣ) : R) • c (1 - k) = ((σ ^ (-k) : Rˣ) : R) • c k := by
  refine (eq_reflect_of_operators EN EW EX hcN hcW hcX x₀ x₁ hN hW
    (fun k => ((σ ^ (-k) : Rˣ) : R) • c k) G hG
    (fun n => ((σ ^ (-((n + 1) / 2)) : Rˣ) : R) • a n)
    (fun m => ((σ ^ (-(m / 2)) : Rˣ) : R) • P m)
    (fun m i v => by simp [hP]) (fun n p hp hinv => p.smul_mem _ (ha n p hp hinv))
    (fun k l => ?_) (by simp [h₀]) ?_ hG₀ hG₁ k).symm
  · simp only [map_smul, LinearMap.smul_apply, smul_smul, ← Units.val_mul, ← zpow_add, h]
    congr 3
    omega
  · simp only [h₁, smul_smul, ← Units.val_mul, ← zpow_add_one]
    simp

end FloerTheory.SignedRectangles

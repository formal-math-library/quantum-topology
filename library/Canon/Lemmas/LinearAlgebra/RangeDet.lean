import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Topology.UnitInterval

/-!
# Determinants on the range of a projection

For a projection `p` of a finite-dimensional real vector space and an operator `a` that commutes
with it, the determinant of `a` on the range of `p` is that of `p a + (1 - p)`. Its sign is constant
on paths of invertible operators. The mean of a finite group of operators is an example of `p`.
-/

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The determinant on the range of the projection `p` of an operator `a` that commutes with `p`. -/
noncomputable def rangeDet (p a : V →L[ℝ] V) : ℝ :=
  (p * a + (1 - p)).det

variable {p a : V →L[ℝ] V}

theorem rangeDet_ne_zero [FiniteDimensional ℝ V] (hp : IsIdempotentElem p) (hpa : Commute p a)
    (ha : Function.Injective a) : rangeDet p a ≠ 0 := by
  have h : Function.Injective ((p * a + (1 - p) : V →L[ℝ] V) : V →ₗ[ℝ] V) := by
    refine (injective_iff_map_eq_zero _).2 fun v (hv : p (a v) + (v - p v) = 0) => ?_
    have h₁ : p (a v) = 0 := by
      have := congrArg p hv
      rwa [map_add, map_sub, show p (p (a v)) = p (a v) from DFunLike.congr_fun hp.eq (a v),
        show p (p v) = p v from DFunLike.congr_fun hp.eq v, sub_self, add_zero, map_zero] at this
    have h₂ : p v = 0 := ha ((DFunLike.congr_fun hpa.eq v).symm.trans (h₁.trans (map_zero a).symm))
    rwa [h₁, h₂, zero_add, sub_zero] at hv
  exact ((LinearMap.isUnit_iff_isUnit_det _).1
    ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 h))).ne_zero

/-- A path of invertible operators keeps the sign of the determinant on a range. -/
theorem rangeDet_path [FiniteDimensional ℝ V] (hp : IsIdempotentElem p)
    {f : unitInterval → V →L[ℝ] V} (hf : Continuous f) (hpf : ∀ t, Commute p (f t))
    (hi : ∀ t, Function.Injective (f t)) : rangeDet p (f 0) < 0 ↔ rangeDet p (f 1) < 0 := by
  have h : Continuous fun t => rangeDet p (f t) :=
    continuous_det.comp ((continuous_const.mul hf).add continuous_const)
  constructor <;> intro h₀ <;> by_contra! h₁
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h ⟨0, h₀.le⟩ ⟨1, h₁⟩
    exact rangeDet_ne_zero hp (hpf t) (hi t) ht
  · obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge h ⟨1, h₀.le⟩ ⟨0, h₁⟩
    exact rangeDet_ne_zero hp (hpf t) (hi t) ht

/-- An operator with no eigenvalue `≤ 0` has no negative determinant on a range. -/
theorem rangeDet_nonneg [FiniteDimensional ℝ V] (hp : IsIdempotentElem p) (hpa : Commute p a)
    (ha : ∀ r : ℝ, 0 ≤ r → ∀ v, a v + r • v = 0 → v = 0) : 0 ≤ rangeDet p a := by
  let f : unitInterval → V →L[ℝ] V := fun t => (t : ℝ) • a + (1 - t : ℝ) • 1
  have hf : Continuous f := by fun_prop
  have hpf : ∀ t, Commute p (f t) := fun t =>
    (hpa.smul_right _).add_right ((Commute.one_right p).smul_right _)
  have h := rangeDet_path hp hf hpf fun t => (injective_iff_map_eq_zero _).2
    fun v (hv : (t : ℝ) • a v + (1 - t : ℝ) • v = 0) => by
      rcases t.2.1.eq_or_lt with ht | ht
      · rwa [← ht, zero_smul, zero_add, sub_zero, one_smul] at hv
      · refine ha ((1 - t) / t) (div_nonneg (sub_nonneg.2 t.2.2) ht.le) v ?_
        have := congrArg ((t : ℝ)⁻¹ • ·) hv
        simpa [smul_add, smul_smul, ht.ne', div_eq_inv_mul] using this
  have h₀ : f 0 = 1 := by simp [f]
  have h₁ : f 1 = a := by simp [f]
  rw [h₀, h₁] at h
  rw [← not_lt, ← h, not_lt, rangeDet, mul_one, add_sub_cancel]
  exact zero_le_one.trans_eq LinearMap.det_id.symm

/-- The determinant on a range is multiplicative in direct sums. -/
theorem rangeDet_prod {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W] [FiniteDimensional ℝ W']
    (e : V ≃ₗ[ℝ] W × W') {q b : W →L[ℝ] W} {q' b' : W' →L[ℝ] W'}
    (hp : ∀ v, e (p v) = (q (e v).1, q' (e v).2)) (ha : ∀ v, e (a v) = (b (e v).1, b' (e v).2)) :
    rangeDet p a = rangeDet q b * rangeDet q' b' := by
  have h : (e.toLinearMap ∘ₗ ((p * a + (1 - p) : V →L[ℝ] V) : V →ₗ[ℝ] V) ∘ₗ e.symm.toLinearMap) =
      LinearMap.prodMap ((q * b + (1 - q) : W →L[ℝ] W) : W →ₗ[ℝ] W)
        ((q' * b' + (1 - q') : W' →L[ℝ] W') : W' →ₗ[ℝ] W') := by
    refine LinearMap.ext fun w => ?_
    show e (p (a (e.symm w)) + (e.symm w - p (e.symm w))) = _
    rw [map_add, map_sub, hp, hp, ha, e.apply_symm_apply]
    rfl
  have h' := congrArg LinearMap.det h
  rwa [LinearMap.det_conj, LinearMap.det_prodMap] at h'

/-- On a range of dimension one, `-1` has determinant `-1`. -/
theorem rangeDet_neg_one [FiniteDimensional ℝ V] {f : V →ₗ[ℝ] ℝ} {u : V} (hu : f u = 1)
    (hp : ∀ v, p v = f v • u) : rangeDet p (-1) = -1 := by
  have h : ((p * -1 + (1 - p) : V →L[ℝ] V) : V →ₗ[ℝ] V) = LinearMap.transvection ((-2 : ℝ) • f) u :=
    LinearMap.ext fun v => by
      show p (-v) + (v - p v) = v + (-2 * f v) • u
      rw [map_neg, hp]
      module
  rw [rangeDet]
  refine (congrArg LinearMap.det h).trans ?_
  rw [LinearMap.transvection.det, LinearMap.smul_apply, hu]
  norm_num

/-- The mean of a finite group of operators, the projection onto its fixed vectors. -/
noncomputable def groupMean {A : Type*} [Group A] [Fintype A] (ρ : A →* (V →L[ℝ] V)) : V →L[ℝ] V :=
  (Fintype.card A : ℝ)⁻¹ • ∑ a, ρ a

theorem groupMean_isIdempotentElem {A : Type*} [Group A] [Fintype A] (ρ : A →* (V →L[ℝ] V)) :
    IsIdempotentElem (groupMean ρ) := by
  have h : (∑ a, ρ a) * ∑ a, ρ a = (Fintype.card A : ℝ) • ∑ a, ρ a := by
    rw [Finset.sum_mul, ← Finset.card_univ, Nat.cast_smul_eq_nsmul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Finset.mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft a) fun g => ρ g
  have h₀ : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [IsIdempotentElem, groupMean, smul_mul_smul_comm, h, smul_smul, mul_assoc,
    inv_mul_cancel₀ h₀, mul_one]

theorem groupMean_commute {A : Type*} [Group A] [Fintype A] {ρ : A →* (V →L[ℝ] V)}
    (h : ∀ g, Commute (ρ g) a) : Commute (groupMean ρ) a :=
  (Commute.sum_left _ _ _ fun g _ => h g).smul_left _

end ContinuousLinearMap

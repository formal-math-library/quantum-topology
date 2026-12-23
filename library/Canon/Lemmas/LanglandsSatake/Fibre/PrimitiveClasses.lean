import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Choose.Sum

/-!
# Primitive classes and coactions of a connected monoid

In a space `R` with a coproduct `M : R → S` into a space containing `R ⊗ R` a nilpotent primitive
element `w` vanishes in characteristic zero: in the binomial expansion of `M (w ^ m) = 0` the term
`m • (w ^ (m - 1) ⊗ w)` would be left.  A coaction `T` on `W` whose part of degree zero is
`y ↦ 1 ⊗ y` is trivial when in every positive degree either that part vanishes or there are no
primitive elements: its first further part would be primitive.

## Main results

* `LanglandsSatake.eq_zero_of_nilpotent_primitive`
* `LanglandsSatake.coaction_eq_one_tmul`
-/

noncomputable section

open scoped TensorProduct

namespace LanglandsSatake

variable {K : Type*} [Field K] {R S W : Type*} [AddCommGroup R] [Module K R] [AddCommGroup S]
  [Module K S] [AddCommGroup W] [Module K W]

/-- A pure tensor with itself vanishes only for the zero vector. -/
theorem eq_zero_of_tmul_self_eq_zero {x : R} (h : x ⊗ₜ[K] x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton K R x) (LinearMap.ker_toSpanSingleton K hx)
  have hφx : φ x = 1 := by simpa using LinearMap.congr_fun hφ 1
  have := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ) h
  simp [hφx] at this

variable (B : R ⊗[K] R →ₗ[K] S) (M : R →ₗ[K] S)

/-- **A nilpotent primitive element vanishes in characteristic zero.** Here `f` is the product
with the element and `Ψ` that with its coproduct. -/
theorem eq_zero_of_nilpotent_primitive [CharZero K] (hB : Function.Injective B)
    (f : Module.End K R) (Ψ : Module.End K S) (e : R) (hone : M e = B (e ⊗ₜ e))
    (hM : ∀ x, M (f x) = Ψ (M x))
    (hΨ : ∀ t, Ψ (B t) = B ((f.rTensor R + f.lTensor R) t))
    {N : ℕ} (hN : (f ^ N) e = 0) : f e = 0 := by
  classical
  have hex : ∃ m, (f ^ m) e = 0 := ⟨N, hN⟩
  by_contra hf
  have hzero : ∀ i, Nat.find hex ≤ i → (f ^ i) e = 0 := fun i hi => by
    rw [← Nat.sub_add_cancel hi, pow_add, Module.End.mul_apply, Nat.find_spec hex, map_zero]
  have hm : 2 ≤ Nat.find hex := by
    by_contra hlt
    exact hf (by simpa using hzero 1 (by omega))
  set m := Nat.find hex with hmdef
  set F : Module.End K (R ⊗[K] R) := f.rTensor R with hF
  set G : Module.End K (R ⊗[K] R) := f.lTensor R with hG
  have hFG : Commute F G :=
    (LinearMap.rTensor_comp_lTensor (f := f) (g := f)).trans
      (LinearMap.lTensor_comp_rTensor (f := f) (g := f)).symm
  have hval : ∀ i j, (F ^ i * G ^ j) (e ⊗ₜ e) = (f ^ i) e ⊗ₜ[K] (f ^ j) e := fun i j => by
    rw [hF, hG, LinearMap.rTensor_pow, LinearMap.lTensor_pow]
    simp [Module.End.mul_apply]
  have hiter : ∀ i, M ((f ^ i) e) = B (((F + G) ^ i) (e ⊗ₜ e)) := by
    intro i
    induction i with
    | zero => simpa using hone
    | succ i ih => rw [pow_succ', Module.End.mul_apply, hM, ih, hΨ, pow_succ', Module.End.mul_apply]
  have h0 : ((F + G) ^ m) (e ⊗ₜ e) = 0 :=
    hB ((hiter m).symm.trans (by rw [hzero m le_rfl, map_zero, map_zero]))
  have h1 : ∑ i ∈ Finset.range (m + 1),
      m.choose i • ((f ^ (m - 2 + i)) e ⊗ₜ[K] (f ^ (m - i)) e) = 0 := by
    have := congrArg (F ^ (m - 2)) h0
    rw [hFG.add_pow, LinearMap.sum_apply, map_sum, map_zero] at this
    refine (Finset.sum_congr rfl fun i _ => ?_).trans this
    rw [← (Nat.cast_commute (m.choose i) (F ^ i * G ^ (m - i))).eq, ← nsmul_eq_mul,
      LinearMap.smul_apply, map_nsmul, ← hval (m - 2 + i) (m - i), pow_add, mul_assoc,
      Module.End.mul_apply]
  rw [Finset.sum_eq_single 1] at h1
  · rw [Nat.choose_one_right, show m - 2 + 1 = m - 1 by omega, ← Nat.cast_smul_eq_nsmul K,
      smul_eq_zero, Nat.cast_eq_zero] at h1
    have h2 := eq_zero_of_tmul_self_eq_zero (h1.resolve_left (by omega))
    exact Nat.find_min hex (by omega : m - 1 < m) h2
  · intro i _ hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · rw [hzero (m - 0) (by omega), TensorProduct.tmul_zero, smul_zero]
    · rw [hzero (m - 2 + i) (by omega), TensorProduct.zero_tmul, smul_zero]
  · exact fun h => (h (Finset.mem_range.2 (by omega))).elim

variable (π : ℕ → Module.End K R) (τ : ℕ → Module.End K S) (T : W →ₗ[K] R ⊗[K] W) (e : R)

/-- **A coaction without primitive parts is trivial.** The maps `π n` are the parts of degree `n`
of `R` and `τ n` those of `S`; `T` satisfies the law of a coaction for `M`. -/
theorem coaction_eq_one_tmul {N : ℕ} (hN : ∑ n ∈ Finset.range N, π n = 1)
    (hM : ∀ n x, τ n (M x) = M (π n x))
    (hB : ∀ n t, τ n (B t) =
      ∑ p ∈ Finset.antidiagonal n, B (TensorProduct.map (π p.1) (π p.2) t))
    (hT : ∀ y, M.rTensor W (T y) =
      B.rTensor W ((TensorProduct.assoc K R R W).symm (T.lTensor R (T y))))
    (h0 : ∀ y, (π 0).rTensor W (T y) = e ⊗ₜ y)
    (hprim : ∀ n, 0 < n → (∀ y, (π n).rTensor W (T y) = 0) ∨
      ∀ a, M (π n a) = B (e ⊗ₜ π n a) + B (π n a ⊗ₜ e) → π n a = 0)
    (y : W) : T y = e ⊗ₜ y := by
  let D : ℕ → W →ₗ[K] R ⊗[K] W := fun n => (π n).rTensor W ∘ₗ T
  have hpos : ∀ n, 0 < n → ∀ y, D n y = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases hprim n hn with h | h
      · exact h
      intro y
      have hassoc : ∀ p : ℕ × ℕ, (B ∘ₗ TensorProduct.map (π p.1) (π p.2)).rTensor W
          ((TensorProduct.assoc K R R W).symm (T.lTensor R (T y))) =
          B.rTensor W ((TensorProduct.assoc K R R W).symm ((D p.2).lTensor R (D p.1 y))) := by
        intro p
        change ((B ∘ₗ TensorProduct.map (π p.1) (π p.2)).rTensor W ∘ₗ
            (TensorProduct.assoc K R R W).symm.toLinearMap ∘ₗ T.lTensor R) (T y) =
          (B.rTensor W ∘ₗ (TensorProduct.assoc K R R W).symm.toLinearMap ∘ₗ (D p.2).lTensor R ∘ₗ
            (π p.1).rTensor W) (T y)
        congr 1
        refine TensorProduct.ext' fun a w => ?_
        simp only [D, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
        induction T w using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp
        | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, hx, hx']
      have hcoc : M.rTensor W (D n y) = ∑ p ∈ Finset.antidiagonal n,
          B.rTensor W ((TensorProduct.assoc K R R W).symm ((D p.2).lTensor R (D p.1 y))) := by
        have := congrArg ((τ n).rTensor W) (hT y)
        rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply,
          show τ n ∘ₗ M = M ∘ₗ π n from LinearMap.ext (hM n),
          show τ n ∘ₗ B = ∑ p ∈ Finset.antidiagonal n, B ∘ₗ TensorProduct.map (π p.1) (π p.2) from
            LinearMap.ext fun t => by simp [hB],
          LinearMap.rTensor_comp_apply] at this
        refine this.trans ?_
        simp only [← LinearMap.coe_rTensorHom, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun p _ => hassoc p
      have hne : (0, n) ≠ (n, 0) := fun h => by
        have := congrArg Prod.fst h
        omega
      rw [Finset.sum_eq_add (0, n) (n, 0) hne] at hcoc
      rotate_left
      · rintro ⟨i, j⟩ hp ⟨hi, hj⟩
        have hij : i + j = n := Finset.mem_antidiagonal.1 hp
        have hj' : j ≠ n := fun h => hi (Prod.ext (by dsimp only; omega) h)
        rcases Nat.eq_zero_or_pos j with rfl | hj₀
        · exact (hj (Prod.ext (by dsimp only; omega) rfl)).elim
        · rw [show D j = 0 from LinearMap.ext (ih j (by omega) hj₀)]
          simp
      · exact fun h => (h (Finset.mem_antidiagonal.2 (zero_add n))).elim
      · exact fun h => (h (Finset.mem_antidiagonal.2 (add_zero n))).elim
      have hD0 : D 0 = TensorProduct.mk K R W e := LinearMap.ext h0
      have hl : ∀ t : R ⊗[K] W, B.rTensor W ((TensorProduct.assoc K R R W).symm (e ⊗ₜ t)) =
          (B ∘ₗ TensorProduct.mk K R R e).rTensor W t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp
        | add x x' hx hx' => simp only [TensorProduct.tmul_add, map_add, hx, hx']
      have hr : ∀ t : R ⊗[K] W, B.rTensor W
          ((TensorProduct.assoc K R R W).symm ((TensorProduct.mk K R W e).lTensor R t)) =
          (B ∘ₗ (TensorProduct.mk K R R).flip e).rTensor W t := fun t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul b v => simp
        | add x x' hx hx' => simp only [map_add, hx, hx']
      rw [hD0, TensorProduct.mk_apply, LinearMap.lTensor_tmul, hl, hr] at hcoc
      set L : R →ₗ[K] S := M - B ∘ₗ TensorProduct.mk K R R e -
        B ∘ₗ (TensorProduct.mk K R R).flip e with hL
      have hinj : Function.Injective (L ∘ₗ (LinearMap.range (π n)).subtype) := by
        refine (injective_iff_map_eq_zero _).2 ?_
        rintro ⟨x, a, rfl⟩ hx
        refine Subtype.ext (h a ?_)
        simpa [hL, sub_sub, sub_eq_zero] using hx
      have hzero : L.rTensor W (D n y) = 0 := by
        simp only [hL, LinearMap.rTensor_sub, LinearMap.sub_apply, hcoc]
        abel
      have hfac : D n y = (LinearMap.range (π n)).subtype.rTensor W
          ((π n).rangeRestrict.rTensor W (T y)) :=
        LinearMap.rTensor_comp_apply (M := W) (g := (LinearMap.range (π n)).subtype)
          (f := (π n).rangeRestrict) (T y)
      rw [hfac, ← LinearMap.rTensor_comp_apply] at hzero
      rw [hfac, Module.Flat.rTensor_preserves_injective_linearMap _ hinj
        (hzero.trans (map_zero _).symm), map_zero]
  have hsum := LinearMap.congr_fun
    (congrArg (LinearMap.rTensorHom W) hN) (T y)
  simp only [map_sum, LinearMap.coe_rTensorHom, LinearMap.sum_apply] at hsum
  rw [Module.End.one_eq_id, LinearMap.rTensor_id_apply] at hsum
  refine hsum.symm.trans ((Finset.sum_eq_single 0 (fun n _ hn => ?_) ?_).trans (h0 y))
  · exact hpos n (Nat.pos_of_ne_zero hn) y
  · intro h
    obtain rfl : N = 0 := by simpa using h
    simp only [Finset.range_zero, Finset.sum_empty] at hsum
    rw [← hsum, map_zero]

end LanglandsSatake

end

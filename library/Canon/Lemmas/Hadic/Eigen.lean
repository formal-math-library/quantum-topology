import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.Module
import Canon.Lemmas.Hadic.Basic

/-!
# Eigenvectors of endomorphisms of modules over a power series ring

Let `W` be a module over the ring `K⟦X⟧` of power series over a field and `T` a `K⟦X⟧`-linear
endomorphism of `W`.  This file lifts eigenvectors of `T` modulo `X` to eigenvectors of `T` and
shows that they are unique.

## Main results

* `Hadic.exists_eigenvector_lift`: if `W` is `X`-adically complete, `m₀` is an eigenvector of `T`
  modulo `X` for `μ₀ : K` and `W = K m₀ + range (T - μ₀) + X W`, then `T` has an eigenvector
  congruent to `m₀` for an eigenvalue with constant term `μ₀`.
* `Hadic.eq_zero_of_map_eq_smul`: if `W` is separated and torsion free and `T - ν₀` is injective
  modulo `X`, then `T` has no eigenvector for an eigenvalue with constant term `ν₀`.
* `Hadic.exists_smul_eq_of_map_eq_smul`: if the kernel of `T - μ₀` modulo `X` is spanned by an
  eigenvector `m` for an eigenvalue `μ` with constant term `μ₀`, then every eigenvector for `μ`
  is a multiple of `m`.
-/

open PowerSeries

namespace Hadic

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K⟦X⟧ W]

/-- An element of an `X`-adically separated `K⟦X⟧`-module that is divisible by every power of
`X` is zero. -/
private theorem eq_zero_of_forall_exists_X_pow_smul [IsHausdorff (Ideal.span {(X : K⟦X⟧)}) W]
    {w : W} (h : ∀ n : ℕ, ∃ y : W, w = (X : K⟦X⟧) ^ n • y) : w = 0 := by
  refine IsHausdorff.haus' (I := Ideal.span {(X : K⟦X⟧)}) w fun n => ?_
  obtain ⟨y, rfl⟩ := h n
  rw [SModEq.zero, Ideal.span_singleton_pow]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top

/-- An eigenvector equation `T v = ν • v` holds modulo `X` with the constant coefficient of
`ν` in place of `ν`. -/
private theorem exists_map_sub_eq_X_smul (T : Module.End K⟦X⟧ W) (ν : K⟦X⟧) {v : W}
    (hv : T v = ν • v) :
    ∃ y : W, T v - (C (constantCoeff ν) : K⟦X⟧) • v = (X : K⟦X⟧) • y := by
  obtain ⟨s, hs⟩ : (X : K⟦X⟧) ∣ ν - C (constantCoeff ν) := by
    rw [X_dvd_iff]; simp
  exact ⟨s • v, by rw [hv, ← sub_smul, hs, mul_smul]⟩

/-- **No eigenvector without an eigenvector modulo `X`.**  Let `W` be an `X`-adically separated,
torsion free module over `K⟦X⟧` and `T` an endomorphism.  If every `v` with `T v - ν₀ • v` in
`X W` lies in `X W`, where `ν₀` is the constant coefficient of `ν`, then `T w = ν • w` implies
`w = 0`. -/
theorem eq_zero_of_map_eq_smul [IsHausdorff (Ideal.span {(X : K⟦X⟧)}) W]
    [Module.IsTorsionFree K⟦X⟧ W] (T : Module.End K⟦X⟧ W) (ν : K⟦X⟧) {w : W}
    (hw : T w = ν • w)
    (hinj : ∀ v : W, (∃ y : W, T v - (C (constantCoeff ν) : K⟦X⟧) • v = (X : K⟦X⟧) • y) →
      ∃ y : W, v = (X : K⟦X⟧) • y) : w = 0 := by
  refine eq_zero_of_forall_exists_X_pow_smul (K := K) fun n => ?_
  suffices h : ∃ y : W, w = (X : K⟦X⟧) ^ n • y ∧ T y = ν • y from h.imp fun _ hy => hy.1
  induction n with
  | zero => exact ⟨w, by rw [pow_zero, one_smul], hw⟩
  | succ n ih =>
    obtain ⟨y, rfl, hy⟩ := ih
    obtain ⟨z, rfl⟩ := hinj y (exists_map_sub_eq_X_smul T ν hy)
    refine ⟨z, by rw [pow_succ, mul_smul], ?_⟩
    rw [map_smul, smul_comm ν] at hy
    exact (smul_right_inj X_ne_zero).1 hy

/-- One step of the division of an eigenvector `v` by `m`: if the kernel of `T - μ₀` modulo `X`
is spanned by `m`, then `v = c • m + X • y` with `c` a constant and `y` again an eigenvector. -/
private theorem exists_eq_C_smul_add_X_smul [Module.IsTorsionFree K⟦X⟧ W]
    (T : Module.End K⟦X⟧ W) (μ : K⟦X⟧) {m : W} (hm : T m = μ • m)
    (hker : ∀ v : W, (∃ y : W, T v - (C (constantCoeff μ) : K⟦X⟧) • v = (X : K⟦X⟧) • y) →
      ∃ (c : K) (y : W), v = (C c : K⟦X⟧) • m + (X : K⟦X⟧) • y) {v : W} (hv : T v = μ • v) :
    ∃ (c : K) (y : W), v = (C c : K⟦X⟧) • m + (X : K⟦X⟧) • y ∧ T y = μ • y := by
  obtain ⟨c, y, rfl⟩ := hker v (exists_map_sub_eq_X_smul T μ hv)
  refine ⟨c, y, rfl, ?_⟩
  rw [map_add, map_smul, map_smul, hm, smul_add, smul_comm μ (C c), add_right_inj,
    smul_comm μ X] at hv
  exact (smul_right_inj X_ne_zero).1 hv

/-- **Uniqueness of eigenvectors.**  Let `W` be an `X`-adically separated, torsion free module
over `K⟦X⟧`, `T` an endomorphism and `m` an eigenvector for `μ`.  If every `v` with
`T v - μ₀ • v` in `X W`, where `μ₀` is the constant coefficient of `μ`, is of the form
`c • m + X • y` with `c` in `K`, then every eigenvector of `T` for `μ` is a multiple of `m` by a
power series. -/
theorem exists_smul_eq_of_map_eq_smul [IsHausdorff (Ideal.span {(X : K⟦X⟧)}) W]
    [Module.IsTorsionFree K⟦X⟧ W] (T : Module.End K⟦X⟧ W) (μ : K⟦X⟧) {m w : W}
    (hm : T m = μ • m) (hw : T w = μ • w)
    (hker : ∀ v : W, (∃ y : W, T v - (C (constantCoeff μ) : K⟦X⟧) • v = (X : K⟦X⟧) • y) →
      ∃ (c : K) (y : W), v = (C c : K⟦X⟧) • m + (X : K⟦X⟧) • y) :
    ∃ c : K⟦X⟧, w = c • m := by
  choose! c y hy hTy using fun (v : W) (hv : T v = μ • v) =>
    exists_eq_C_smul_add_X_smul T μ hm hker hv
  have key : ∀ (n : ℕ) (v : W), T v = μ • v →
      ∃ z : W, v - (mk fun k => c (y^[k] v)) • m = (X : K⟦X⟧) ^ n • z := by
    intro n
    induction n with
    | zero => exact fun v _ => ⟨_, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      intro v hv
      obtain ⟨z, hz⟩ := ih (y v) (hTy v hv)
      refine ⟨z, ?_⟩
      have hmk : (mk fun k => c (y^[k] v)) = C (c v) + X * mk fun k => c (y^[k] (y v)) := by
        ext k
        cases k <;> simp [coeff_succ_X_mul]
      rw [hmk, add_smul, mul_smul, pow_succ', mul_smul, ← hz, smul_sub, sub_eq_iff_eq_add]
      exact (hy v hv).trans (by abel)
  refine ⟨mk fun k => c (y^[k] w), ?_⟩
  rw [← sub_eq_zero]
  exact eq_zero_of_forall_exists_X_pow_smul (K := K) fun n => key n w hw

/-- The defect of a corrected approximate eigenvector.  Let `T` be an endomorphism of a module
over a commutative ring, and let `T m - μ • m = h ^ (n + 1) • r` with `m = m₀ + h • y`,
`μ = a + h * ν` and `r = c • m₀ + (T v - a • v) + h • z`.  Then the defect of the corrected pair
`(m - h ^ (n + 1) • v, μ + h ^ (n + 1) * c)` is divisible by `h ^ (n + 2)`. -/
theorem map_sub_smul_sub_eq_pow_smul {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]
    [Module R V] (T : Module.End R V) (h a c ν μ : R) (n : ℕ) {m₀ m y r v z : V}
    (hr : T m - μ • m = h ^ (n + 1) • r) (hy : m - m₀ = h • y) (hν : μ - a = h * ν)
    (hcvz : r = c • m₀ + (T v - a • v) + h • z) :
    T (m - h ^ (n + 1) • v) - (μ + h ^ (n + 1) * c) • (m - h ^ (n + 1) • v) =
      h ^ (n + 2) • (-c • y + ν • v + z + (h ^ n * c) • v) := by
  have hTm : T m = μ • m + h ^ (n + 1) • r := eq_add_of_sub_eq' hr
  have hm' : m = m₀ + h • y := eq_add_of_sub_eq' hy
  have hμ' : μ = a + h * ν := eq_add_of_sub_eq' hν
  rw [map_sub, map_smul, hTm, hcvz, hμ', hm']
  module

/-- The defect of a pair approximated by an approximate eigenvector.  Let `T` be an endomorphism
of a module over a commutative ring, and let `T a - u • a = h ^ (n + 1) • r`.  If `m` differs
from `a` by a multiple of `h ^ n` and `μ` from `u` by a multiple of `h ^ (n + 1)`, then
`T m - μ • m` is a multiple of `h ^ n`. -/
theorem map_sub_smul_eq_pow_smul_of_approx {R : Type*} [CommRing R] {V : Type*}
    [AddCommGroup V] [Module R V] (T : Module.End R V) (h u w μ : R) (n : ℕ) {a m z r : V}
    (hz : a - m = h ^ n • z) (hw : μ - u = h ^ (n + 1) * w)
    (hr : T a - u • a = h ^ (n + 1) • r) :
    T m - μ • m = h ^ n • (h • r - T z - (h * w) • a + u • z + (h ^ (n + 1) * w) • z) := by
  have e1 : m = a - h ^ n • z := by rw [← hz]; abel
  have e2 : μ = u + h ^ (n + 1) * w := by rw [← hw]; ring
  have e3 : T a = u • a + h ^ (n + 1) • r := eq_add_of_sub_eq' hr
  rw [e2, e1, map_sub, map_smul, e3]
  module

/-- One step of the successive approximation of an eigenvector: if `T m - μ • m` is divisible
by `X ^ (n + 1)`, with `m ≡ m₀` and `μ ≡ μ₀` modulo `X`, and if every vector is of the form
`c • m₀ + (T v - μ₀ • v) + X • y`, then `m` and `μ` can be corrected by multiples of
`X ^ (n + 1)` so that the defect becomes divisible by `X ^ (n + 2)`. -/
theorem exists_eigenvector_step (T : Module.End K⟦X⟧ W) (μ₀ : K) (m₀ : W)
    (hsurj : ∀ r : W, ∃ (c : K) (v y : W),
      r = (C c : K⟦X⟧) • m₀ + (T v - (C μ₀ : K⟦X⟧) • v) + (X : K⟦X⟧) • y)
    (n : ℕ) {m : W} {μ : K⟦X⟧} (hr : ∃ r : W, T m - μ • m = (X : K⟦X⟧) ^ (n + 1) • r)
    (hm : ∃ y : W, m - m₀ = (X : K⟦X⟧) • y) (hμ : ∃ ν : K⟦X⟧, μ - C μ₀ = X * ν) :
    ∃ (m' : W) (μ' : K⟦X⟧), (∃ r : W, T m' - μ' • m' = (X : K⟦X⟧) ^ (n + 2) • r) ∧
      (∃ y : W, m' - m₀ = (X : K⟦X⟧) • y) ∧ (∃ ν : K⟦X⟧, μ' - C μ₀ = X * ν) ∧
      (∃ v : W, m' - m = (X : K⟦X⟧) ^ (n + 1) • v) ∧ ∃ ν : K⟦X⟧, μ' - μ = X ^ (n + 1) * ν := by
  obtain ⟨r, hr⟩ := hr
  obtain ⟨y, hy⟩ := hm
  obtain ⟨ν, hν⟩ := hμ
  obtain ⟨c, v, z, hcvz⟩ := hsurj r
  refine ⟨m - (X : K⟦X⟧) ^ (n + 1) • v, μ + X ^ (n + 1) * C c,
    ⟨-(C c : K⟦X⟧) • y + ν • v + z + ((X : K⟦X⟧) ^ n * C c) • v, ?_⟩,
    ⟨y - (X : K⟦X⟧) ^ n • v, ?_⟩, ⟨ν + X ^ n * C c, ?_⟩, ⟨-v, ?_⟩, ⟨C c, ?_⟩⟩
  · exact map_sub_smul_sub_eq_pow_smul T X (C μ₀) (C c) ν μ n hr hy hν hcvz
  · rw [sub_right_comm, hy, smul_sub, pow_succ', mul_smul]
  · rw [add_sub_right_comm, hν]
    ring
  · rw [sub_sub_cancel_left, smul_neg]
  · rw [add_sub_cancel_left]

/-- **Eigenvectors by successive approximation.**  Let `W` be an `X`-adically complete module
over `K⟦X⟧` and `T` an endomorphism of `W`.  If `m₀` is an eigenvector of `T` modulo `X` for the
eigenvalue `μ₀ : K`, and every vector is of the form `c • m₀ + (T v - μ₀ • v) + X • y` with
`c : K`, then `T` has an eigenvector `m ≡ m₀` modulo `X` for an eigenvalue `μ : K⟦X⟧` with
constant term `μ₀`. -/
theorem exists_eigenvector_lift [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) W]
    (T : Module.End K⟦X⟧ W) (μ₀ : K) (m₀ : W)
    (h₀ : ∃ y : W, T m₀ - (C μ₀ : K⟦X⟧) • m₀ = (X : K⟦X⟧) • y)
    (hsurj : ∀ r : W, ∃ (c : K) (v y : W),
      r = (C c : K⟦X⟧) • m₀ + (T v - (C μ₀ : K⟦X⟧) • v) + (X : K⟦X⟧) • y) :
    ∃ (μ : K⟦X⟧) (m : W), constantCoeff μ = μ₀ ∧ (∃ y : W, m - m₀ = (X : K⟦X⟧) • y) ∧
      T m = μ • m := by
  -- the invariant of the `n`-th approximation
  let P : ℕ → W × K⟦X⟧ → Prop := fun n p =>
    (∃ r : W, T p.1 - p.2 • p.1 = (X : K⟦X⟧) ^ (n + 1) • r) ∧
      (∃ y : W, p.1 - m₀ = (X : K⟦X⟧) • y) ∧ ∃ ν : K⟦X⟧, p.2 - C μ₀ = X * ν
  have h0 : P 0 (m₀, C μ₀) := by
    obtain ⟨y₀, hy₀⟩ := h₀
    exact ⟨⟨y₀, by simpa using hy₀⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have step : ∀ (n : ℕ) (p : {p : W × K⟦X⟧ // P n p}), ∃ p' : {p : W × K⟦X⟧ // P (n + 1) p},
      (∃ v : W, p'.1.1 - p.1.1 = (X : K⟦X⟧) ^ (n + 1) • v) ∧
        ∃ ν : K⟦X⟧, p'.1.2 - p.1.2 = X ^ (n + 1) * ν := by
    rintro n ⟨⟨m, μ⟩, h1, h2, h3⟩
    obtain ⟨m', μ', h1', h2', h3', h4, h5⟩ := exists_eigenvector_step T μ₀ m₀ hsurj n h1 h2 h3
    exact ⟨⟨(m', μ'), h1', h2', h3'⟩, h4, h5⟩
  choose g hg using step
  -- the sequence of approximations
  let F : (n : ℕ) → {p : W × K⟦X⟧ // P n p} := fun n =>
    Nat.rec ⟨(m₀, C μ₀), h0⟩ (fun k s => g k s) n
  have ha : ∀ n, ∃ v : W, (F (n + 1)).1.1 - (F n).1.1 = (X : K⟦X⟧) ^ (n + 1) • v := fun n =>
    (hg n (F n)).1
  have hu : ∀ n, ∃ ν : K⟦X⟧, (F (n + 1)).1.2 - (F n).1.2 = X ^ (n + 1) * ν := fun n =>
    (hg n (F n)).2
  have ha' : ∀ i d, ∃ z : W, (F (i + d)).1.1 - (F i).1.1 = (X : K⟦X⟧) ^ (i + 1) • z := by
    intro i d
    induction d with
    | zero => exact ⟨0, by simp⟩
    | succ d ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨v, hv⟩ := ha (i + d)
      refine ⟨z + (X : K⟦X⟧) ^ d • v, ?_⟩
      have e : (F (i + (d + 1))).1.1 - (F i).1.1 =
          ((F (i + d + 1)).1.1 - (F (i + d)).1.1) + ((F (i + d)).1.1 - (F i).1.1) := by
        rw [← add_assoc]
        abel
      rw [e, hz, hv, show i + d + 1 = d + (i + 1) by ring, pow_add, smul_add, mul_smul,
        smul_comm ((X : K⟦X⟧) ^ d), add_comm]
  have hu' : ∀ i d, (X : K⟦X⟧) ^ (i + 1) ∣ (F (i + d)).1.2 - (F i).1.2 := by
    intro i d
    induction d with
    | zero => simp
    | succ d ih =>
      obtain ⟨ν, hν⟩ := hu (i + d)
      have e : (F (i + (d + 1))).1.2 - (F i).1.2 =
          ((F (i + d + 1)).1.2 - (F (i + d)).1.2) + ((F (i + d)).1.2 - (F i).1.2) := by
        rw [← add_assoc]
        ring
      rw [e, hν]
      exact dvd_add (Dvd.dvd.mul_right (pow_dvd_pow X (by omega)) ν) ih
  -- the limit of the vectors
  obtain ⟨m, hm⟩ := IsPrecomplete.prec (I := Ideal.span {(X : K⟦X⟧)})
    (inferInstance : IsPrecomplete (Ideal.span {(X : K⟦X⟧)}) W) (f := fun n => (F n).1.1)
    (fun {i j} hij => by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      obtain ⟨z, hz⟩ := ha' i d
      refine ((smodEq_span_pow_iff (X : K⟦X⟧)).2 ⟨(X : K⟦X⟧) • z, ?_⟩).symm
      rw [hz, pow_succ, mul_smul])
  have hm' : ∀ n, ∃ z : W, (F n).1.1 - m = (X : K⟦X⟧) ^ n • z := fun n =>
    (smodEq_span_pow_iff (X : K⟦X⟧)).1 (hm n)
  -- the limit of the scalars
  let μ : K⟦X⟧ := PowerSeries.mk fun j => coeff j (F j).1.2
  have hμ : ∀ n, ∃ w : K⟦X⟧, μ - (F n).1.2 = X ^ (n + 1) * w := by
    intro n
    have : (X : K⟦X⟧) ^ (n + 1) ∣ μ - (F n).1.2 := by
      rw [X_pow_dvd_iff]
      intro j hj
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hj)
      have h1 := (X_pow_dvd_iff.1 (hu' j d)) j (Nat.lt_succ_self j)
      rw [map_sub] at h1 ⊢
      rw [coeff_mk]
      rw [sub_eq_zero] at h1 ⊢
      exact h1.symm
    exact this
  refine ⟨μ, m, ?_, ?_, ?_⟩
  · show constantCoeff μ = μ₀
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    show coeff 0 (C μ₀ : K⟦X⟧) = μ₀
    simp
  · obtain ⟨z, hz⟩ := hm' 1
    obtain ⟨y, hy⟩ := (F 1).2.2.1
    refine ⟨y - z, ?_⟩
    rw [pow_one] at hz
    rw [smul_sub, ← hy, ← hz]
    abel
  · rw [← sub_eq_zero]
    refine (isHausdorff_span_iff (X : K⟦X⟧)).1 inferInstance _ fun n => ?_
    obtain ⟨z, hz⟩ := hm' n
    obtain ⟨w, hw⟩ := hμ n
    obtain ⟨r, hr⟩ := (F n).2.1
    exact ⟨_, map_sub_smul_eq_pow_smul_of_approx T X (F n).1.2 w μ n hz hw hr⟩

end Hadic

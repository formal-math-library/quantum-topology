/-
Acyclicity of a scaled deformation from that of its leading pieces, coefficient by coefficient.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Degenerations of deformed differentials

Let `D p` be linear maps on a module `T` with a decreasing filtration `F` for which `D 0` raises
the step by one and every other `D p` lowers it by one at most.  Scaling by powers of a parameter
`ε` turns `∑ p, s ^ p D p`, at `s ε ^ 2` in place of `s`, into a map of series in `ε` whose part
without `ε` is `D 0 + s D 1` on the pieces of the filtration.  A series is a function `ℤ → T`
that vanishes below some index, and `seriesMap` is this map of series.

If the pieces are acyclic under `D 0 + s D 1`, so are the series: in particular the deformation
at a transcendental value of the parameter.

## Main declarations

* `FloerLinks.Detection.seriesMap`: the scaled deformation on series.
* `FloerLinks.Detection.exists_seriesMap_eq`: its acyclicity.
-/

namespace FloerLinks.Detection

variable {R T : Type*} [CommRing R] [AddCommGroup T] [Module R T]

/-- The map of series `ε⁻¹ ∑ p < M, (s ε ^ 2) ^ p D p`, coefficient by coefficient. -/
def seriesMap (D : ℕ → T →ₗ[R] T) (s : R) (M : ℕ) : (ℤ → T) →ₗ[R] (ℤ → T) where
  toFun x n := ∑ p ∈ Finset.range M, s ^ p • D p (x (n + 1 - 2 * p))
  map_add' x y := funext fun n => by simp [Finset.sum_add_distrib]
  map_smul' r x := funext fun n => by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => smul_comm _ _ _

/-- The map of series at one coefficient. -/
theorem seriesMap_apply (D : ℕ → T →ₗ[R] T) (s : R) (M : ℕ) (x : ℤ → T) (n : ℤ) :
    seriesMap D s M x n = ∑ p ∈ Finset.range M, s ^ p • D p (x (n + 1 - 2 * p)) :=
  rfl

variable {D : ℕ → T →ₗ[R] T} {s : R} {M : ℕ} {F : ℤ → Submodule R T}

/-- The map of series commutes with a shift of the index. -/
theorem seriesMap_comp_add (x : ℤ → T) (k n : ℤ) :
    seriesMap D s M (fun m => x (m + k)) n = seriesMap D s M x (n + k) := by
  simp only [seriesMap_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show n + 1 - 2 * (p : ℤ) + k = n + k + 1 - 2 * p by ring]

variable (hanti : Antitone F)
  (h₁ : ∀ p n, F (n + 1) ≤ (F n).comap (D (p + 1)))

include hanti h₁ in
/-- Modulo the next step only the first two maps count. -/
theorem seriesMap_sub_mem (hM : 2 ≤ M) {x : ℤ → T} (hx : ∀ n, x n ∈ F (-n)) (n : ℤ) :
    seriesMap D s M x n - (D 0 (x (n + 1)) + s • D 1 (x (n - 1))) ∈ F (-n + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 2 := ⟨M - 2, by omega⟩
  rw [seriesMap_apply, Finset.sum_range_succ', Finset.sum_range_succ']
  have h : ∑ p ∈ Finset.range M, s ^ (p + 1 + 1) • D (p + 1 + 1) (x (n + 1 - 2 * (p + 1 + 1 : ℕ))) ∈
      F (-n + 1) := Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _
    (h₁ (p + 1) _ (hanti (by push_cast; omega) (hx _)))
  convert h using 1
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, pow_zero,
    pow_one, one_smul, show n + 1 - 2 = n - 1 by ring]
  abel

variable (hM : 2 ≤ M) {a b : ℤ} (hbot : F b = ⊥) (htop : F a = ⊤)
  (hpage : ∀ v : ℤ → T, (∀ n, v n ∈ F n) →
    (∀ n, D 0 (v (n - 1)) + s • D 1 (v (n + 1)) ∈ F (n + 1)) →
      ∃ y : ℤ → T, (∀ n, y n ∈ F n) ∧
        ∀ n, v n - (D 0 (y (n - 1)) + s • D 1 (y (n + 1))) ∈ F (n + 1))
  (hsq : ∀ x : ℤ → T, seriesMap D s M (seriesMap D s M x) = 0)

include hanti h₁ hM hpage hsq in
/-- One step of the approximation of a primitive. -/
theorem exists_seriesMap_step {x : ℤ → T} (hx : ∀ n, x n ∈ F (-n))
    (hcyc : seriesMap D s M x = 0) :
    ∃ y x' : ℤ → T, (∀ n, y n ∈ F (-n)) ∧ (∀ n, x' n ∈ F (-n)) ∧
      seriesMap D s M x' = 0 ∧ ∀ n, x n = seriesMap D s M y n + x' (n - 1) := by
  obtain ⟨w, hw, hwx⟩ := hpage (fun m => x (-m)) (fun m => by simpa using hx (-m)) fun m => by
    have h := seriesMap_sub_mem hanti h₁ hM (s := s) hx (-m)
    rw [hcyc, Pi.zero_apply, zero_sub, neg_mem_iff, show -m + 1 = -(m - 1) by ring,
      show -m - 1 = -(m + 1) by ring, neg_neg] at h
    exact h
  let y : ℤ → T := fun n => w (-n)
  have hy : ∀ n, y n ∈ F (-n) := fun n => hw (-n)
  refine ⟨y, fun n => x (n + 1) - seriesMap D s M y (n + 1), hy, fun n => ?_, ?_, fun n => by simp⟩
  · have h := Submodule.sub_mem _ (hwx (-(n + 1)))
      (seriesMap_sub_mem hanti h₁ hM (s := s) hy (n + 1))
    rw [show -(n + 1) + 1 = -n by ring] at h
    convert h using 1
    simp only [y, show -(n + 1) - 1 = -(n + 1 + 1) by ring,
      show -n = -(n + 1 - 1) by ring, neg_neg]
    abel
  · funext n
    have h : (fun m => x (m + 1) - seriesMap D s M y (m + 1)) =
        fun m => (x - seriesMap D s M y) (m + 1) := rfl
    rw [h, seriesMap_comp_add, map_sub, hcyc, hsq, sub_zero]
    rfl

include hanti h₁ hM hbot htop hpage hsq in
/-- **The series are acyclic** when the leading pieces are: a cycle that vanishes below some index
is the image of a series that vanishes below some index. -/
theorem exists_seriesMap_eq {x : ℤ → T} {N : ℤ} (hx : ∀ n < N, x n = 0)
    (hcyc : seriesMap D s M x = 0) :
    ∃ (y : ℤ → T) (N' : ℤ), (∀ n < N', y n = 0) ∧ seriesMap D s M y = x := by
  -- normalise the index so that all coefficients lie in the opposite steps
  obtain ⟨k, hk⟩ : ∃ k : ℤ, -a + k ≤ N := ⟨N + a, by omega⟩
  have hx' : ∀ n, x (n + k) ∈ F (-n) := fun n => by
    rcases lt_or_ge n (-a) with h | h
    · rw [hx _ (by omega)]
      exact zero_mem _
    · exact hanti (by omega : -n ≤ a) (by rw [htop]; trivial)
  suffices ∀ z : ℤ → T, (∀ n, z n ∈ F (-n)) → seriesMap D s M z = 0 →
      ∃ y : ℤ → T, (∀ n, y n ∈ F (-n)) ∧ seriesMap D s M y = z by
    obtain ⟨y, hy, hyz⟩ := this _ hx' (funext fun n => by
      rw [seriesMap_comp_add, hcyc]; rfl)
    refine ⟨fun m => y (m - k), -b + k, fun n hn => ?_, funext fun n => ?_⟩
    · have h := hanti (by omega : b ≤ -(n - k)) (hy (n - k))
      rwa [hbot, Submodule.mem_bot] at h
    · have h := seriesMap_comp_add (D := D) (s := s) (M := M) y (-k) n
      simp only [← sub_eq_add_neg] at h
      rw [h, hyz]
      simp
  intro z hz hzc
  classical
  choose Y Z hY hZ hZc hYZ using fun (w : {w : ℤ → T // (∀ n, w n ∈ F (-n)) ∧
    seriesMap D s M w = 0}) => exists_seriesMap_step hanti h₁ hM hpage hsq w.2.1 w.2.2
  let seq : ℕ → {w : ℤ → T // (∀ n, w n ∈ F (-n)) ∧ seriesMap D s M w = 0} := fun j =>
    Nat.rec ⟨z, hz, hzc⟩ (fun _ w => ⟨Z w, hZ w, hZc w⟩) j
  let part : ℕ → ℤ → T := fun j n => ∑ i ∈ Finset.range j, Y (seq i) (n - i)
  have hexp : ∀ j n, z n = seriesMap D s M (part j) n + (seq j).1 (n - j) := by
    intro j
    induction j with
    | zero => intro n; simp [part, seriesMap_apply, seq]
    | succ j ih =>
      intro n
      have hsucc : part (j + 1) = part j + fun m => Y (seq j) (m + -(j : ℤ)) :=
        funext fun m => Finset.sum_range_succ _ _
      rw [hsucc, map_add, Pi.add_apply, seriesMap_comp_add, ih n, hYZ (seq j), ← sub_eq_add_neg,
        add_assoc]
      simp [seq, sub_sub]
  let y : ℤ → T := fun n => part (n + b + 1).toNat n
  have hvanish : ∀ {w : ℤ → T}, (∀ n, w n ∈ F (-n)) → ∀ {n}, n ≤ -b → w n = 0 :=
    fun {w} hw {n} hn => by
      have h := hanti (by omega : b ≤ -n) (hw n)
      rwa [hbot, Submodule.mem_bot] at h
  have hstable : ∀ j n, (n + b + 1).toNat ≤ j → part j n = y n := by
    intro j n hj
    refine (Finset.sum_subset (Finset.range_subset_range.2 hj) fun i _ hi => ?_).symm
    rw [Finset.mem_range] at hi
    exact hvanish (hY (seq i)) (by omega)
  refine ⟨y, fun n => Submodule.sum_mem _ fun i _ => hanti (by omega) (hY (seq i) (n - i)),
    funext fun n => ?_⟩
  rw [hexp (n + b + 2).toNat n, hvanish (seq _).2.1 (by omega), add_zero, seriesMap_apply,
    seriesMap_apply]
  exact Finset.sum_congr rfl fun p _ => by rw [hstable _ _ (by omega)]

end FloerLinks.Detection

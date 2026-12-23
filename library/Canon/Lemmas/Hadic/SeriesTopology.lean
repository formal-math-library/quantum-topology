/-
The topology of a ring of formal power series over a topological ring.
-/
import Canon.Lemmas.Hadic.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series over a topological ring

The powers of a two-sided ideal `J` give a topology on a ring `S`, which need not be commutative.
The ring is complete if every sequence `f` with `f (n + 1) - f n ∈ Jⁿ` has exactly one limit.

* `Hadic.existsUnique_limit_bot`: a discrete ring is complete.
* `Hadic.existsUnique_limit_ker`: an algebra over power series that is complete for the `h`-adic
  topology is complete for the kernel of a reduction modulo `h`.
* `Hadic.mem_comap_constantCoeff_pow_iff`: on the ring of formal power series in `h` over `S` the
  powers of the ideal of `J` and `h` give the topology of the convergence of all coefficients.
* `Hadic.existsUnique_limit_powerSeries`: if `S` is complete, so is the ring of power series.
-/

open PowerSeries Finset

namespace Hadic

variable {S : Type*} [Ring S] {J : Ideal S} [J.IsTwoSided]

/-- A discrete ring is complete. -/
theorem existsUnique_limit_bot (f : ℕ → S)
    (hf : ∀ n, f (n + 1) - f n ∈ (⊥ : Ideal S) ^ n) :
    ∃! b, ∀ n, b - f n ∈ (⊥ : Ideal S) ^ n := by
  have h (n : ℕ) : (⊥ : Ideal S) ^ (n + 1) = ⊥ := by
    rw [Ideal.IsTwoSided.pow_succ, Ideal.bot_mul]
  have hc (n : ℕ) : f (n + 1) = f 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← ih, ← sub_eq_zero]
      simpa only [h, Ideal.mem_bot] using hf (n + 1)
  refine ⟨f 1, fun n => ?_, fun b hb => sub_eq_zero.1 (by simpa only [h, Ideal.mem_bot] using hb 1)⟩
  cases n with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n =>
    rw [hc n, sub_self]
    exact zero_mem _

section Reduction

variable {k : Type*} [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] {π : A →+* B}

/-- The powers of the kernel of the reduction are the multiples of the powers of `h`. -/
theorem mem_ker_pow_iff (hπ : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b) {n : ℕ} {a : A} :
    a ∈ RingHom.ker π ^ n ↔ ∃ b, a = (X ^ n : k⟦X⟧) • b := by
  have h (a : A) : a ∈ RingHom.ker π ↔ ∃ b, a = (X : k⟦X⟧) • b := hπ a
  induction n generalizing a with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    let K : Ideal A :=
      { carrier := {a | ∃ b, a = (X ^ (n + 1) : k⟦X⟧) • b}
        add_mem' := by
          rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
          exact ⟨b + c, (smul_add _ _ _).symm⟩
        zero_mem' := ⟨0, (smul_zero _).symm⟩
        smul_mem' := by
          rintro r _ ⟨b, rfl⟩
          exact ⟨r * b, mul_smul_comm _ _ _⟩ }
    constructor
    · intro ha
      have hK : RingHom.ker π ^ (n + 1) ≤ K := by
        rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
        intro r hr s hs
        obtain ⟨b, rfl⟩ := (h r).1 hr
        obtain ⟨c, rfl⟩ := ih.1 hs
        exact ⟨b * c, by rw [smul_mul_smul_comm, ← pow_succ']⟩
      exact hK ha
    · rintro ⟨b, rfl⟩
      have h1 : (X ^ (n + 1) : k⟦X⟧) • b = (X : k⟦X⟧) • (1 : A) * (X ^ n : k⟦X⟧) • b := by
        rw [smul_mul_smul_comm, ← pow_succ', one_mul]
      rw [h1, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul ((h _).2 ⟨1, rfl⟩) (ih.2 ⟨b, rfl⟩)

/-- An algebra over power series that is complete for the `h`-adic topology is complete for the
kernel of a reduction modulo `h`. -/
theorem existsUnique_limit_ker [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hπ : ∀ a, π a = 0 ↔ ∃ b, a = (X : k⟦X⟧) • b) (f : ℕ → A)
    (hf : ∀ n, f (n + 1) - f n ∈ RingHom.ker π ^ n) :
    ∃! a, ∀ n, a - f n ∈ RingHom.ker π ^ n := by
  simp only [mem_ker_pow_iff hπ] at hf ⊢
  choose b hb using hf
  obtain ⟨L, hL⟩ := exists_seriesLimit (X : k⟦X⟧) b
  have hsum (n : ℕ) : L + f 0 - f n = L - ∑ i ∈ range n, (X ^ i : k⟦X⟧) • b i := by
    rw [sum_congr rfl fun i _ => (hb i).symm, sum_range_sub]
    abel
  refine ⟨L + f 0, fun n => (hsum n).symm ▸ hL n, fun a ha => sub_eq_zero.1 ?_⟩
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨y, hy⟩ := ha n
  obtain ⟨z, hz⟩ := hL n
  exact ⟨y - z, by rw [smul_sub, ← hy, ← hz, ← hsum, sub_sub_sub_cancel_right]⟩

end Reduction

/-- A constant series lies in the `n`-th power of the ideal of `J` and `h` if the constant lies in
the `n`-th power of `J`. -/
theorem C_mem_comap_constantCoeff_pow {n : ℕ} {s : S} (hs : s ∈ J ^ n) :
    C s ∈ J.comap (constantCoeff (R := S)) ^ n := by
  have h : J ^ n ≤ (J.comap (constantCoeff (R := S)) ^ n).comap (C (R := S)) := by
    clear hs
    induction n with
    | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
    | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
      intro r hr s hs
      rw [Ideal.mem_comap, map_mul]
      exact Ideal.mul_mem_mul (by simpa using hr) (ih hs)
  exact h hs

/-- A series lies in the `n`-th power of the ideal of `J` and `h` if its coefficient of order `i`
lies in `Jⁿ⁻ⁱ`, for every `i`. -/
theorem mem_comap_constantCoeff_pow_iff {n : ℕ} {a : S⟦X⟧} :
    a ∈ J.comap (constantCoeff (R := S)) ^ n ↔ ∀ i, coeff i a ∈ J ^ (n - i) := by
  induction n generalizing a with
  | zero => simp [Submodule.pow_zero, Ideal.one_eq_top]
  | succ n ih =>
    constructor
    · let K : Ideal S⟦X⟧ :=
        { carrier := {a | ∀ i, coeff i a ∈ J ^ (n + 1 - i)}
          add_mem' := fun ha hb i => by
            rw [map_add]
            exact add_mem (ha i) (hb i)
          zero_mem' := fun i => by
            rw [map_zero]
            exact zero_mem _
          smul_mem' := fun r a ha i => by
            rw [smul_eq_mul, coeff_mul]
            refine sum_mem fun p hp => Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right ?_ (ha p.2))
            have := mem_antidiagonal.1 hp
            omega }
      have hK : J.comap (constantCoeff (R := S)) ^ (n + 1) ≤ K := by
        rw [Ideal.IsTwoSided.pow_succ, Ideal.mul_le]
        intro r hr s hs i
        rw [coeff_mul]
        refine sum_mem fun p hp => ?_
        have h1 := mem_antidiagonal.1 hp
        have h2 := ih.1 hs p.2
        obtain h0 | h0 := Nat.eq_zero_or_pos p.1
        · refine Ideal.pow_le_pow_right (show n + 1 - i ≤ n - p.2 + 1 by omega) ?_
          rw [Ideal.IsTwoSided.pow_succ, h0, coeff_zero_eq_constantCoeff]
          exact Ideal.mul_mem_mul hr h2
        · exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) h2)
      exact fun ha => hK ha
    · intro ha
      rw [eq_X_mul_shift_add_const a]
      refine add_mem ?_ (C_mem_comap_constantCoeff_pow (by simpa using ha 0))
      rw [Ideal.IsTwoSided.pow_succ]
      refine Ideal.mul_mem_mul (by simp) (ih.2 fun i => ?_)
      rw [coeff_mk]
      simpa using ha (i + 1)

/-- If every Cauchy sequence in `S` has exactly one limit, this holds for power series over `S`. -/
theorem existsUnique_limit_powerSeries
    (hS : ∀ f : ℕ → S, (∀ n, f (n + 1) - f n ∈ J ^ n) → ∃! s, ∀ n, s - f n ∈ J ^ n)
    {f : ℕ → S⟦X⟧} (hf : ∀ n, f (n + 1) - f n ∈ J.comap (constantCoeff (R := S)) ^ n) :
    ∃! a, ∀ n, a - f n ∈ J.comap (constantCoeff (R := S)) ^ n := by
  have h (i) := hS (fun n => coeff i (f (n + i))) fun n => by
    have h1 := mem_comap_constantCoeff_pow_iff.1 (hf (n + i)) i
    rwa [map_sub, Nat.add_sub_cancel, Nat.add_right_comm] at h1
  choose b hb hu using h
  refine ⟨PowerSeries.mk b, fun n => mem_comap_constantCoeff_pow_iff.2 fun i => ?_, fun a ha =>
    PowerSeries.ext fun i => ?_⟩
  · obtain h1 | h1 := le_total i n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h1
      simpa using hb i m
    · simp [Nat.sub_eq_zero_of_le h1, Submodule.pow_zero, Ideal.one_eq_top]
  · rw [coeff_mk]
    refine hu i _ fun n => ?_
    simpa using mem_comap_constantCoeff_pow_iff.1 (ha (n + i)) i

end Hadic

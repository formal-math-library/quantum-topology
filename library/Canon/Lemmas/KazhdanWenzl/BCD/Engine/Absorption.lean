/-
The two-sided ideal of the cup over a cap on the last strands of a generated tower.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.JucysMurphy
import Mathlib.Algebra.Algebra.Operations
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# The ideal of the last cup over a cap

In a generated tower, the products of the level `n + 2` with the last cup over a cap are the
products of the level `n + 1` with it, on both sides. The levels are finite-dimensional.

## Main results

* `TubaWenzl.Tower.exists_absorb`: the absorption.
* `TubaWenzl.Tower.moduleFinite_of_isGenerated`: the finiteness.
-/

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)] (T : Tower P A)

namespace Tower

/-- The crossing times the level below times the cup over a cap, on both sides. -/
theorem exists_g_mul_incl_mul_e (h : T.IsGenerated) :
    ∀ (n : ℕ) (x : A (n + 1)), (∃ x' : A (n + 1),
      (T.g n : A (n + 2)) * T.incl (n + 1) x * T.e n = T.incl (n + 1) x' * T.e n) ∧
      ∃ x' : A (n + 1), T.e n * T.incl (n + 1) x * (T.g n : A (n + 2)) =
        T.e n * T.incl (n + 1) x'
  | 0, x => by
    obtain ⟨a, rfl⟩ := h.1 x
    refine ⟨⟨(P.r : k)⁻¹ • T.incl 0 a, ?_⟩, ⟨(P.r : k)⁻¹ • T.incl 0 a, ?_⟩⟩
    · rw [(T.commute_g 0 a).eq, mul_assoc, T.g_mul_e, map_smul, mul_smul_comm, smul_mul_assoc]
    · rw [mul_assoc, ← (T.commute_g 0 a).eq, ← mul_assoc, T.e_mul_g, map_smul, smul_mul_assoc,
        mul_smul_comm]
  | n + 1, x => by
    have hx : x ∈ Submodule.span k _ := (h.2 n).symm ▸ Submodule.mem_top
    have key : ∀ (a b : A (n + 1)) (X X' : A (n + 2)),
        (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) X * T.e (n + 1) =
          T.incl (n + 2) X' * T.e (n + 1) →
        (T.g (n + 1) : A (n + 3)) * T.incl (n + 2) (T.incl (n + 1) a * X * T.incl (n + 1) b) *
          T.e (n + 1) = T.incl (n + 2) (T.incl (n + 1) a * X' * T.incl (n + 1) b) * T.e (n + 1) :=
            by
      intro a b X X' hX
      simp only [map_mul, ← mul_assoc]
      rw [(T.commute_g (n + 1) a).eq, mul_assoc _ (T.incl (n + 2) (T.incl (n + 1) b)),
        ← (T.commute_e (n + 1) b).eq, ← mul_assoc, mul_assoc (T.incl (n + 2) (T.incl (n + 1) a)),
        mul_assoc (T.incl (n + 2) (T.incl (n + 1) a)), hX, ← mul_assoc, mul_assoc _ (T.e _),
        (T.commute_e (n + 1) b).eq, ← mul_assoc]
    have key' : ∀ (a b : A (n + 1)) (X X' : A (n + 2)),
        T.e (n + 1) * T.incl (n + 2) X * (T.g (n + 1) : A (n + 3)) =
          T.e (n + 1) * T.incl (n + 2) X' →
        T.e (n + 1) * T.incl (n + 2) (T.incl (n + 1) a * X * T.incl (n + 1) b) *
          (T.g (n + 1) : A (n + 3)) =
            T.e (n + 1) * T.incl (n + 2) (T.incl (n + 1) a * X' * T.incl (n + 1) b) := by
      intro a b X X' hX
      simp only [map_mul, ← mul_assoc]
      rw [(T.commute_e (n + 1) a).eq, mul_assoc _ (T.incl (n + 2) (T.incl (n + 1) b)),
        ← (T.commute_g (n + 1) b).eq, ← mul_assoc, mul_assoc (T.incl (n + 2) (T.incl (n + 1) a)),
        mul_assoc (T.incl (n + 2) (T.incl (n + 1) a)), hX, ← mul_assoc]
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, b, rfl | rfl | rfl⟩ := hz
      · rw [← mul_one (T.incl (n + 1) a)]
        refine ⟨⟨_, key a b 1 ((P.r : k)⁻¹ • 1) ?_⟩, ⟨_, key' a b 1 ((P.r : k)⁻¹ • 1) ?_⟩⟩
        · rw [map_one, mul_one, map_smul, map_one, smul_one_mul, T.g_mul_e]
        · rw [map_one, mul_one, map_smul, map_one, mul_smul_comm, mul_one, T.e_mul_g]
      · exact ⟨⟨_, key a b _ (T.e n) (T.g_g_e' n)⟩, ⟨_, key' a b _ (T.e n) (T.e_g_g' n)⟩⟩
      · exact ⟨⟨_, key a b _ _ (T.g_succ_mul_e_mul_e_succ n)⟩,
          ⟨_, key' a b _ _ (T.e_succ_mul_e_mul_g_succ n)⟩⟩
    | zero =>
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨a', ha⟩, ⟨a'', ha'⟩⟩ := ha
      obtain ⟨⟨b', hb⟩, ⟨b'', hb'⟩⟩ := hb
      exact ⟨⟨a' + b', by rw [map_add, mul_add, add_mul, ha, hb, map_add, add_mul]⟩,
        ⟨a'' + b'', by rw [map_add, mul_add, add_mul, ha', hb', map_add, mul_add]⟩⟩
    | smul c a _ ha =>
      obtain ⟨⟨a', ha⟩, ⟨a'', ha'⟩⟩ := ha
      exact ⟨⟨c • a', by rw [map_smul, mul_smul_comm, smul_mul_assoc, ha, map_smul,
          smul_mul_assoc]⟩,
        ⟨c • a'', by rw [map_smul, mul_smul_comm, smul_mul_assoc, ha', map_smul, mul_smul_comm]⟩⟩

/-- **The cup over a cap absorbs the last crossing from either side.** -/
theorem exists_absorb (h : T.IsGenerated) (n : ℕ) (c : A (n + 2)) :
    (∃ x : A (n + 1), c * T.e n = T.incl (n + 1) x * T.e n) ∧
      ∃ x : A (n + 1), T.e n * c = T.e n * T.incl (n + 1) x := by
  have hc : c ∈ Submodule.span k _ := (h.2 n).symm ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl | rfl | rfl⟩ := hz
    · exact ⟨⟨a * b, by rw [map_mul]⟩, ⟨a * b, by rw [map_mul]⟩⟩
    · obtain ⟨b', hb⟩ := (T.exists_g_mul_incl_mul_e h n b).1
      obtain ⟨a', ha⟩ := (T.exists_g_mul_incl_mul_e h n a).2
      refine ⟨⟨a * b', ?_⟩, ⟨a' * b, ?_⟩⟩
      · rw [map_mul, mul_assoc (T.incl (n + 1) a), mul_assoc (T.incl (n + 1) a), hb, ← mul_assoc]
      · rw [map_mul, ← mul_assoc, ← mul_assoc, ha, mul_assoc]
    · refine ⟨⟨a * T.incl n (T.cond n b), ?_⟩, ⟨T.incl n (T.cond n a) * b, ?_⟩⟩
      · rw [map_mul, mul_assoc (T.incl (n + 1) a), mul_assoc (T.incl (n + 1) a), T.e_mul_mul_e,
          ← mul_assoc]
      · rw [map_mul, ← mul_assoc, ← mul_assoc, T.e_mul_mul_e, ← (T.commute_e n _).eq, mul_assoc]
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add a b _ _ ha hb =>
    obtain ⟨⟨a', ha⟩, ⟨a'', ha'⟩⟩ := ha
    obtain ⟨⟨b', hb⟩, ⟨b'', hb'⟩⟩ := hb
    exact ⟨⟨a' + b', by rw [add_mul, ha, hb, map_add, add_mul]⟩,
      ⟨a'' + b'', by rw [mul_add, ha', hb', map_add, mul_add]⟩⟩
  | smul c a _ ha =>
    obtain ⟨⟨a', ha⟩, ⟨a'', ha'⟩⟩ := ha
    exact ⟨⟨c • a', by rw [smul_mul_assoc, ha, map_smul, smul_mul_assoc]⟩,
      ⟨c • a'', by rw [mul_smul_comm, ha', map_smul, mul_smul_comm]⟩⟩

/-- The levels of a generated tower over a field are finite-dimensional. -/
theorem moduleFinite_of_isGenerated (h : T.IsGenerated)
    (h0 : Function.Surjective (algebraMap k (A 0))) : ∀ n, Module.Finite k (A n)
  | 0 => Module.Finite.of_surjective (Algebra.linearMap k (A 0)) h0
  | 1 =>
    have := moduleFinite_of_isGenerated h h0 0
    Module.Finite.of_surjective (T.incl 0).toLinearMap h.1
  | n + 2 => by
    have := moduleFinite_of_isGenerated h h0 (n + 1)
    have hL : (LinearMap.range (T.incl (n + 1)).toLinearMap).FG := by
      rw [← Module.Finite.iff_fg]
      infer_instance
    refine ⟨?_⟩
    suffices htop : (⊤ : Submodule k (A (n + 2))) =
        LinearMap.range (T.incl (n + 1)).toLinearMap *
            Submodule.span k ({1, (T.g n : A (n + 2)), T.e n} : Set (A (n + 2))) *
          LinearMap.range (T.incl (n + 1)).toLinearMap by
      rw [htop]
      exact (hL.mul (Submodule.fg_span (Set.toFinite _))).mul hL
    refine le_antisymm ?_ le_top
    rw [← h.2 n, Submodule.span_le]
    rintro x ⟨a, b, hx⟩
    have key : ∀ X ∈ ({1, (T.g n : A (n + 2)), T.e n} : Set (A (n + 2))),
        T.incl (n + 1) a * X * T.incl (n + 1) b ∈
          LinearMap.range (T.incl (n + 1)).toLinearMap *
              Submodule.span k ({1, (T.g n : A (n + 2)), T.e n} : Set (A (n + 2))) *
            LinearMap.range (T.incl (n + 1)).toLinearMap :=
      fun X hX => Submodule.mul_mem_mul
        (Submodule.mul_mem_mul ⟨a, rfl⟩ (Submodule.subset_span hX)) ⟨b, rfl⟩
    rcases hx with rfl | rfl | rfl
    · have h1 := key 1 (by simp)
      rwa [mul_one] at h1
    exacts [key _ (by simp), key _ (by simp)]

end Tower

end TubaWenzl

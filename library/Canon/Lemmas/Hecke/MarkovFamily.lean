import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.OcneanuTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# From a compatible family of traces on the tower to a Markov trace on the limit

A family of normalised traces `tr n` on the Hecke algebras `HeckeAlgebraB k (q - 1) q n` that is
compatible with the tower maps and multiplies by `z` when the last generator is inserted
induces a Markov trace on the limit, with parameter `η` determined by `z = q - η (1 + q)`.
Conversely a Markov trace restricts to such a family, so for `1 + q ≠ 0` it is determined by its
parameter, which is its value on the first idempotent generator.
-/

namespace HeckeAlgebraB

variable {k : Type*} [Field k]

/-- The parameter of a Markov trace is its value on the first idempotent generator: a linear
functional is a Markov trace with the value `η` there exactly when it is normalised, a trace, and
has the Markov property with the factor `η`. -/
theorem isMarkovTrace_and_apply_idem_iff {q η : k} {Tr : Limit k (q - 1) q →ₗ[k] k} :
    IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η ↔
      Tr 1 = 1 ∧ (∀ x y : Limit k (q - 1) q, Tr (x * y) = Tr (y * x)) ∧
        ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
          Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
            η * Tr (toLimit (q - 1) q (n + 1) x) := by
  constructor
  · rintro ⟨⟨h1, ht, η', hm⟩, hη⟩
    have h0 := hm 0 1
    rw [map_one, one_mul, h1, mul_one] at h0
    have e : η' = η := h0.symm.trans hη
    subst e
    exact ⟨h1, ht, hm⟩
  · rintro ⟨h1, ht, hm⟩
    have h0 := hm 0 1
    rw [map_one, one_mul, h1, mul_one] at h0
    exact ⟨⟨h1, ht, η, hm⟩, h0⟩

/-- A family of traces on the stages of the tower with the Markov property for the generators,
with parameter `q - η * (1 + q)`, induces a Markov trace for the idempotent generators, and that
trace takes the value `η` on the first idempotent. -/
theorem exists_isMarkovTrace_of_family (q η : k) (hq : 1 + q ≠ 0)
    (tr : ∀ n, HeckeAlgebraB k (q - 1) q n →ₗ[k] k)
    (h1 : ∀ n, tr n 1 = 1)
    (hincl : ∀ n x, tr (n + 1) (incl (q - 1) q (Nat.le_succ n) x) = tr n x)
    (htr : ∀ n x y, tr n (x * y) = tr n (y * x))
    (hM : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (Fin.last n)) =
        (q - η * (1 + q)) * tr (n + 1) x) :
    ∃ Tr : Limit k (q - 1) q →ₗ[k] k,
      IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η := by
  have key : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      tr (n + 2) (incl (q - 1) q (Nat.le_succ (n + 1)) x * idem q (Fin.last n)) =
        η * tr (n + 1) x := by
    intro n x
    have h := hM n x
    have h' := hincl (n + 1) x
    rw [idem, mul_smul_comm, mul_sub, mul_smul_comm, mul_one, map_smul, map_sub, map_smul, h, h',
      smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  let Tr : Limit k (q - 1) q →ₗ[k] k := Limit.liftLinear (q - 1) q tr hincl
  have hTr : ∀ n x, Tr (toLimit (q - 1) q n x) = tr n x := fun n x => rfl
  have markov : ∀ (n : ℕ) (x : HeckeAlgebraB k (q - 1) q (n + 1)),
      Tr (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit (q - 1) q (n + 1) x) := by
    intro n x
    rw [← toLimit_incl (q - 1) q (Nat.le_succ (n + 1)) x, ← map_mul, hTr, hTr, key, hincl]
  have hone : Tr 1 = 1 := by rw [← map_one (toLimit (q - 1) q 0), hTr, h1]
  refine ⟨Tr, isMarkovTrace_and_apply_idem_iff.mpr ⟨hone, ?_, markov⟩⟩
  intro x y
  obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ (q - 1) q x y
  rw [← map_mul, ← map_mul, hTr, hTr, htr]

/-- For `1 + q ≠ 0` the generator is recovered from its idempotent: `g_i = q - (1 + q) e_i`. -/
theorem T_eq_sub_smul_idem (q : k) (hq : 1 + q ≠ 0) {n : ℕ} (i : Fin (n - 1)) :
    T (q - 1) q i = q • (1 : HeckeAlgebraB k (q - 1) q n) - (1 + q) • idem q i := by
  rw [idem, smul_smul, mul_inv_cancel₀ hq, one_smul, sub_sub_cancel]

/-- For `1 + q ≠ 0` a Markov trace is determined by its parameter, its value `η` on the first
idempotent generator: its restrictions to the stages of the tower form the family of traces of
Ocneanu with parameter `q - η (1 + q)`, which is unique. -/
theorem IsMarkovTrace.unique {q : k} (hq : 1 + q ≠ 0) {Tr Tr' : Limit k (q - 1) q →ₗ[k] k}
    (h : IsMarkovTrace q Tr) (h' : IsMarkovTrace q Tr')
    (he : Tr (toLimit (q - 1) q 2 (idem q 0)) = Tr' (toLimit (q - 1) q 2 (idem q 0))) :
    Tr = Tr' := by
  have key : ∀ {η : k} {S : Limit k (q - 1) q →ₗ[k] k},
      IsMarkovTrace q S ∧ S (toLimit (q - 1) q 2 (idem q 0)) = η →
      (∀ n, (S.comp (toLimit (q - 1) q n).toLinearMap) 1 = 1) ∧
      (∀ n (x : HeckeAlgebraB k (q - 1) q n),
        (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (incl (q - 1) q (Nat.le_succ n) x) =
          (S.comp (toLimit (q - 1) q n).toLinearMap) x) ∧
      (∀ n (x y : HeckeAlgebraB k (q - 1) q (n + 1)),
        (S.comp (toLimit (q - 1) q (n + 2)).toLinearMap)
          (incl (q - 1) q (Nat.le_succ (n + 1)) x * T (q - 1) q (n := n + 2) (Fin.last n) *
            incl (q - 1) q (Nat.le_succ (n + 1)) y) =
          (q - η * (1 + q)) * (S.comp (toLimit (q - 1) q (n + 1)).toLinearMap) (x * y)) := by
    intro η S hS
    obtain ⟨hS1, hSt, hSm⟩ := isMarkovTrace_and_apply_idem_iff.mp hS
    refine ⟨fun n => ?_, fun n x => ?_, fun n x y => ?_⟩
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, hS1]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, toLimit_incl]
    · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, toLimit_incl]
      have h0 : S (toLimit (q - 1) q (n + 1) x *
          toLimit (q - 1) q (n + 2) (idem q (Fin.last n)) * toLimit (q - 1) q (n + 1) y) =
            η * S (toLimit (q - 1) q (n + 1) x * toLimit (q - 1) q (n + 1) y) := by
        rw [hSt, ← mul_assoc, ← map_mul, hSm, map_mul, hSt]
      rw [T_eq_sub_smul_idem q hq (n := n + 2) (Fin.last n), map_sub, map_smul, map_smul,
        map_one, mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_one, map_sub, map_smul, map_smul, h0, smul_eq_mul, smul_eq_mul]
      ring
  obtain ⟨a1, a2, a3⟩ := key ⟨h, he⟩
  obtain ⟨b1, b2, b3⟩ := key ⟨h', rfl⟩
  have hfam := ocneanu_family_unique (q - 1) q
    (q - Tr' (toLimit (q - 1) q 2 (idem q 0)) * (1 + q))
    (fun n => Tr.comp (toLimit (q - 1) q n).toLinearMap)
    (fun n => Tr'.comp (toLimit (q - 1) q n).toLinearMap) a1 b1 a2 b2 a3 b3
  refine LinearMap.ext fun y => ?_
  obtain ⟨n, x, rfl⟩ := exists_toLimit_eq (q - 1) q y
  exact congrArg (fun f : ∀ n, HeckeAlgebraB k (q - 1) q n →ₗ[k] k => f n x) hfam

end HeckeAlgebraB

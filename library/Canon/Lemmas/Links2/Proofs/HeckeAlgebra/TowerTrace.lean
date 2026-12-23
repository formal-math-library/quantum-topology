/-
The trace of the Hecke algebras given by a tower of algebras is the Ocneanu trace.
-/
import Canon.Hecke.OcneanuTrace
import Canon.Lemmas.KazhdanWenzl.TowerTrace

/-!
# The trace of a tower and the Ocneanu trace

A tower of algebras with its partial traces and a linear form `ε` on its level `0` give linear forms
`KazhdanWenzl.Tower.heckeTrace` on the Hecke algebras.  They are `ε 1` times the Ocneanu trace
`HeckeAlgebraB.ocneanuTrace` with the parameter `q - (1 + q) η / d`, so they are an Ocneanu trace
exactly if `ε 1 = 1` and `d ≠ 0`.

## Main statements

* `Published2.Links.HeckeAlgebra.heckeTrace_eq_smul_ocneanuTrace`
* `Published2.Links.HeckeAlgebra.exists_heckeTrace_eq_ocneanuTrace_iff`
-/

open KazhdanWenzl HeckeAlgebraB

namespace Published2.Links.HeckeAlgebra

variable {F : Type*} [Field F] {A : ℕ → Type*} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]
  (T : Tower F A) (ε : A 0 →ₗ[F] F) {q : F} (hq : T.τ * (1 + q) ^ 2 = q)

/-- The value at `1` of the normalised trace of a tower. -/
theorem heckeTrace_one (hd : T.d ≠ 0) (m : ℕ) : T.heckeTrace ε q hq m 1 = ε 1 := by
  rw [T.heckeTrace_apply, map_one, T.trace_one, map_smul, smul_eq_mul, ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hd, one_pow, one_mul]

/-- The normalised trace of the Hecke algebras given by a tower and a linear form `ε` on its level
`0` is `ε 1` times the Ocneanu trace with the parameter `q - (1 + q) η / d`. -/
theorem heckeTrace_eq_smul_ocneanuTrace (hd : T.d ≠ 0) (m : ℕ) :
    T.heckeTrace ε q hq m =
      ε 1 • ocneanuTrace (q - 1) q (q - (1 + q) * (T.η / T.d)) m := by
  set z := q - (1 + q) * (T.η / T.d)
  have h : IsOcneanuTrace (q - 1) q z (ocneanuTrace (q - 1) q z) :=
    Classical.choose_spec (exists_isOcneanuTrace (q - 1) q z)
  have e := ocneanu_family_unique (q - 1) q z
    (fun n => T.heckeTrace ε q hq n + (1 - ε 1) • ocneanuTrace (q - 1) q z n)
    (ocneanuTrace (q - 1) q z)
    (fun n => by simp [heckeTrace_one T ε hq hd, h.map_one]) h.map_one
    (fun n x => by simp [T.heckeTrace_incl ε hd q hq, h.map_incl]) h.map_incl
    (fun n x y => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, T.heckeTrace_mid ε hd q hq, h.markov,
        smul_eq_mul]
      ring) h.markov
  have em := congrFun e m
  rw [← eq_sub_iff_add_eq] at em
  rw [em]
  module

/-- The normalised traces of the Hecke algebras given by a tower and a linear form `ε` on its level
`0` are an Ocneanu trace exactly if `ε 1 = 1` and the scalar `d` of the tower is not zero. -/
theorem exists_heckeTrace_eq_ocneanuTrace_iff :
    (∃ z, ∀ m, T.heckeTrace ε q hq m = ocneanuTrace (q - 1) q z m) ↔ ε 1 = 1 ∧ T.d ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩
    have h : IsOcneanuTrace (q - 1) q z (ocneanuTrace (q - 1) q z) :=
      Classical.choose_spec (exists_isOcneanuTrace (q - 1) q z)
    have h0 : T.heckeTrace ε q hq 0 1 = 1 := by rw [hz, h.map_one]
    have h1 : T.heckeTrace ε q hq 1 1 = 1 := by rw [hz, h.map_one]
    refine ⟨?_, fun hd => ?_⟩
    · simpa [T.heckeTrace_apply] using h0
    · simp [T.heckeTrace_apply, hd] at h1
  · rintro ⟨h1, hd⟩
    exact ⟨_, fun m => by rw [heckeTrace_eq_smul_ocneanuTrace T ε hq hd, h1, one_smul]⟩

end Published2.Links.HeckeAlgebra

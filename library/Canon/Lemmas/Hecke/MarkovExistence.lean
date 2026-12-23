import Canon.Hecke.MarkovTrace
import Canon.Lemmas.Hecke.Bead.MarkovWeight
import Canon.Lemmas.Hecke.LimitTrace
import Canon.Lemmas.Hecke.LimitLift
import Mathlib.Tactic.LinearCombination

/-!
# Existence and uniqueness of the Markov trace with a given weight

For `q ≠ -1` a Markov trace on the tower of Hecke algebras with parameter `q` is the same as a
Markov functional with parameter `q - (1 + q) η` on the generators, so exactly one has a given
weight `η`.  The characters `g ↦ q` and `g ↦ -1` are those of weight `0` and `1`.

## Main results

* `HeckeAlgebraB.existsUnique_isMarkovTrace_weight`: existence and uniqueness.
* `HeckeAlgebraB.isMarkovTrace_limitCharacter`: the characters are Markov traces.
-/

namespace HeckeAlgebraB

variable {F : Type*} [Field F] {q : F}

/-- The Markov property with weight `η` on the idempotents is that with parameter
`q - (1 + q) η` on the generators. -/
theorem apply_mul_idem_iff_apply_mul_T (hq : 1 + q ≠ 0) (η : F)
    (Tr : Limit F (q - 1) q →ₗ[F] F) (n : ℕ) (x : HeckeAlgebraB F (q - 1) q (n + 1)) :
    Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (idem q (Fin.last n))) =
        η * Tr (toLimit _ _ (n + 1) x) ↔
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
        (q - (1 + q) * η) * Tr (toLimit _ _ (n + 1) x) := by
  rw [idem, map_smul, map_sub, map_smul, map_one, mul_smul_comm, mul_sub, mul_smul_comm,
    mul_one, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ hq]
  constructor <;> intro h <;> linear_combination -h

/-- **For `q ≠ -1` exactly one Markov trace has a given weight.** -/
theorem existsUnique_isMarkovTrace_weight (hq : 1 + q ≠ 0) (η : F) :
    ∃! Tr : Limit F (q - 1) q →ₗ[F] F,
      IsMarkovTrace q Tr ∧ Tr (toLimit (q - 1) q 2 (idem q 0)) = η := by
  obtain ⟨Tr, h1, h2, h3⟩ := exists_limit_trace (q - 1) q (q - (1 + q) * η)
  have hη := fun n x => (apply_mul_idem_iff_apply_mul_T hq η Tr n x).2 (h3 n x)
  refine ⟨Tr, ⟨⟨h1, h2, η, hη⟩, ?_⟩, fun Tr' ⟨h', hw'⟩ =>
    limit_trace_unique h'.1 h'.2.1
      (fun n x => (apply_mul_idem_iff_apply_mul_T hq η Tr' n x).1 (h'.apply_mul_idem hw' n x))
      h1 h2 h3⟩
  have h0 := hη 0 1
  rw [map_one, one_mul, h1, mul_one] at h0
  exact h0

/-- A Markov trace of weight `η` has the value `q - (1 + q) η` on the first generator. -/
theorem IsMarkovTrace.apply_T (hq : 1 + q ≠ 0) {Tr : Limit F (q - 1) q →ₗ[F] F}
    (h : IsMarkovTrace q Tr) {η : F} (hη : Tr (toLimit (q - 1) q 2 (idem q 0)) = η) :
    Tr (toLimit (q - 1) q 2 (T (q - 1) q (n := 2) 0)) = q - (1 + q) * η := by
  have h0 := (apply_mul_idem_iff_apply_mul_T hq η Tr 0 1).1 (h.apply_mul_idem hη 0 1)
  rw [map_one, one_mul, h.1, mul_one] at h0
  exact h0

/-- The character of a root `r` of the quadratic relation is a Markov trace. -/
theorem isMarkovTrace_limitCharacter (r : F) (hr : r * r = (q - 1) * r + q) :
    IsMarkovTrace q (limitCharacter (q - 1) q r hr).toLinearMap :=
  ⟨map_one (limitCharacter (q - 1) q r hr),
    fun x y => by simp only [AlgHom.toLinearMap_apply, map_mul, mul_comm],
    (1 + q)⁻¹ * (q - r), fun n x => by
      simp [idem, limitCharacter_toLimit, character_T]; ring⟩

/-- The weight of the character of a root `r`. -/
theorem limitCharacter_idem (r : F) (hr : r * r = (q - 1) * r + q) :
    (limitCharacter (q - 1) q r hr).toLinearMap (toLimit (q - 1) q 2 (idem q 0)) =
      (1 + q)⁻¹ * (q - r) := by
  simp [idem, limitCharacter_toLimit, character_T]

end HeckeAlgebraB

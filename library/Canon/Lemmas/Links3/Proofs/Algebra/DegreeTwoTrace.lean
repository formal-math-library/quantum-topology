import Canon.Other.Proofs.Lemmas.CharacterVariety.TraceFunction
import Canon.Published3.Algebra.DegreeTwoTrace

/-!
# Traces of degree two

`Canon.CharacterVariety.IsDegreeTwoTrace t` asks of a linear form `t` on an algebra over a field
that its trace form is non-degenerate and that every element `x` is a root of some polynomial
`X² - t(x) X + c`. The official notion is that of a trace with central values, without a condition
on the trace form; the constant `c` is determined by the traces of `x` and `x²` when `2` is
invertible in the field. So the linear forms of the proofs are the official traces of degree two
whose values are scalars and whose trace form is non-degenerate.

## Main result

* `Published3.Links.DegreeTwoTrace.isDegreeTwoTrace_iff`
-/

namespace Published3.Links.DegreeTwoTrace

variable {k A : Type*} [Field k] [Invertible (2 : k)] [Ring A] [Algebra k A] {t : A →ₗ[k] k}

/-- **Traces of degree two.** Over a field in which `2` is invertible, a linear form on an algebra
satisfies the condition of the proofs exactly if the algebra is not zero, the form is a trace of
degree two with values in the scalars, and its trace form is non-degenerate. -/
theorem isDegreeTwoTrace_iff :
    Canon.CharacterVariety.IsDegreeTwoTrace t ↔ Nontrivial A ∧
      IsDegreeTwoTrace (Algebra.linearMap k A ∘ₗ t) ∧ ∀ a, (∀ b, t (a * b) = 0) → a = 0 := by
  refine ⟨fun h => ⟨?_, ⟨fun a b => Algebra.commutes _ b, fun a b => ?_, fun a b => ?_, ?_,
    fun a => ?_⟩, h.nondegenerate⟩, fun ⟨_, h, hn⟩ => ?_⟩
  · refine not_subsingleton_iff_nontrivial.1 fun _ => Invertible.ne_zero (2 : k) ?_
    rw [← h.map_one, Subsingleton.elim (1 : A) 0, map_zero]
  · exact congrArg (algebraMap k A) (h.comm a b)
  · change algebraMap k A (t (algebraMap k A (t a) * b)) =
      algebraMap k A (t a) * algebraMap k A (t b)
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, map_mul]
  · change algebraMap k A (t 1) = 2
    rw [h.map_one, map_ofNat]
  · obtain ⟨c, hc⟩ := h.quadratic a
    change a ^ 2 - algebraMap k A (t a) * a +
      (⅟2 : k) • (algebraMap k A (t a) ^ 2 - algebraMap k A (t (a ^ 2))) = 0
    have ht : t a ^ 2 - t (a ^ 2) = 2 * c := by
      rw [sq, sq, hc, map_sub, map_smul, map_smul, h.map_one, smul_eq_mul, smul_eq_mul]
      ring
    rw [← map_pow, ← map_sub, ht, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_smul,
      invOf_mul_cancel_left, sq, hc]
    abel
  · have hi : Function.Injective (algebraMap k A) := FaithfulSMul.algebraMap_injective k A
    refine ⟨hi (h.map_one.trans (map_ofNat _ 2).symm), fun a b => hi (h.map_mul_comm a b), hn,
      fun a => ⟨⅟2 * (t a ^ 2 - t (a ^ 2)), ?_⟩⟩
    have h1 : a ^ 2 - algebraMap k A (t a) * a +
      (⅟2 : k) • (algebraMap k A (t a) ^ 2 - algebraMap k A (t (a ^ 2))) = 0 := h.cayley_hamilton a
    rw [← map_pow, ← map_sub, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one, smul_smul] at h1
    rw [← sq]
    linear_combination (norm := abel) h1

end Published3.Links.DegreeTwoTrace

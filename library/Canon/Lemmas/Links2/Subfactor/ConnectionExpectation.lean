/-
The expectation of the large algebra of a connection is the official one.
-/
import Canon.Lemmas.Subfactor.Connection.Expect
import Canon.Subfactor.TraceExpectation

/-!
# The expectation of a connection

The large algebra of a biunitary connection contains the string algebra of the first graph, and a
sum over the vertical edges gives an expectation onto it.  This is the conditional expectation that
preserves the trace, in the official sense, and the only one.

## Main results

* `Published2.Links.Subfactor.isTraceExpectation_iff_expect`
-/

open Subfactor

namespace Published2.Links.Subfactor

variable {K L : StringGraph} (α : Connection K L)

/-- Over a graph without initial vertices the large algebra is zero. -/
private theorem subsingleton_big (h : IsEmpty {v // K.start v}) : Subsingleton α.Big := by
  refine subsingleton_of_zero_eq_one ?_
  obtain ⟨n, a, e⟩ := K.exists_ofLevel 1
  have hn : IsEmpty (K.Path n) := ⟨fun p => h.false ⟨p.1 0, p.2.1⟩⟩
  have ha : a = 0 := Subtype.ext (Matrix.ext fun p => isEmptyElim p)
  rw [← map_one α.ι, ← e, ha, map_zero, map_zero]

/-- The trace of the large algebra is positive and faithful. -/
private theorem exists_pos (y : α.Big) (hy : y ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ α.bigTr (star y * y) = r := by
  rcases isEmpty_or_nonempty {v // K.start v} with h | h
  · have := subsingleton_big α h
    exact absurd (Subsingleton.elim y 0) hy
  obtain ⟨h₁, h₂⟩ := α.bigTr_star_mul_self_nonneg y
  have e : α.bigTr (star y * y) = ((α.bigTr (star y * y)).re : ℂ) := Complex.ext rfl h₂
  refine ⟨_, h₁.lt_of_ne fun h0 => hy (α.eq_zero_of_bigTr_star_mul_self y ?_), e⟩
  rw [e, ← h0, Complex.ofReal_zero]

/-- **The expectation of a connection** is the conditional expectation of the large algebra onto the
image of the string algebra that preserves the trace. -/
theorem isTraceExpectation_iff_expect (E : α.Big → α.Big) :
    IsTraceExpectation α.bigTr α.ι.range ⊤ E ↔ ∀ y, E y = α.ι (α.expect y) := by
  have htr (y z) (hz : z ∈ α.ι.range) : α.bigTr (z * α.ι (α.expect y)) = α.bigTr (z * y) := by
    obtain ⟨b, rfl⟩ := hz
    rw [α.bigTr_mul_comm, α.bigTr_mul_comm _ y]
    exact α.bigTr_expect y b
  constructor
  · intro h y
    obtain ⟨hm, ht⟩ := h.apply_mem y trivial
    rw [← sub_eq_zero]
    by_contra h0
    obtain ⟨r, hr, e⟩ := exists_pos α _ h0
    have hz : star (E y - α.ι (α.expect y)) ∈ α.ι.range :=
      star_mem (sub_mem hm ⟨_, rfl⟩)
    rw [mul_sub, map_sub, ht _ hz, htr _ _ hz, sub_self] at e
    exact hr.ne (Complex.ofReal_injective e)
  · intro h
    refine ⟨le_top, fun y _ => ?_, fun y _ z _ => α.bigTr_mul_comm y z,
      fun y _ hy => exists_pos α y hy⟩
    rw [h]
    exact ⟨⟨_, rfl⟩, fun z hz => htr y z hz⟩

end Published2.Links.Subfactor

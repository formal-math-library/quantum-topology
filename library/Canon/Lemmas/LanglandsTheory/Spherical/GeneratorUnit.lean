import Canon.Lemmas.LanglandsStatement.Hecke.DiscBand
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctions
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Two generators of the ideal of one graph

On the disc around points of a curve a generator of the ideal of the graph is regular, so two
of them differ by a unit.

## Main results

* `LanglandsTheory.exists_units_mul_eq`: the unit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands (discRing discKer pointDiscIdeal)

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u}
  [CommRing R] [Algebra k R] (x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)) (i : I)

/-- A generator of the ideal of the graph of a point is regular. -/
theorem mem_nonZeroDivisors_of_span_eq {ϖ : discRing x}
    (h : pointDiscIdeal x i = Ideal.span {ϖ}) : ϖ ∈ nonZeroDivisors (discRing x) := by
  classical
  refine mem_nonZeroDivisors_iff_right.2 fun s hs =>
    (ClassicalLanglands.isDiscInclusion_discInclusion x).eq_zero_of_forall_mem_discKer_mul
      fun a ha => ?_
  have hle : discKer x 0 ≤ pointDiscIdeal x i := fun r hr => by
    rw [ClassicalLanglands.mem_discKer] at hr
    rw [ClassicalLanglands.pointDiscIdeal, Ideal.mem_comap, hr]
    exact zero_mem _
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 (h ▸ hle ha)
  rw [mul_assoc, mul_comm ϖ, hs, mul_zero]

/-- **Two generators of the ideal of the graph of a point differ by a unit.** -/
theorem exists_units_mul_eq {ϖ ϖ' : discRing x} (h : pointDiscIdeal x i = Ideal.span {ϖ})
    (h' : pointDiscIdeal x i = Ideal.span {ϖ'}) : ∃ c : (discRing x)ˣ, ϖ * c = ϖ' := by
  have e : Ideal.span {ϖ} = Ideal.span {ϖ'} := h.symm.trans h'
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (e.le (Ideal.mem_span_singleton_self ϖ))
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (e.ge (Ideal.mem_span_singleton_self ϖ'))
  have hab : b * a = 1 := by
    have h₁ : (b * a - 1) * ϖ' = 0 := by rw [sub_mul, mul_assoc, ha, hb, one_mul, sub_self]
    exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1
      (mem_nonZeroDivisors_of_span_eq x i h')) _ h₁)
  exact ⟨⟨b, a, hab, mul_comm a b ▸ hab⟩, (mul_comm _ _).trans hb⟩

end LanglandsTheory

end

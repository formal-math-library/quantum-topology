/-
Semisimple quotients of the Kauffman tangle category are determined by their parameters.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientCategory
import Canon.TensorCat.BraidedEquivalence

/-!
# Uniqueness of the quotient of the Kauffman category

* `TubaWenzl.IsKauffmanQuotient.exists_braided_equivalence`: two semisimple quotients with the same
  skein parameter, kink value and non-zero loop value are braided equivalent, by an equivalence
  carrying the one generator to the other.

No classification is used: a combination of tangles vanishes in either category exactly when its
traces against all tangles vanish, and these traces depend on the three parameters alone.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl.IsKauffmanQuotient

universe w v u v' u'

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {D : Type u} [Category.{v} D] [Abelian D]
  [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [BraidedCategory D] [IsSemisimple D] {D' : Type u'} [Category.{v'} D'] [Abelian D']
  [Linear k D'] [MonoidalCategory D'] [MonoidalPreadditive D'] [MonoidalLinear k D']
  [BraidedCategory D'] [IsSemisimple D'] {V : D} {V' : D'} {z r d : k}

/-- **The parameters determine the quotient.** Two semisimple quotients of the Kauffman category
with the same parameters, the loop value not being zero, are braided equivalent by an equivalence
that carries generator to generator. -/
theorem exists_braided_equivalence (h : IsKauffmanQuotient k V z r d)
    (h' : IsKauffmanQuotient k V' z r d) (hd : d ≠ 0) :
    ∃ (F : D ⥤ D') (_ : F.Braided), IsBraidedEquivalence k F ∧ Nonempty (F.obj V ≅ V') := by
  obtain ⟨q, hq, rfl⟩ : ∃ q : k, q ≠ 0 ∧ z = q - q⁻¹ := by
    obtain ⟨q, hq⟩ := IsAlgClosed.exists_root (Polynomial.C 1 * Polynomial.X ^ 2 +
      Polynomial.C (-z) * Polynomial.X + Polynomial.C (-1))
      (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hq
    have h0 : q ≠ 0 := fun e => by simp [e] at hq
    exact ⟨q, h0, by field_simp; linear_combination -hq⟩
  have := h.isTensor hq hd
  have := h'.isTensor hq hd
  obtain ⟨P, p, T, hq₁, hr₁, hd₁, hT, -, hs, hnd⟩ := h.exists_powerTower_of_sq hq hd (one_pow 2)
  obtain ⟨P', p', T', hq₂, hr₂, hd₂, hT', -, hs', hnd'⟩ :=
    h'.exists_powerTower_of_sq hq hd (one_pow 2)
  obtain rfl : P' = P :=
    Param.eq_of_values (Units.ext (hq₂.trans hq₁.symm)) (Units.ext (hr₂.trans hr₁.symm))
      (hd₂.trans hd₁.symm)
  obtain ⟨hbot, hright⟩ := hnd
  obtain ⟨hbot', hright'⟩ := hnd'
  refine Tower.exists_braided_equivalence_of_surjective h.exists_retract_lpow
    h'.exists_retract_lpow h.lpow_eq_zero_of_not_modEq h'.lpow_eq_zero_of_not_modEq one_ne_zero
    hT hT' hs hs' fun n x => ⟨fun hx => hright' n _ fun y => ?_, fun hx => hright n _ fun y => ?_⟩
  · obtain ⟨y, rfl⟩ := hs' n y
    obtain ⟨c, hc, hc'⟩ := T.exists_trace_genHom T' n (x * y)
    rw [map_mul, hx, zero_mul, map_zero, eq_comm, map_eq_zero_iff _ hbot.injective] at hc
    rw [← map_mul, hc', hc, map_zero]
  · obtain ⟨y, rfl⟩ := hs n y
    obtain ⟨c, hc, hc'⟩ := T'.exists_trace_genHom T n (x * y)
    rw [map_mul, hx, zero_mul, map_zero, eq_comm, map_eq_zero_iff _ hbot'.injective] at hc
    rw [← map_mul, hc', hc, map_zero]

end TubaWenzl.IsKauffmanQuotient

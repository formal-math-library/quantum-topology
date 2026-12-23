/-
Existence of the quotients of the Kauffman category at the parameters of the classical groups.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.FusionRegimes
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.QuotientModel

/-!
# Existence of the quotients at roots of unity

* `TubaWenzl.exists_isKauffmanQuotient_family`: at every root of unity `q ≠ ±1` and the parameter
  `r` of a group `O(N)` or `Sp(N)` with non-zero loop value there is a semisimple quotient.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe v u

/-- **The quotients exist.** For `q ^ 2` a primitive `l`th root of unity, `1 < l`, and `r` the
value `q ^ (N - 1)` of `O(N)` or `-q ^ (2 N + 1)` of `Sp(N)`, with non-zero loop value, some
semisimple tensor category is the quotient of the completed Kauffman category at these
parameters. -/
theorem exists_isKauffmanQuotient_family {o : Bool} {l N : ℕ} {q : ℂ}
    (hl : IsPrimitiveRoot (q ^ 2) l) (hl1 : 1 < l) (hN : 1 ≤ N)
    (hd : 1 + (familyValue o N q - (familyValue o N q)⁻¹) / (q - q⁻¹) ≠ 0) :
    ∃ (C : Type u) (_ : Category.{v} C) (_ : Abelian C) (_ : Linear ℂ C) (_ : MonoidalCategory C)
      (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C) (_ : BraidedCategory C)
      (_ : IsSemisimple C) (_ : IsTensor ℂ C) (V : C),
      IsKauffmanQuotient ℂ V (q - q⁻¹) (familyValue o N q)
        (1 + (familyValue o N q - (familyValue o N q)⁻¹) / (q - q⁻¹)) := by
  obtain ⟨P, hPq, hPr, hη, C, _, _, _, _, _, X, p, T, hC, hs, hT, -, hgen, hret, hpar⟩ :=
    exists_familyParam.{v, u} hl hl1 hN hd
  have := hC.toIsMultitensor
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  have hK := hT.isKauffmanQuotient_of_retract hret hpar (one_pow 2) hgen
  have hPd : P.d = 1 + ((P.r : ℂ) - (P.r : ℂ)⁻¹) / P.eta := by
    rw [P.skein, Param.eta] at *
    rw [mul_div_cancel_left₀ _ hη, add_sub_cancel]
  rw [one_mul, one_mul, hPd, Param.eta, hPq, hPr] at hK
  exact ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hs, hC, X, hK⟩

end TubaWenzl

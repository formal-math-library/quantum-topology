/-
The classes of a shape and of its complement to one.
-/
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Chi

/-!
# The complement `1 - x` in the extended pre-Bloch group

Exchanging `x` and `1 - x` turns a lifted five-term configuration around: the last three flattenings
are the same in the opposite order. So `[x; p, q] + [1 - x; -q, -p]` does not depend on the
flattening, and it is twice the class of `(1/2; 0, 0)`.

## Main results

* `FurtherTheory.FlattenedBlochGroup.isLiftedFiveTerm_reflect`: the configuration turned around.
* `FurtherTheory.FlattenedBlochGroup.symbol_add_symbol_one_sub`: the sum of the two classes.
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex

open scoped Real

/-- The flattening `(1 - z; -q, -p)`, whose first two log-parameters are those of `(z; p, q)`
exchanged and negated. -/
def complement (F : Flattening) : Flattening :=
  ⟨⟨1 - F.z.1, sub_ne_zero.2 F.z.2.2.symm, fun h => F.z.2.1 (sub_eq_self.1 h)⟩, -F.q, -F.p⟩

/-- The log-parameters of the complement. -/
theorem logParam_complement (F : Flattening) :
    (complement F).logParam 0 = -F.logParam 1 ∧ (complement F).logParam 1 = -F.logParam 0 := by
  constructor <;> simp [complement, Flattening.logParam] <;> ring

/-- The complements of the first two flattenings of a configuration and the last three, in the
opposite order, are a configuration. -/
theorem isLiftedFiveTerm_reflect {F : Fin 5 → Flattening} (hF : IsLiftedFiveTerm F) :
    IsLiftedFiveTerm ![complement (F 1), complement (F 0), F 4, F 3, F 2] := by
  obtain ⟨⟨x, y, hx₀, hx₁, hy₀, hy₁, hxy, h⟩, h₂, h₃, k₃, h₄, k₄⟩ := hF
  have ex : (1 : ℂ) - x ≠ 0 := sub_ne_zero.2 hx₁.symm
  have ey : (1 : ℂ) - y ≠ 0 := sub_ne_zero.2 hy₁.symm
  have ex' : x - 1 ≠ 0 := sub_ne_zero.2 hx₁
  have ey' : y - 1 ≠ 0 := sub_ne_zero.2 hy₁
  refine ⟨⟨1 - y, 1 - x, ey, fun e => hy₀ (sub_eq_self.1 e), ex, fun e => hx₀ (sub_eq_self.1 e),
    fun e => hxy (sub_right_injective e).symm, fun i => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact congrArg (1 - ·) (h 1)
    · exact congrArg (1 - ·) (h 0)
    · exact h 4
    · refine (h 3).trans ?_
      show (1 - x⁻¹) / (1 - y⁻¹) = (1 - (1 - y)⁻¹) / (1 - (1 - x)⁻¹)
      have e₁ : (1 : ℂ) - (1 - y)⁻¹ = -y / (1 - y) := by field_simp; ring
      have e₂ : (1 : ℂ) - (1 - x)⁻¹ = -x / (1 - x) := by field_simp; ring
      rw [e₁, e₂]
      field_simp
      ring
    · refine (h 2).trans ?_
      simp
  all_goals simp only [Matrix.cons_val, (logParam_complement _).1, (logParam_complement _).2]
  · linear_combination h₄
  · linear_combination h₃
  · linear_combination k₃ - k₄
  · linear_combination h₂
  · linear_combination -k₄

/-- The sum of the classes of a flattening and of its complement is the same for all
flattenings. -/
theorem symbol_add_symbol_complement_eq (F G : Flattening) :
    PreBlochGroup.symbol F + PreBlochGroup.symbol (complement F) =
      PreBlochGroup.symbol G + PreBlochGroup.symbol (complement G) := by
  have key : ∀ {F G : Flattening} (_ : F.z ≠ G.z),
      PreBlochGroup.symbol F + PreBlochGroup.symbol (complement F) =
        PreBlochGroup.symbol G + PreBlochGroup.symbol (complement G) := by
    intro F G hFG
    obtain ⟨u, v, w, k, -, -, -, h⟩ := exists_configuration F.z G.z hFG
    have h₀ := h F.p G.p F.q G.q 0
    have h₁ := fiveTerm_eq_zero h₀
    have h₂ := fiveTerm_eq_zero (isLiftedFiveTerm_reflect h₀)
    simp only [Matrix.cons_val] at h₁ h₂
    linear_combination (norm := abel) h₁ - h₂
  obtain ⟨z, hF, hG⟩ := exists_shape_ne F.z G.z
  exact (key (G := ⟨z, 0, 0⟩) hF.symm).trans (key hG)

/-- The classes of `(x; p, q)` and `(1 - x; -q, -p)` add up to twice that of `(1/2; 0, 0)`. -/
theorem symbol_add_symbol_one_sub {x y : PreBloch.Shape} (h : y.1 = 1 - x.1) (p q : ℤ) :
    PreBlochGroup.symbol ⟨x, p, q⟩ + PreBlochGroup.symbol ⟨y, -q, -p⟩ =
      2 • PreBlochGroup.symbol ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, 0⟩ := by
  have hy : (⟨y, -q, -p⟩ : Flattening) = complement ⟨x, p, q⟩ := by
    rw [complement, Flattening.mk.injEq]
    exact ⟨Subtype.ext h, rfl, rfl⟩
  have hh : complement ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, 0⟩ =
      ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, 0⟩ := by
    rw [complement, Flattening.mk.injEq]
    exact ⟨Subtype.ext (by norm_num), neg_zero, neg_zero⟩
  rw [hy, symbol_add_symbol_complement_eq _ ⟨⟨1 / 2, by norm_num, by norm_num⟩, 0, 0⟩, hh,
    two_nsmul]

end FurtherTheory.FlattenedBlochGroup

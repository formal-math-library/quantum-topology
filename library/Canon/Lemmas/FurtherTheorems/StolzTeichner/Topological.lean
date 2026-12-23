/-
Topological field theories of dimension 0|1 as closed forms of one degree.
-/
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Classes
import Canon.Lemmas.FurtherTheorems.StolzTeichner.Dilation
import Canon.FurtherTheorems.StolzTeichner.TopologicalTheory

/-!
# Topological field theories are the closed forms of their degree

A field theory of dimension `0|1` and degree `n` is topological if and only if its form has degree
`n`.

## Main results

* `FurtherTheorems.StolzTeichner.closedPart_eq_zero_of_topological`: the form of a topological theory.
* `FurtherTheorems.StolzTeichner.exists_topologicalTheory`: theories with such a form are topological.
-/

open CategoryTheory Manifold Supermanifold
open Supermanifold.EuclideanFieldTheory
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

universe u uE uH

namespace FurtherTheorems.StolzTeichner

/-- A dilation of the odd coordinate multiplies the differential part of a function. -/
theorem dilate_onGlobal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
    {S : Supermanifold.{u}} (P : OddPath I X S) (a : S.functions ⊤)
    (ha : (S.functions ⊤).parity a = a) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ((dilate P a ha).onGlobal f).const = (P.onGlobal f).const ∧
      ((dilate P a ha).onGlobal f).coeff = a * (P.onGlobal f).coeff := by
  refine ⟨rfl, (map_mul (S.restrict _).toAlgHom _ _).trans (congrArg₂ (· * ·) ?_ rfl)⟩
  exact (S.restrict_restrict _ _ a).trans (S.restrict_refl _ a)

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type u} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {n : ℤ}

/-- **The form of a topological theory of degree `n` has degree `n`.** -/
theorem closedPart_eq_zero_of_topological (Φ : TopologicalTheory n I X) (q : ℕ)
    (hq : (q : ℤ) ≠ n) : Φ.toEuclideanFieldTheory.closedPart q = 0 := by
  obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
  let c : (U.base.functions ⊤)ˣ := Units.map (algebraMap ℝ (U.base.functions ⊤)).toMonoidHom
    (Units.mk0 2 two_ne_zero)
  have hc : (U.base.functions ⊤).parity c = c := AlgEquiv.commutes _ (2 : ℝ)
  refine Subtype.ext (Subtype.ext (closedForm_eq_zero_of_dilation U (c := 2) (r := (2 : ℝ) ^ n)
    (fun f => (dilate_onGlobal U.eval c hc f).1) (fun f => (dilate_onGlobal U.eval c hc f).2)
    ((Φ.value_dilate U.base U.eval c hc).trans ?_) fun h => hq ?_))
  · rw [Algebra.smul_def]
    refine congrArg (· * _) ?_
    rw [← map_zpow, Units.coe_map, Units.val_zpow_eq_zpow_val]
    rfl
  · exact zpow_right_injective₀ two_pos (by norm_num) ((zpow_natCast (2 : ℝ) q).trans h)

/-- **A theory of degree `n` whose form has degree `n` is topological.** -/
theorem exists_topologicalTheory (Φ : EuclideanFieldTheory n I X)
    (h : ∀ q : ℕ, (q : ℤ) ≠ n → Φ.closedPart q = 0) :
    ∃ Θ : TopologicalTheory n I X, Θ.toEuclideanFieldTheory = Φ := by
  refine ⟨⟨Φ, fun S P a ha => ?_⟩, rfl⟩
  have h' : ∀ q : ℕ, (q : ℤ) ≠ n → Φ.closedForm.1 q = 0 := fun q hq =>
    congrArg (fun α => α.1.1) (h q hq)
  rcases lt_or_ge n 0 with hn | hn
  · have h0 : ∀ Q : OddPath I X S, Φ.onPath Q = 0 := fun Q => by
      obtain ⟨U⟩ := OddTangent.nonempty_universalOddPath I X
      have e : Φ.onPath U.eval = 0 := by
        refine U.ext_forms fun q => ?_
        rw [← closedForm_eq_forms U, h' q (by omega), map_zero]
        rfl
      rw [value_single_of_universal U Φ Q, e]
      exact map_zero (U.classify Q).onGlobal.toAlgHom
    rw [h0, h0, mul_zero]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine (value_single_dilation (k := k) (fun q hq => h' q (by exact_mod_cast hq)) ha
      (fun f => (dilate_onGlobal P a ha f).1) fun f => (dilate_onGlobal P a ha f).2).trans ?_
    rw [zpow_natCast, Units.val_pow_eq_pow_val]

end FurtherTheorems.StolzTeichner

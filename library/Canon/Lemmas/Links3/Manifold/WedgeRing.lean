/-
The laws of the wedge product for smooth forms of all degrees.
-/
import Canon.Lemmas.Manifold.DifferentialForm.FunctionForm
import Canon.Lemmas.Manifold.DifferentialForm.Constant
import Canon.Lemmas.Manifold.WedgeAlgebra.Leibniz
import Canon.Manifold.DeRham
import Mathlib.Algebra.GradedMonoid

/-!
# The wedge product as the product of a graded ring

The laws of the wedge product relate forms whose degrees are written in two ways, such as
`p + q + r` and `p + (q + r)`.  Here they are given as equalities of pairs of a degree and a smooth
form of this degree.

* `Published3.WedgeRing.mk_eq_mk`: two such pairs are equal when the values of the forms are.
* `Published3.WedgeRing.one_wedgeAt`, `Published3.WedgeRing.wedgeAt_one`: the unit laws.
* `Published3.WedgeRing.wedge_comm`: graded commutativity.
* `Published3.WedgeRing.extDeriv_wedge`: the Leibniz rule.
-/

open scoped Manifold ContDiff
open Manifold Manifold.WedgeAlgebra

set_option maxSynthPendingDepth 3

namespace Published3.WedgeRing

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

/-- The constant `1` is a left unit for the wedge product. -/
theorem one_wedgeAt (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin q → E) :
    wedgeAt (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) b
      (v ∘ ⇑(finCongr (Nat.zero_add q))) = b v := by
  have hq : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.factorial_ne_zero
  rw [wedgeAt_apply, altSum_comp_equiv]
  have h : (fun u : Fin q → E =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)
          ((u ∘ ⇑(finCongr (Nat.zero_add q))) ∘ Fin.castAdd q) *
        b ((u ∘ ⇑(finCongr (Nat.zero_add q))) ∘ Fin.natAdd 0)) = b := by
    funext u
    rw [ContinuousAlternatingMap.constOfIsEmpty_apply, one_mul]
    congr 1
    funext i
    simp
  rw [h, altSum_map, smul_eq_mul, Nat.factorial_zero, Nat.cast_one, one_mul,
    inv_mul_cancel_left₀ hq]

/-- The constant `1` is a right unit for the wedge product. -/
theorem wedgeAt_one (b : E [⋀^Fin q]→L[ℝ] ℝ) (v : Fin q → E) :
    wedgeAt b (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) v = b v := by
  rw [wedgeAt_comm, Nat.mul_zero, pow_zero, one_smul]
  exact one_wedgeAt b v

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {p q r : ℕ}

/-- Two forms with equal degrees and equal values are the same homogeneous form. -/
theorem mk_eq_mk (h : p = q) {a : smoothForms I M p} {b : smoothForms I M q}
    (hab : ∀ x (v : Fin q → E), a.1 x (v ∘ ⇑(finCongr h)) = b.1 x v) :
    (⟨p, a⟩ : GradedMonoid fun q => smoothForms I M q) = ⟨q, b⟩ := by
  subst h
  exact congrArg _ (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => hab x v))

/-- A form with its degree written in another way. -/
theorem exists_mk_eq (h : p = q) (a : smoothForms I M p) : ∃ b : smoothForms I M q,
    (⟨p, a⟩ : GradedMonoid fun q => smoothForms I M q) = ⟨q, b⟩ ∧
      ∀ x (v : Fin q → E), b.1 x v = a.1 x (v ∘ ⇑(finCongr h)) := by
  subst h
  exact ⟨a, rfl, fun _ _ => rfl⟩

/-- The wedge product is graded commutative. -/
theorem wedge_comm {a : smoothForms I M p} {b : smoothForms I M q} {c : smoothForms I M (p + q)}
    {c' : smoothForms I M (q + p)} (hc : c.1 = wedgeForms a.1 b.1)
    (hc' : c'.1 = wedgeForms b.1 a.1) :
    (⟨p + q, c⟩ : GradedMonoid fun q => smoothForms I M q) =
      ⟨q + p, (-1 : ℝ) ^ (p * q) • c'⟩ := by
  refine mk_eq_mk (Nat.add_comm p q) fun x v => ?_
  rw [hc, Submodule.coe_smul, hc']
  exact wedgeAt_comm (E := E) (a.1 x) (b.1 x) _

/-- The Leibniz rule for the wedge product. -/
theorem extDeriv_wedge {a : smoothForms I M p} {b : smoothForms I M q}
    {c : smoothForms I M (p + 1 + q)} (hc : c.1 = wedgeForms (Manifold.extDeriv I a.1) b.1) :
    ∃ c' : smoothForms I M (p + q + 1),
      (⟨p + 1 + q, c⟩ : GradedMonoid fun q => smoothForms I M q) = ⟨p + q + 1, c'⟩ ∧
      ∀ x (v : Fin (p + q + 1) → TangentSpace I x), Manifold.extDeriv I (wedgeForms a.1 b.1) x v =
        c'.1 x v + (-1 : ℝ) ^ p • wedgeForms a.1 (Manifold.extDeriv I b.1) x v := by
  obtain ⟨c', h, hv⟩ := exists_mk_eq (Nat.add_right_comm p 1 q) c
  refine ⟨c', h, fun x v => (extDeriv_wedgeForms_apply a.2 b.2 x v).trans (congrArg (· + _) ?_)⟩
  rw [hv x v, hc]

end Published3.WedgeRing

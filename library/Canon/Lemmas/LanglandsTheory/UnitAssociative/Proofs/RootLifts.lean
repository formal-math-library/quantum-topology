import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeCharts

/-!
# Lifts to roots

A line over a field is trivial, so it has a square root.

## Main results

* `LanglandsTheory.exists_squareRootPoint_of_isField`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [Field k] {X : ClassicalPrestack k} (L : StackLine X)

/-- A line over a field has a square root. -/
theorem exists_squareRootPoint_of_isField {b : X.obj} (hb : IsField (X.p.obj b)) :
    ∃ Q : SquareRootPoint L, Q.point = b := by
  let _ : Field (X.p.obj b) := hb.toField
  obtain ⟨x, φ, hx⟩ := exists_dual_apply_notMem (R := X.p.obj b) (M := L.module b)
    ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨SquareRootPoint.ofGenerator b x (LanglandsStatement.span_singleton_eq_top
    (σ := RingHom.id (X.p.obj b)) (AddMonoidHom.id _) (fun _ _ => rfl)
    (top_unique fun z _ => Submodule.subset_span ⟨z, rfl⟩) x φ
    (isUnit_iff_ne_zero.2 fun h => hx (Ideal.mem_bot.2 h))), rfl⟩

end LanglandsTheory

end

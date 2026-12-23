/-
Borders carried along linear equivalences, piece by piece.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv

/-!
# Carrying a joined border

Equivalences of the unknowns and of the right-hand sides act on the vectors and on the forms of
a border one by one, so they respect joining.

## Main results

* `FloerTheory.RectangleSigns.borderEquiv_push_append`: **joined borders are carried piece by
  piece**.
-/

open FarTopology.InstantonClosed
open SingularInstanton (Border)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']
  {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'}
  {Q0' : Set (U' → ℝ)}

/-- **Joined borders are carried piece by piece.** -/
theorem borderEquiv_push_append (C : BorderEquiv U0 T0 Q0 U0' T0' Q0') (f g : Border U T) :
    C.push (f.append g) = (C.push f).append (C.push g) := by
  have hC : (fun j => C.rhs (Fin.append f.ψ g.ψ j)) =
      Fin.append (C.push f).ψ (C.push g).ψ :=
    funext (Fin.addCases (by simp [BorderEquiv.push, Border.ψ]) (by simp [BorderEquiv.push, Border.ψ]))
  exact congrArg (fun ψ => (⟨f.m + g.m, f.n + g.n, ψ, _, _⟩ : Border U' T')) hC

end FloerTheory.RectangleSigns

end

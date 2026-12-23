/-
Smooth data on bordisms which are regular up to the dimension four.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SmoothRegular

/-!
# Smooth data on bordisms

Forms may be integrated over the solutions on a bordism if the equation is smooth and regular up to
the degree of the form.  The data of the ends are so up to the dimension four, and they are
continued over the bordism.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.Model.exists_isRegularUpTo`
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {X : Bordism N N'} {R δ : ℝ}

/-- **Smooth data** on a bordism which are regular up to the dimension four.  They are hardly larger
than those of the ends. -/
theorem Model.exists_isRegularUpTo (m : X.Model) (hR : 0 < R) (hδ : 0 < δ) :
    ∃ P : Perturbation m.bundle, P.IsSmoothTerm ∧ (P.family Unit).IsSlicedAfter m.ends 0 R ∧
      m.ends.IsRegularUpTo P 4 ∧ (∀ C, 0 ≤ C → (∀ e B, (slice N N' e).bundle.IsConnection B → ∀ y,
        ‖(slice N N' e).term.toFun B y‖ ≤ C) → ∀ A, m.bundle.IsConnection A → ∀ x,
          ‖P.toFun A x‖ ≤ C + δ) ∧ (P.family Unit).IsCylindricalAfter m.ends (R + 3) :=
  m.ends.exists_isRegularUpTo (fun _ => m.exists_time_pos) (fun e => (Sum.elim N N' e).isMorse)
    (fun e _ _ => (Sum.elim N N' e).isRegularUpTo.isRegularTo _)
    (fun e => (Sum.elim N N' e).isSmoothTerm_term)
    (fun e => (Sum.elim N N' e).exists_isSmoothTerm_detects) hR hδ

end FurtherProofs.InstantonKnot.Bordism

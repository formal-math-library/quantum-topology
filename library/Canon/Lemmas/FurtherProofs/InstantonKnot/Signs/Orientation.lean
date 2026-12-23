/-
Orientations of continuous families of operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Bordered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Padding

/-!
# Orientations of families of operators

The operators `D z` of a continuous family become invertible after adding finitely many unknowns and
equations.  An orientation of the family gives a sign to all invertible operators which arise in
this way, so that signs at one point are compared by determinants and signs at near points agree.

## Main definitions

* `FurtherProofs.InstantonKnot.padded S`: an operator with finitely many further unknowns and
  equations as one with sequences of them.
* `FurtherProofs.InstantonKnot.Orientation D`: the orientations of the family `D`.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP (relSign)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

/-- The operator `S` with a sequence of further unknowns, which have to be zero. -/
def padded (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : E × Tail →L[ℝ] F × Tail :=
  ((ContinuousLinearEquiv.refl ℝ F).prodCongr (Tail.cons q) :
      F × (Fin q → ℝ) × Tail →L[ℝ] F × Tail)
    ∘L (ContinuousLinearEquiv.prodAssoc ℝ F (Fin q → ℝ) Tail : _ →L[ℝ] _)
    ∘L S.prodMap (.id ℝ Tail)
    ∘L ((ContinuousLinearEquiv.prodAssoc ℝ E (Fin p → ℝ) Tail).symm : _ →L[ℝ] _)
    ∘L ((ContinuousLinearEquiv.refl ℝ E).prodCongr (Tail.cons p).symm :
      E × Tail →L[ℝ] E × (Fin p → ℝ) × Tail)

/-- An orientation of the family `D` of operators. -/
structure Orientation {Z : Type*} [TopologicalSpace Z] (D : Z → E →L[ℝ] F) where
  /-- The sign of an invertible operator with further unknowns and equations. -/
  sign : Z → ∀ {p q : ℕ}, (E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) → ℤ
  sign_eq_one_or {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} :
    corner S = D z → S.IsInvertible → sign z S = 1 ∨ sign z S = -1
  sign_eq_mul_relSign {z : Z} {p q p' q' : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
    {S' : E × (Fin p' → ℝ) →L[ℝ] F × (Fin q' → ℝ)} : corner S = D z → corner S' = D z →
    S.IsInvertible → S'.IsInvertible → sign z S' = sign z S * relSign (padded S) (padded S')
  eventually_sign_eq {z : Z} {p q : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} :
    corner S = D z → S.IsInvertible →
      ∀ᶠ x in 𝓝 (z, S), corner x.2 = D x.1 → sign x.1 x.2 = sign z S

end FurtherProofs.InstantonKnot

/-
The product of the quantum determinants of the moment matrices of a quiver.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Equations
import Canon.QuantumGroup.QuantumQuiver.MomentMap
import Canon.QuantumGroup.QuantumQuiver.ReflectionDeterminant
import Mathlib.Data.Complex.Basic

/-!
# The product of the quantum determinants of the moment matrices

The diagonal scalars of `GL_d` act trivially on the representations of a quiver.  In the quantised
algebra this says that the quantum determinants of the moment matrices at all vertices have the
product `q ^ (2 Σ_e d_s d_t)`.  This file states it, for quivers, for one arrow and for one loop.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver

/-- The product over the vertices, in any order, of the quantum determinants of the moment matrices
is `q ^ (2 Σ_e d_s d_t)`, for all localised families of matrices of the quiver. -/
def HasMomentQDet (q : ℂˣ) (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [LinearOrder Q.I₁]
    [Fintype Q.I₁] (d : Q.I₀ → ℕ) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (G : Q.MatrixFamily d B)
    (Gs : ∀ e, Matrix (Fin (d (Q.s e))) (Fin (d (Q.s e))) B)
    (Gt : ∀ e, Matrix (Fin (d (Q.t e))) (Fin (d (Q.t e))) B), IsLocalizedFamily q G Gs Gt →
    ∀ l : List Q.I₀, l.Nodup → (∀ v, v ∈ l) →
      (l.map fun v => reflectionQDet q (momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt v)).prod =
        algebraMap ℂ B ((q : ℂ) ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)))

/-- The same for one arrow between different vertices of dimensions `N` and `M`. -/
def HasEdgeQDet (q : ℂˣ) (N M : ℕ) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (X : Matrix (Fin N) (Fin M) B) (D : Matrix (Fin M) (Fin N) B)
    (F : Matrix (Fin N) (Fin N) B), IsEdgePair q X D → (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) * F = 1 →
    F * (1 + ((q : ℂ) - ↑q⁻¹) • (X * D)) = 1 →
      reflectionQDet q F * reflectionQDet q (1 + ((q : ℂ) - ↑q⁻¹) • (D * X)) =
        algebraMap ℂ B ((q : ℂ) ^ (2 * (N * M)))

/-- The same for a loop at a vertex of dimension `N`. -/
def HasLoopQDet (q : ℂˣ) (N : ℕ) : Prop :=
  ∀ (B : Type) [Ring B] [Algebra ℂ B] (A D A' D' : Matrix (Fin N) (Fin N) B),
    IsLoopPair q A D → A * A' = 1 → A' * A = 1 → D * D' = 1 → D' * D = 1 →
      reflectionQDet q (D * A' * D' * A) = algebraMap ℂ B ((q : ℂ) ^ (2 * (N * N)))

end FurtherProofs.QuiverAzumaya

end

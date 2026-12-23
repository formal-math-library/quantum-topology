/-
Definitions and first lemmas: lower bounds far out.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symbol

/-!
# Lower bounds far out: definitions and first lemmas
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedAddCommGroup.toAddCommGroup NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {κ : Type*} {τ : M → ℝ}  {g g' : G}
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
   [T2Space M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {m L R : ℝ}

/-- The deformation operator of a connection on a smooth form. -/
def deformationAt (he : IsLocalFrameOn I E ∞ e univ) (A : Fin 4 → M → ℍ[ℝ]) (w : M → FormSpace)
    (x : M) : FormSpace :=
  ∑ k, deformationSymbol k (frameDeriv e k w x) + deformationPotential he A x (w x)

end FurtherProofs.PropertyP

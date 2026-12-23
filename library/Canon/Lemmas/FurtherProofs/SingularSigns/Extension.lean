/-
Operators between Banach spaces which are extended by a border.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ClassSigns

/-!
# Operators extended by a border

An operator between two Banach spaces, with the unknowns and the equations of a border, has a sign
as soon as the operators in its class have signs.

## Main definitions

* `FloerAnalysis.Orientation.Realisation.IsExtension`: an operator extended by a border.
* `FloerAnalysis.Orientation.Realisation.HasSign`: the sign of an operator with a border.
-/

open SingularInstanton
open FurtherProofs.InstantonKnot (BorderFunction)

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} (R : Realisation U0 T0 Q0 W E)

/-- The operator `S` is `L`, extended by the unknowns and the equations of the border `b`. -/
structure IsExtension (L : W →L[ℝ] E) (b : Border U T)
    (S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ)) : Prop where
  mem (j : Fin b.m) : b.ψ j ∈ T0
  fst_eq (x : W) (p : Fin b.m → ℝ) : (S (x, p)).1 = L x + ∑ j, p j • R.tgt ⟨b.ψ j, mem j⟩
  snd_eq (u : U0) (p : Fin b.m → ℝ) : (S (R.emb u, p)).2 = b.Q u + b.M.mulVec p

/-- The operator `L` with the border `b` is invertible and has the sign `s`. -/
def HasSign (L : W →L[ℝ] E) (σ : BorderFunction W E) (b : Border U T) (s : ℤ) : Prop :=
  ∃ S : W × (Fin b.m → ℝ) →L[ℝ] E × (Fin b.n → ℝ),
    R.IsExtension L b S ∧ S.IsInvertible ∧ σ S = s

end FloerAnalysis.Orientation.Realisation

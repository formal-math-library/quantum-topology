import Canon.Lemmas.LatticeConjectures.LevinWen.General.Net
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig

/-!
# Label projections on families of vertex states

## Main definitions

* `LatticeConjectures.LevinWenNet.labelProj`: the families in which a dart shows a given label.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) {D : Type u} {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] (Γ : CombinatorialMapB D V E F)
  (dir : E → D)

/-- The projection onto the families of states in which the edge of `d`, read along `dir` at the
end `d`, has the label `x`. -/
noncomputable def labelProj (d : D) (x : M) : Matrix (V → State T) (V → State T) ℂ :=
  Matrix.diagonal fun y => if stateLabel Γ dir (y (Γ.vert d)) d = x then 1 else 0

end LatticeConjectures.LevinWenNet

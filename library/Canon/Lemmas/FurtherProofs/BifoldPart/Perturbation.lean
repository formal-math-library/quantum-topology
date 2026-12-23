/-
Perturbations of a bifold over its regular part.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Value

/-!
# Perturbations over the regular part

The solid tori of a perturbation of the Chern-Simons function of a bifold lie in its regular part.
So the perturbation is one of the manifold of regular points.

## Main definition

* `FurtherProofs.BifoldPart.perturbation`: the perturbation over the regular part.

## Main result

* `FurtherProofs.BifoldPart.eval_perturbation`: its function is the same.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb TopologicalSpace

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

theorem nonempty_discBump (D : CylinderDatum A U w) : Nonempty (DiscBump D (regularPart A)) :=
  exists_discBump D fun k t _ => D.regular_q k t _

/-- **A perturbation over the regular part.** -/
def perturbation (π : Perturbation A U w) : Perturbation
    (atlas A (regularPart A) (disjoint_regularPart A)) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' w) :=
  List.map (fun t : ℝ × CylinderDatum A U w =>
    (t.1, datum (disjoint_regularPart A) (nonempty_discBump t.2).some)) π

variable [IsManifold I ∞ M] {P : BifoldBundle A} {B : FrameOneForm A}

/-- **The function of a perturbation** is that over the regular part. -/
theorem eval_perturbation (π : Perturbation A U w) (L : SpinLift P (U \ (S ∪ w)))
    (hne : (Sᶜ).Nonempty) (hB : P.IsConnection B) :
    (perturbation π).eval (spinLift (disjoint_regularPart A) L (marked_eq (disjoint_regularPart A)))
      (oneForm A _ (disjoint_regularPart A) B) = π.eval L B := by
  induction π with
  | nil => rfl
  | cons t π ih =>
    exact (List.sum_cons ..).trans ((congrArg₂ (· + ·) (congrArg (t.1 * ·)
      (eval_datum _ _ L hne hB)) ih).trans (List.sum_cons ..).symm)

end FurtherProofs.BifoldPart

/-
Cylinder functions of twin traces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Traces

/-!
# Cylinder functions of twin traces

A cylinder function of twin traces depends on the transports round pairs of solid tori through their
twin traces.  The second torus of each pair lies in a part of the manifold where loops have signs.
So there is one cylinder function for each choice of signs.

## Main definitions

* `FurtherProofs.Orbifold.IsTwin`: two connections have the same twin traces, up to signs.
* `FurtherProofs.Orbifold.composite`: composites of flat paths.
* `FurtherProofs.Orbifold.IsSign`: signs of the closed curves in a part.
* `FurtherProofs.Orbifold.TwinData`: the data of the functions.
* `FurtherProofs.Orbifold.TwinData.cylinder`: the cylinder functions.
* `FurtherProofs.Orbifold.TwinData.eval`: the function for given signs of closed curves.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {R : Set M}

/-- Up to the signs `χ` the connections `A` and `B` have the same twin traces, for the loops at `x`
the second of which lies in `R`. -/
def IsTwin (R : Set M) (x : M) (χ : (ℝ → M) → ℝ) (A B : Form M) : Prop :=
  ∀ c : Fin 2 → ℝ → M, (∀ j, IsFlatPath x x (c j)) → range (c 1) ⊆ R →
    χ (c 1) * twin (fun j => curveTransport e B (c j) 1) =
      twin fun j => curveTransport e A (c j) 1

/-- The composite of two flat paths. -/
def composite (y z : ℝ → M) (t : ℝ) : M := if t ≤ 1 / 2 then y (6 * t - 2) else z (6 * t - 3)

/-- The signs `χ` of the smooth curves in `R` which are closed at the time `2π` do not jump, and
they are multiplicative. -/
structure IsSign (R : Set M) (χ : (ℝ → M) → ℝ) : Prop where
  eq_one_or (y : ℝ → M) : χ y = 1 ∨ χ y = -1
  map_composite {x : M} {y z : ℝ → M} : IsFlatPath x x y → IsFlatPath x x z → range y ⊆ R →
    range z ⊆ R → χ (composite y z) = χ z * χ y
  eventually_eq {y : C(ℝ, M)} : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y → y (2 * Real.pi) = y 0 → range y ⊆ R →
    ∀ᶠ z : C(ℝ, M) in 𝓝 y, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ z → z (2 * Real.pi) = z 0 → χ z = χ y

/-- The data of a cylinder function of twin traces: pairs of solid tori, the second of each pair in
`R`, and a function of as many numbers. -/
structure TwinData (R : Set M) where
  /-- The solid tori with the density. -/
  tori : CylinderData M
  /-- The number of pairs. -/
  l : ℕ
  /-- The pairs. -/
  pair : Fin l × Fin 2 ≃ Fin tori.l
  /-- The function of the twin traces. -/
  f : (Fin l → ℝ) → ℝ
  contDiff_f : ContDiff ℝ ∞ f
  mem_q (k : Fin l) (τ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ‖y‖ ≤ 1 →
    tori.q (pair (k, 1)) τ y ∈ R

namespace TwinData

variable (D : TwinData R)

/-- The cylinder function for the signs `ε` of the pairs. -/
def cylinder (ε : Fin D.l → ℝ) : CylinderData M where
  __ := D.tori
  h q := D.f fun k => ε k * twin fun j => q (D.pair (k, j))
  contDiff_h := D.contDiff_f.comp (contDiff_pi.2 fun _ => contDiff_const.mul
    (contDiff_twin.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ _ _)))
  invariant_h _ _ hg := congrArg D.f (funext fun k => congrArg (ε k * ·) (twin_conj hg _))

/-- The cylinder function for the signs `χ` of closed curves. -/
def eval (χ : (ℝ → M) → ℝ) (A : Form M) : ℝ :=
  (D.cylinder fun k => χ fun τ => D.tori.q (D.pair (k, 1)) τ 0).eval e A

end TwinData

end FurtherProofs.Orbifold

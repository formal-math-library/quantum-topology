/-
Ends of a twisted framed four-manifold which are half cylinders over flat three-tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Torus ends

An end of a framed four-manifold of the form `T³ × (0, ∞)`, with the product of a flat metric, is
given by its coordinates: a map from `(0, ∞) × ℝ³` which is periodic for `ℤ³`.  The coordinate
fields, divided by the lengths of the sides of the torus, are orthonormal, but the frame of the
manifold may turn against them; the turn does not depend on the time.  The group of the twist acts
by translations of the torus.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd e G`: the coordinates of an end.
* `FurtherProofs.PropertyP.IsTorusTime τ Φ`: `τ` is the time on the ends `Φ k`.
* `FurtherProofs.PropertyP.IsEndSystem τ Φ`: the ends `Φ k` are all ends of the manifold.
* `FurtherProofs.PropertyP.HasNoInvariants q`: no imaginary quaternion is fixed by the twist.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinate fields on the end: time and the three coordinates of the torus. -/
def endBasis : Fin 4 → ℝ × (Fin 3 → ℝ) :=
  Fin.cons (1, 0) fun i => (0, Pi.single i 1)

/-- No imaginary quaternion commutes with all the quaternions of the twist. -/
def HasNoInvariants {G : Type*} (q : G → ℍ[ℝ]) : Prop :=
  ∀ v : ℍ[ℝ], v.re = 0 → (∀ g, q g * v = v * q g) → v = 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  (e : Fin 4 → (x : M) → TangentSpace I x) (G : Type*) [Group G] [MulAction G M]

/-- The coordinates `(t, x)` of an end `T³ × (0, ∞)` of a framed four-manifold. -/
structure TorusEnd where
  /-- The coordinate map. -/
  toFun : ℝ × (Fin 3 → ℝ) → M
  /-- The lengths of the sides of the torus. -/
  length : Fin 3 → ℝ
  /-- The frame of the coordinates in the frame of the manifold. -/
  turn : (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ
  /-- The translations of the torus by which the group acts. -/
  shift : G → Fin 3 → ℝ
  length_pos (i : Fin 3) : 0 < length i
  contDiff_turn (i j : Fin 4) : ContDiff ℝ ∞ fun x => turn x i j
  turn_mem (x : Fin 3 → ℝ) : turn x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ
  contMDiffOn_toFun : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I ∞ toFun {p | 0 < p.1}
  mfderiv_toFun (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 4) : 0 < t →
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I toFun (t, x) (endBasis i) =
      (Fin.cons 1 length : Fin 4 → ℝ) i • ∑ j, turn x i j • e j (toFun (t, x))
  toFun_eq_iff (t t' : ℝ) (x y : Fin 3 → ℝ) : 0 < t → 0 < t' →
    (toFun (t, x) = toFun (t', y) ↔ t = t' ∧ ∃ n : Fin 3 → ℤ, ∀ i, x i = y i + n i)
  smul_toFun (g : G) (t : ℝ) (x : Fin 3 → ℝ) : 0 < t →
    g • toFun (t, x) = toFun (t, fun i => x i + shift g i)

variable {e G}

/-- The torus ends `Φ k` are disjoint and make up the part of the manifold where `τ` is positive,
and `τ` is the time on them.  The manifold may have other ends. -/
structure IsTorusTime {κ : Type*} (τ : M → ℝ) (Φ : κ → TorusEnd e G) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ τ
  smul (g : G) (x : M) : τ (g • x) = τ x
  height (k : κ) (t : ℝ) (x : Fin 3 → ℝ) : 0 < t → τ ((Φ k).toFun (t, x)) = t
  exists_eq (x : M) : 0 < τ x → ∃ k y, (Φ k).toFun (τ x, y) = x
  disjoint (k l : κ) (t : ℝ) (x y : Fin 3 → ℝ) : 0 < t →
    (Φ k).toFun (t, x) = (Φ l).toFun (t, y) → k = l

/-- The torus ends `Φ k` are all ends of the manifold, and the time `τ` is an exhaustion. -/
structure IsEndSystem {κ : Type*} (τ : M → ℝ) (Φ : κ → TorusEnd e G) : Prop
    extends IsTorusTime τ Φ where
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}

end FurtherProofs.PropertyP

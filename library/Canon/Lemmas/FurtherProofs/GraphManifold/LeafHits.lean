/-
The places where a leaf plane meets closed transversals.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.DenseTransversals
import Canon.Lemmas.FurtherProofs.GraphManifold.FilledSet

/-!
# Hits

A taut foliation of a compact space has closed transversals that come close to every point in its
leaf.  The number of places where a leaf plane meets them inside a loop measures the size of the
disc that the loop bounds.

## Main definitions

* `IsDenseTransversal F ε γ`: the closed transversals `γ` come close to every point.
* `hits γ p K`: the places where the leaf plane `p` meets `γ` inside `K`.
-/

open Topology.Pseudogroup

namespace FurtherProofs.GraphManifold

universe u

variable {T : Type*} [MetricSpace T] {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y}

/-- The closed transversals `γ` of the foliation `F` come close to every point in its leaf. -/
structure IsDenseTransversal (F : CodimensionFoliation 3 1 Y) (ε : ℝ) (γ : C(T, Y)) : Prop where
  exists_isLeafNear : ∀ y, ∃ t, IsLeafNear F ε y (γ t)
  exists_injective : ∃ ρ > 0, ∀ t t', dist t t' < ρ → IsLeafNear F ρ (γ t) (γ t') → t = t'
  exists_hit : ∀ ρ > 0, ∃ η > 0, ∀ y t, dist y (γ t) < η →
    ∃ t', dist t t' < ρ ∧ IsLeafNear F ρ y (γ t')

/-- A taut foliation of a compact space has such transversals. -/
theorem exists_isDenseTransversal [CompactSpace Y] (hF : IsTopologicallyTaut F) {ε : ℝ}
    (hε : 0 < ε) : ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T) (γ : C(T, Y)),
      IsDenseTransversal F ε γ :=
  let ⟨T, hT, hT', γ, h1, h2, h3⟩ := exists_dense_transversals hF hε
  ⟨T, hT, hT', γ, h1, h2, h3⟩

/-- The places where the leaf plane `p` meets the transversals `γ` inside the set `K`. -/
def hits (γ : C(T, Y)) (p : ℂ → Y) (K : Set ℂ) : Set (T × ℂ) :=
  {u | γ u.1 = p u.2 ∧ u.2 ∈ filled K}

end FurtherProofs.GraphManifold

/-
Rigid discs of a kind, turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.KindDiscs

/-!
# Turned discs

When a disc hangs by its first negative puncture at a positive puncture of another one, this
puncture is at infinity in the coordinate of the building, and its own positive puncture is the last
one.

## Main definitions

* `KnotContact.DiscKind.IsMarkedTurned`: a rigid disc of a kind in this coordinate, with its
  equations.
-/

open UpperHalfPlane

noncomputable section

namespace KnotContact.DiscKind

open Compactness (Target Cylinders IsEndDisc)
open Gluing (MarkedDisc)

variable {X Y ι : Type} (𝒟 : DiscKind X Y)

/-- The marked disc `D` for the target `T` is the disc `d` of the kind, turned about: its first
puncture is at infinity, and what was at infinity is the last puncture.  It is regular, with as many
equations as there are symmetries. -/
structure IsMarkedTurned (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (flip : ι → ι) (N : Phase → Phase) (x : X → ι) (y : Y → ι) (d : 𝒟.Disc) {k n : ℕ}
    (hk : k + 1 = 𝒟.arity d) (D : MarkedDisc (k + 1) n) : Prop where
  target : D.target = T
  point : D.point = (Fin.snoc (fun i : Fin k => (𝒟.puncture d (Fin.cast hk 0) -
    𝒟.puncture d (Fin.cast hk i.succ))⁻¹) 0 : Fin (k + 1) → ℝ)
  map : ∀ z : ℂ, 0 < z.im →
    D.map z = (𝒟.map d).toComplex (𝒟.puncture d (Fin.cast hk 0) - z⁻¹)
  isEndDisc : IsEndDisc T L R V D.point (flip (y (𝒟.chord d (Fin.cast hk 0))))
    (Fin.snoc (fun i : Fin k => y (𝒟.chord d (Fin.cast hk i.succ))) (flip (x (𝒟.top d))) :
      Fin (k + 1) → ι) D.map
  isRegular : D.IsRegular 𝒯 L N
  card : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3
  /-- It is no cylinder if the covectors may be scaled. -/
  action_lt : 𝒟.scalings ≠ ⊥ → 𝒟.arity d = 1 →
    ∑ i, V.action (y (𝒟.chord d i)) < V.action (x (𝒟.top d))

end KnotContact.DiscKind

end

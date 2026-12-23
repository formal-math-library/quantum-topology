/-
Rigid discs of a kind as marked discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Regular
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs

/-!
# Rigid discs of a kind

The discs that are counted are glued as marked discs.  They are discs of a setting with as many
equations as there are symmetries.

## Main definitions

* `KnotContact.DiscKind.IsMarked`: a rigid disc of a kind with its equations.
* `KnotContact.DiscKind.IsMarkedDouble`: the same for discs with two positive punctures.
-/

open UpperHalfPlane

noncomputable section

namespace KnotContact.DiscKind

open Compactness (Target Cylinders IsEndDisc IsDoubleDisc)
open Gluing (MarkedDisc)

variable {X Y ι : Type} (𝒟 : DiscKind X Y)

/-- The marked disc `D` for the target `T` is the disc `d` of the kind, carried over by `back`.  It
is regular, with as many equations as there are symmetries. -/
structure IsMarked (back : HalfMap → HalfMap) (𝒯 : Set Target) (T : Target) (L : Set Phase) (R : ℝ)
    (V : Cylinders ι) (N : Phase → Phase) (x : X → ι) (y : Y → ι) (d : 𝒟.Disc) {n : ℕ}
    (D : MarkedDisc (𝒟.arity d) n) : Prop where
  target : D.target = T
  point : D.point = 𝒟.puncture d
  map : ∀ z : ℍ, back (𝒟.map d) z = D.map z
  isEndDisc : IsEndDisc T L R V D.point (x (𝒟.top d)) (fun i => y (𝒟.chord d i)) D.map
  isRegular : D.IsRegular 𝒯 L N
  card : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3
  /-- It is no cylinder if the covectors may be scaled. -/
  action_lt : 𝒟.scalings ≠ ⊥ → 𝒟.arity d = 1 →
    ∑ i, V.action (y (𝒟.chord d i)) < V.action (x (𝒟.top d))

/-- The marked disc `D` for the target `T` is the disc `d` of a kind with a second positive
puncture, carried over by `back`.  It is regular, with as many equations as there are symmetries. -/
structure IsMarkedDouble {𝒟 : DiscKind (X × X) Y} (second : 𝒟.Disc → ℝ)
    (back : HalfMap → HalfMap) (K : SpaceKnot) (p : Space) (𝒯 : Set Target) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ι) (flip : ι → ι) (N : Phase → Phase) (x : X → ι)
    (y : Y → ι) (d : 𝒟.Disc) {n : ℕ} (D : MarkedDisc (𝒟.arity d + 1) n) : Prop where
  target : D.target = T
  point : D.point = (Fin.snoc (𝒟.puncture d) (second d) : Fin (𝒟.arity d + 1) → ℝ)
  map : ∀ z : ℍ, back (𝒟.map d) z = D.map z
  isDoubleDisc : IsDoubleDisc K p T L R V (𝒟.puncture d) (second d) (x (𝒟.top d).1)
    (fun i => y (𝒟.chord d i)) (flip (x (𝒟.top d).2)) D.map
  isRegular : D.IsRegular 𝒯 L N
  card : 𝒟.scalings = ⊥ ∧ n = 2 ∨ 𝒟.scalings = Units.posSubgroup ℝ ∧ n = 3

end KnotContact.DiscKind

end

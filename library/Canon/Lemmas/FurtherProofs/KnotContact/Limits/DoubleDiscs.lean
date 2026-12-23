/-
Kinds of discs with two positive punctures in a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Chains
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# Discs with two positive punctures

The discs with a second positive puncture are discs of a setting of compactness, too: there the last
puncture has the cylinder of its chord with the ends exchanged.  Right of it the boundary is on the
fibre, left of it on the conormal of the knot.

## Main definitions

* `KnotContact.Compactness.IsFlip`: the exchange of the ends of the cylinders.
* `KnotContact.Compactness.IsPure`: cylinders with both edges on the conormal.
* `KnotContact.Compactness.IsDoubleDisc`: discs of a setting with a second positive puncture.
* `KnotContact.DiscKind.IsRealisedDouble`: kinds of such discs.
* `KnotContact.DiscKind.HasDoubleDiscs`: sequences of classes with their discs.
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type}

namespace Compactness

/-- The map `flip` exchanges the ends of the cylinders and of their framed chords. -/
structure IsFlip (V : Cylinders ι) (F : ι → S.FramedChord) (flip : ι → ι) : Prop where
  /-- Twice is nothing. -/
  involutive : Function.Involutive flip
  /-- The ends are exchanged by `z ↦ -1 / z`. -/
  map_flip : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 → V.map (flip i) z = V.map i (-z⁻¹)
  /-- The actions change their signs. -/
  action_flip : ∀ i, V.action (flip i) = -V.action i
  /-- The framed chords are reversed. -/
  framing_flip : ∀ i, 0 < V.action i → F (flip i) = (F i).reverse

variable (K) in
/-- Both edges of the cylinder are on the conormal. -/
def IsPure (V : Cylinders ι) (i : ι) : Prop :=
  ∀ t : ℝ, t ≠ 0 → V.map i t ∈ conormalCone K

variable (K p) in
/-- A disc of the setting with the punctures `b` and a last one `b'`, which is positive: right of it
the boundary is on the fibre, left of it on the conormal. -/
def IsDoubleDisc (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι) {k : ℕ} (b : Fin k → ℝ)
    (b' : ℝ) (c : ι) (e : Fin k → ι) (e' : ι) (w : ℂ → Phase) : Prop :=
  StrictMono (Fin.snoc b b' : Fin (k + 1) → ℝ) ∧
    IsEndDisc T L R V (Fin.snoc b b' : Fin (k + 1) → ℝ) c (Fin.snoc e e' : Fin (k + 1) → ι) w ∧
      HasSides V (conormalCone K) (fibreCone p) (Fin.snoc b b' : Fin (k + 1) → ℝ)
        (Fin.snoc e e' : Fin (k + 1) → ι) (Fin.last k) w

end Compactness

open Compactness

variable {X Y : Type}

/-- The discs of the kind `𝒟`, carried over by `back`, are the discs of a setting for the target `T`
with two positive ends: the cylinder `x a` at infinity and `x a'` with its ends exchanged at the
last puncture, which `second` gives, where `(a, a')` is the top.  The exponent of `U` is zero. -/
structure DiscKind.IsRealisedDouble (𝒟 : DiscKind (X × X) Y) (second : 𝒟.Disc → ℝ)
    (back : HalfMap → HalfMap) (T : Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (F : ι → S.FramedChord) (flip : ι → ι) (x : X → ι) (y : Y → ι) : Prop where
  /-- Chords have different cylinders. -/
  injective : Function.Injective x ∧ Function.Injective y
  /-- They have positive actions. -/
  action_pos : (∀ a, 0 < V.action (x a)) ∧ ∀ b, 0 < V.action (y b)
  /-- The symmetries are those of the target. -/
  hasScalings : T.HasScalings 𝒟.scalings
  /-- They are carried over. -/
  back_move : ∀ g c u, back (HalfMap.move g c u) = HalfMap.move g c (back u)
  /-- The two positive chords are of different sorts. -/
  top_ne : ∀ D E, (𝒟.top D).1 ≠ (𝒟.top E).2
  /-- The discs are discs of the setting, with their classes, but for that right of the last
  puncture, where the boundary changes from the conormal to the fibre. -/
  exists_isDoubleDisc : ∀ D, ∃ u : ℂ → Phase, (∀ z : UpperHalfPlane, back (𝒟.map D) z = u z) ∧
    IsDoubleDisc K p T L R V (𝒟.puncture D) (second D) (x (𝒟.top D).1) (fun i => y (𝒟.chord D i))
      (flip (x (𝒟.top D).2)) u ∧
    ∀ β m, 𝒟.HasArcs D β m ↔ ∃ A : Fin (𝒟.arity D + 1 + 1) → Fin 3 → ℤ,
      S.HasClasses u (Fin.snoc (𝒟.puncture D) (second D) : Fin (𝒟.arity D + 1) → ℝ)
        (fun i => F ((Fin.snoc (fun i => y (𝒟.chord D i)) (flip (x (𝒟.top D).2)) :
          Fin (𝒟.arity D + 1) → ι) i)) (F (x (𝒟.top D).1)) A ∧
        (β = fun j => ofAdd (A j.castSucc 0, A j.castSucc 1)) ∧ m = 0
  /-- These are all discs with such a change of the boundary. -/
  exists_disc : ∀ {k : ℕ} {b : Fin k → ℝ} {b' : ℝ} {a : X × X} {c : Fin k → Y} {u : ℂ → Phase},
    IsDoubleDisc K p T L R V b b' (x a.1) (fun i => y (c i)) (flip (x a.2)) u → ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        second D = b' ∧ ∀ z : UpperHalfPlane, back (𝒟.map D) z = u z

/-- The discs `u n` of the setting, with the punctures `b n` and `b' n` and the letters `e`, have
the classes `v n`. -/
structure DiscKind.HasDoubleDiscs (𝒟 : DiscKind (X × X) Y) (K : SpaceKnot) (p : Space) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ι) (flip : ι → ι) (x : X → ι) (y : Y → ι) {a : X × X}
    {w : ChordWord Y} {m : ℤ} (v : ℕ → 𝒟.Moduli a w m) {k : ℕ} (b : ℕ → Fin k → ℝ) (b' : ℕ → ℝ)
    (e : Fin k → Y) (u : ℕ → ℂ → Phase) : Prop where
  /-- They are discs. -/
  isDoubleDisc : ∀ n, IsDoubleDisc K p T L R V (b n) (b' n) (x a.1) (fun i => y (e i))
    (flip (x a.2)) (u n)
  /-- They have these classes. -/
  exists_eq : ∀ n, ∃ U : 𝒟.maps a w m, MapModuli.mk _ U = v n ∧
    ∀ z : UpperHalfPlane, U.1 z = u n z

end KnotContact

end

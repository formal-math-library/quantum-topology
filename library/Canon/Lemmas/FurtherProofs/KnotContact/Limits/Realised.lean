/-
Kinds of discs whose discs are those of a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Kinds of discs in a setting of compactness

The limits of discs are known in a setting of compactness, where the ends of discs are cylinders with
names.  The discs of a link, those of a cobordism and those of its two ends are kinds of discs of such
settings, so their limits are buildings of discs that are counted.

## Main definitions

* `KnotContact.Compactness.Target.HasScalings`: the scalings that keep a target.
* `KnotContact.Compactness.IsFramedSetting`: settings with framed chords for the cylinders.
* `KnotContact.DiscKind.IsRealised`: kinds of discs of a setting.
* `KnotContact.DiscKind.HasDiscs`: sequences of classes with their discs.
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type}

namespace Compactness

/-- Either all scalings keep the target and `G` has them all, or `G` is trivial and only scalings near
the identity nearly keep the target. -/
def Target.HasScalings (T : Target) (G : Subgroup ℝˣ) : Prop :=
  (G = Units.posSubgroup ℝ ∧ ∀ c : ℝ, 0 < c → (T.scale c).IsSame T) ∨
    G = ⊥ ∧ ∀ (c : ℕ → ℝ) (T' : Target), (∀ n, 0 < c n) →
      TendstoTarget (fun n => T.scale (c n)) T' → T'.IsSame T → Tendsto c atTop (𝓝 1)

/-- A setting of compactness with boundary on the cone over a link, and framed chords of its
cylinders. -/
structure IsFramedSetting (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (F : ι → S.FramedChord) : Prop extends IsSetting 𝒯 L R V where
  /-- The boundary is on the cone over the link. -/
  subset : L ⊆ conormalCone K ∪ fibreCone p
  /-- The framed chords are those of the cylinders. -/
  curve_eq : ∀ i, ∀ z ∈ upperHalf, z ≠ 0 →
    (V.map i z).2 ≠ 0 ∧ unitCovector (V.map i z) = (F i).curve z.arg

end Compactness

open Compactness

variable {X Y : Type}

/-- The discs of the kind `𝒟`, carried over by `back`, are the discs of a setting for the target `T`
with the cylinder `x a` at infinity and the cylinders `y b` at the finite punctures.  The classes of
their arcs are those for the framed chords `F`, and `κ` gives the exponent of `U`; it is zero if discs
have arcs on the fibre. -/
structure DiscKind.IsRealised (𝒟 : DiscKind X Y) (back : HalfMap → HalfMap) (T : Target)
    (L : Set Phase) (R : ℝ) (V : Cylinders ι) (F : ι → S.FramedChord) (κ : ℤ →+ ℤ) (x : X → ι)
    (y : Y → ι) : Prop where
  /-- Chords have different cylinders. -/
  injective : Function.Injective x ∧ Function.Injective y
  /-- The punctures are negative, but for that at infinity. -/
  action_pos : (∀ a, 0 < V.action (x a)) ∧ ∀ b, 0 < V.action (y b)
  /-- The symmetries are those of the target. -/
  hasScalings : T.HasScalings 𝒟.scalings
  /-- They are carried over. -/
  back_move : ∀ g c u, back (HalfMap.move g c u) = HalfMap.move g c (back u)
  /-- The discs are discs of the setting, with their classes. -/
  exists_isEndDisc : ∀ D, StrictMono (𝒟.puncture D) ∧ ∃ u : ℂ → Phase,
    (∀ z : UpperHalfPlane, back (𝒟.map D) z = u z) ∧
    IsEndDisc T L R V (𝒟.puncture D) (x (𝒟.top D)) (fun i => y (𝒟.chord D i)) u ∧
    ∀ β m, 𝒟.HasArcs D β m ↔ ∃ A, S.HasClasses u (𝒟.puncture D) (fun i => F (y (𝒟.chord D i)))
      (F (x (𝒟.top D))) A ∧ (β = fun j => ofAdd (A j 0, A j 1)) ∧ m = κ (∑ j, A j 2)
  /-- These are all. -/
  exists_disc : ∀ {k : ℕ} {b : Fin k → ℝ} {a : X} {c : Fin k → Y} {u : ℂ → Phase}, StrictMono b →
    IsEndDisc T L R V b (x a) (fun i => y (c i)) u → ∃ D, 𝒟.top D = a ∧
      (⟨𝒟.arity D, 𝒟.puncture D, 𝒟.chord D⟩ : Σ k, (Fin k → ℝ) × (Fin k → Y)) = ⟨k, b, c⟩ ∧
        ∀ z : UpperHalfPlane, back (𝒟.map D) z = u z
  /-- Where exponents are counted no arc is on the fibre. -/
  eq_zero_or : κ = 0 ∨ ∀ {k : ℕ} {b : Fin k → ℝ} {a : X} {c : Fin k → Y} {u : ℂ → Phase},
    IsEndDisc T L R V b (x a) (fun i => y (c i)) u → ∀ t : ℝ, (∀ i, t ≠ b i) → (u t).1 ≠ p

/-- The discs `u n` of the setting, with the punctures `b n` and the letters `e`, have the classes
`v n`. -/
structure DiscKind.HasDiscs (𝒟 : DiscKind X Y) (T : Target) (L : Set Phase) (R : ℝ)
    (V : Cylinders ι) (x : X → ι) (y : Y → ι) {a : X} {w : ChordWord Y} {m : ℤ}
    (v : ℕ → 𝒟.Moduli a w m) {k : ℕ} (b : ℕ → Fin k → ℝ) (e : Fin k → Y) (u : ℕ → ℂ → Phase) :
    Prop where
  /-- The punctures are in order. -/
  strictMono : ∀ n, StrictMono (b n)
  /-- They are discs. -/
  isEndDisc : ∀ n, IsEndDisc T L R V (b n) (x a) (fun i => y (e i)) (u n)
  /-- They have these classes. -/
  exists_eq : ∀ n, ∃ U : 𝒟.maps a w m, MapModuli.mk _ U = v n ∧
    ∀ z : UpperHalfPlane, U.1 z = u n z

end KnotContact

end

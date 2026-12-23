/-
Words read along the boundary of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.TorusFrame

/-!
# Words of discs and half discs

A disc with boundary over a conormal torus and a fibre sphere has a word: the classes of its
boundary arcs with the letters of its punctures between them.  A frame over the disc gives the
boundary on the torus three coordinates, all of period `2π`; the third one counts fibre spheres.

The word is read from the left to the right.  What has been read at a boundary point depends on the
coordinates with which the point is reached: it does not change with them along an arc, it gains a
class when they are turned back, and at a puncture it gains the letter.

A half disc whose half circle is near a chord has a word of its own, read from the end of the chord
to its beginning.  So the words of discs that break, or are glued, can be put together.

## Main definitions

* `KnotContact.LinkCoordinates K p`: the choices that give coordinates.
* `KnotContact.LinkCoordinates.HasCoordinates`: the coordinates of a boundary point with a frame.
* `KnotContact.LinkCoordinates.FramedChord`: chords with a frame and coordinates of their ends.
* `KnotContact.LinkCoordinates.IsFramedDisc`: maps that tend to framed chords.
* `KnotContact.LinkCoordinates.HasClasses`: the classes of the boundary arcs.
* `KnotContact.arcWord`: the word of classes and letters.
* `KnotContact.IsReading`, `KnotContact.LinkCoordinates.Carries`: the word of a half disc.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- Whole turns of three angles. -/
def turns (n : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun j => 2 * Real.pi * n j

/-- The choices by which the points of the torus over the knot `K` get coordinates: a Seifert normal
field and quaternion frames for it.  The point `p` of the fibre sphere is off the knot. -/
structure LinkCoordinates (K : SpaceKnot) (p : Space) where
  /-- The normal field. -/
  normal : ℝ → Space
  /-- It is a Seifert normal field. -/
  isSeifertNormal : IsSeifertNormal K normal
  /-- The frames. -/
  frame : ℝ × ℝ → sphere (0 : ℍ[ℝ]) 1
  /-- They belong to the normal field. -/
  isTorusFrame : IsTorusFrame K normal frame
  /-- The point is off the knot. -/
  ne : ∀ s, K 0 s ≠ p

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)

/-- The frame with the coordinates `v`.  It has the period `2π` in each of them. -/
def frameAt (v : Fin 3 → ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  S.frame (v 0, v 1) * halfTurn (v 0 + v 1 + 2 * v 2)

/-- The boundary point `x` with the frame `g` has the coordinates `v`.  On the torus the first two
are those of its covector, and among the frames over this covector the one with the coordinates `v`
is nearest to `g`.  On the fibre sphere all coordinates are zero. -/
def HasCoordinates (x : Phase) (g : sphere (0 : ℍ[ℝ]) 1) (v : Fin 3 → ℝ) : Prop :=
  x.1 = p ∧ v = 0 ∨ torusPoint K S.normal (v 0) (v 1) = unitCovector x ∧
    0 < (star (S.frameAt v : ℍ[ℝ]) * g).re ∧ (star (S.frameAt v : ℍ[ℝ]) * g).imI = 0

/-- A chord with a frame: its unit covectors, from the right end at `0` to the left end at `π`, a
frame that is opposite to none of them, and coordinates of the two ends. -/
structure FramedChord where
  /-- The unit covectors. -/
  curve : ℝ → Phase
  /-- They are continuous. -/
  continuousOn : ContinuousOn curve (Icc 0 Real.pi)
  /-- They are unit covectors. -/
  norm_eq_one : ∀ t ∈ Icc 0 Real.pi, ‖(curve t).2‖ = 1
  /-- The frame. -/
  frame : sphere (0 : ℍ[ℝ]) 1
  /-- It is opposite to none of them. -/
  ne : ∀ t ∈ Icc 0 Real.pi, (adPair frame).1 ≠ -imQuat (curve t).2
  /-- Coordinates of the right end. -/
  right : Fin 3 → ℝ
  /-- They are. -/
  right_mem : S.HasCoordinates (curve 0) frame right
  /-- Coordinates of the left end. -/
  left : Fin 3 → ℝ
  /-- They are. -/
  left_mem : S.HasCoordinates (curve Real.pi) frame left

variable {ι : Type*}

/-- The map `u` of the half plane without the punctures `x i` is continuous, has its boundary on the
cone over the link and tends to the framed chords `e i` at the punctures and `c` at infinity. -/
structure IsFramedDisc (u : ℂ → Phase) (x : ι → ℝ) (e : ι → S.FramedChord) (c : S.FramedChord) :
    Prop where
  /-- The map is continuous. -/
  continuousOn : ContinuousOn u {z | z ∈ upperHalf ∧ ∀ i, z ≠ x i}
  /-- It avoids the zero section. -/
  fibre_ne_zero : ∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (u z).2 ≠ 0
  /-- The boundary is on the cone over the link. -/
  boundary : ∀ t : ℝ, (∀ i, t ≠ x i) → u t ∈ conormalCone K ∪ fibreCone p
  /-- At infinity it tends to its framed chord. -/
  tendsto_top : Tendsto (fun z : ℂ => dist (unitCovector (u z)) (c.curve z.arg))
    (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 0)
  /-- At the punctures it tends to their framed chords. -/
  tendsto : ∀ i, Tendsto (fun z : ℂ => dist (unitCovector (u z)) ((e i).curve (z - x i).arg))
    (𝓝[upperHalf \ {(x i : ℂ)}] x i) (𝓝 0)

/-- The boundary arcs of the map `u`, numbered from the left to the right, have the classes `A`.
The coordinates are taken for frames `G` that are nowhere opposite to the covectors and that are
those of the framed chords near the punctures and far away.  Each arc begins at the right end of the
chord to its left and ends at the left end of the chord to its right, turned by its class. -/
def HasClasses (u : ℂ → Phase) {k : ℕ} (x : Fin k → ℝ) (e : Fin k → S.FramedChord)
    (c : S.FramedChord) (A : Fin (k + 1) → Fin 3 → ℤ) : Prop :=
  ∃ (G : ℂ → sphere (0 : ℍ[ℝ]) 1) (lift : ℝ → Fin 3 → ℝ), Continuous G ∧
    (∀ z ∈ upperHalf, (∀ i, z ≠ x i) → (adPair (G z)).1 ≠ -imQuat (direction (u z))) ∧
    (∀ᶠ z in cocompact ℂ, G z = c.frame) ∧ (∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), G z = (e i).frame) ∧
    (∀ t : ℝ, (∀ i, t ≠ x i) → ContinuousAt lift t ∧ S.HasCoordinates (u t) (G t) (lift t)) ∧
    Tendsto lift atBot (𝓝 c.left) ∧ Tendsto lift atTop (𝓝 (c.right + turns (A (Fin.last k)))) ∧
    ∀ i, Tendsto lift (𝓝[<] x i) (𝓝 ((e i).left + turns (A i.castSucc))) ∧
      Tendsto lift (𝓝[>] x i) (𝓝 (e i).right)

end LinkCoordinates

variable {W : Type*} [Monoid W] {ι : Type*}

/-- The classes `A` with the letters between them: `A 0, letter 0, A 1, …, letter (k - 1), A k`. -/
def arcWord (κ : Multiplicative (Fin 3 → ℤ) →* W) {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ)
    (letter : Fin k → W) : W :=
  κ (Multiplicative.ofAdd (A 0)) *
    (List.ofFn fun i => letter i * κ (Multiplicative.ofAdd (A i.succ))).prod

/-- The word `F t v` has been read on the interval from `a` to `b` when the boundary point `t` is
reached with the coordinates `v`; the points with these coordinates are given by `C`.  It does not
change with `v` along an arc, gains the class `κ n` when the coordinates are turned back by `n`, and
gains `letter i` at the puncture `x i`, which is left with the coordinates `right i` when it is
reached with the coordinates `left i`. -/
structure IsReading (κ : Multiplicative (Fin 3 → ℤ) →* W) (C : ℝ → (Fin 3 → ℝ) → Prop)
    (x : ι → ℝ) (left right : ι → Fin 3 → ℝ) (letter : ι → W) (a b : ℝ)
    (F : ℝ → (Fin 3 → ℝ) → W) : Prop where
  /-- There are coordinates. -/
  exists_mem : ∀ t ∈ Icc a b, (∀ i, t ≠ x i) → ∃ v, C t v
  /-- The class of a turn. -/
  turn : ∀ t ∈ Icc a b, (∀ i, t ≠ x i) → ∀ v n, C t v → C t (v + turns n) →
    F t (v + turns n) * κ (Multiplicative.ofAdd n) = F t v
  /-- The word along an arc. -/
  arc : ∀ t ∈ Icc a b, (∀ i, t ≠ x i) → ∀ v, C t v → ∀ᶠ s in 𝓝[Icc a b] t,
    ∃ v', C s v' ∧ dist v' v ≤ 1 ∧ F s v' = F t v
  /-- The letter of a puncture. -/
  puncture : ∀ i, x i ∈ Icc a b → ∃ w,
    (∀ᶠ s in 𝓝[<] x i, ∃ v, C s v ∧ dist v (left i) ≤ 1 ∧ F s v = w) ∧
      ∀ᶠ s in 𝓝[>] x i, ∃ v, C s v ∧ dist v (right i) ≤ 1 ∧ F s v = w * letter i

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)

/-- The map `u`, with the framed chords `e i` and the letters `letter i` at its punctures `x i`, has
the word `w` on the half disc of radius `r` about the real point `m`, whose half circle is near the
framed chord `c`.  It is read along the boundary from the left end of the chord to the right one,
with coordinates for frames that are nowhere opposite to the covectors and that are constant outside
the half disc and near the punctures. -/
def Carries (κ : Multiplicative (Fin 3 → ℤ) →* W) (u : ℂ → Phase) (x : ι → ℝ)
    (e : ι → S.FramedChord) (letter : ι → W) (m r : ℝ) (c : S.FramedChord) (w : W) : Prop :=
  ∃ (G : ℂ → sphere (0 : ℍ[ℝ]) 1) (F : ℝ → (Fin 3 → ℝ) → W), Continuous G ∧
    (∀ z ∈ upperHalf, ‖z - m‖ ≤ r → (∀ i, z ≠ x i) →
      (adPair (G z)).1 ≠ -imQuat (direction (u z))) ∧
    (∀ z : ℂ, r ≤ ‖z - m‖ → G z = c.frame) ∧
    (∀ i, |x i - m| ≤ r → |x i - m| < r ∧ ∀ᶠ z in 𝓝 (x i : ℂ), G z = (e i).frame) ∧
    IsReading κ (fun t => S.HasCoordinates (u t) (G t)) x (fun i => (e i).left)
      (fun i => (e i).right) letter (m - r) (m + r) F ∧
    (∃ v, S.HasCoordinates (u ↑(m - r)) c.frame v ∧ dist v c.left ≤ 1 ∧ F (m - r) v = 1) ∧
    ∃ v, S.HasCoordinates (u ↑(m + r)) c.frame v ∧ dist v c.right ≤ 1 ∧ F (m + r) v = w

end LinkCoordinates

end KnotContact

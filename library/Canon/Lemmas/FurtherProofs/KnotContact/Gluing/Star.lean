/-
Buildings of two levels whose discs are framed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Discs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Stretch

/-!
# Buildings of framed discs

Discs hang at some punctures of an upper disc.  All of them are framed by equations that read their
values, and the targets have a neck between the upper disc and the lower ones.

## Main definitions

* `KnotContact.Gluing.IsStar 𝒯 L R V N δ D E p c e e' T`: these buildings.
* `KnotContact.Gluing.StarIndex p k'`: the punctures that remain, with `KnotContact.Gluing.source`,
  `KnotContact.Gluing.starEnds`, `KnotContact.Gluing.starPoint`: where they are and their cylinders.
-/

open Set

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsEndDisc)

variable {ι ν : Type*} {k n : ℕ} {k' n' : ι → ℕ}

/-- The punctures of the upper disc at which nothing hangs, and those of the lower discs. -/
abbrev StarIndex (p : ι → Fin k) (k' : ι → ℕ) : Type _ :=
  {j // j ∉ range p} ⊕ Σ i, Fin (k' i)

/-- The puncture of the upper disc from which a puncture comes. -/
def source (p : ι → Fin k) (k' : ι → ℕ) : StarIndex p k' → Fin k :=
  Sum.elim Subtype.val fun x => p x.1

/-- The cylinders at the punctures that remain. -/
def starEnds (p : ι → Fin k) (e : Fin k → ν) (e' : ∀ i, Fin (k' i) → ν) : StarIndex p k' → ν :=
  Sum.elim (fun j => e j) fun x => e' x.1 x.2

/-- The places of the punctures of the lower discs. -/
def starPoint (p : ι → Fin k) (E : ∀ i, MarkedDisc (k' i) (n' i)) : StarIndex p k' → ℝ :=
  Sum.elim (fun _ => 0) fun x => (E x.1).point x.2

/-- The lower discs, named by the punctures where they hang. -/
def lowerMap (p : ι → Fin k) (E : ∀ i, MarkedDisc (k' i) (n' i)) : Fin k → ℂ → Phase :=
  Function.extend p (fun i => (E i).map) 0

/-- The framed discs `E i` hang at the punctures `p i` of the framed disc `D`; the cylinders at the
ends are `c` and `e j` for `D` and `e' i j` for `E i`.  The targets `T R` have necks of the length
`R`, above which they are the target of `D`, and below which that of the discs `E i`. -/
structure IsStar (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ν) (N : Phase → Phase)
    (δ : ℝ) (D : MarkedDisc k n) (E : ∀ i, MarkedDisc (k' i) (n' i)) (p : ι → Fin k) (c : ν)
    (e : Fin k → ν) (e' : ∀ i, Fin (k' i) → ν) (T : ℝ → Target) : Prop where
  injective : Function.Injective p
  mem : ∀ R, T R ∈ 𝒯
  isSpread : D.IsSpread ∧ StrictMono D.point
  isSpread_lower : ∀ i, (E i).IsSpread ∧ StrictMono (E i).point
  isEndDisc : D.target ∈ 𝒯 ∧ IsEndDisc D.target L R V D.point c e D.map
  isEndDisc_lower : ∀ i, (E i).target ∈ 𝒯 ∧
    IsEndDisc (E i).target L R V (E i).point (e (p i)) (e' i) (E i).map
  isFramed : ∃ m C M, D.closedPiece.IsFramed 𝒯 L N m C M (endWeight D.marks δ δ)
  isFramed_lower : ∀ i, ∃ m C M, (E i).openPiece.IsFramed 𝒯 L N m C M (endWeight (E i).marks δ 0)
  /-- The covectors of a cylinder grow if and only if its action is positive. -/
  exists_exponent : ∀ i, ∃ κ : ℝ, 0 < κ * V.action i ∧ ∀ a : ℝ, 0 < a → ∀ z ∈ upperHalf, z ≠ 0 →
    V.map i (a * z) = scaleFibre (a ^ κ) (V.map i z)
  action_pos : 0 < V.action c ∧ ∀ i, 0 < V.action (e (p i))
  /-- The targets are that of the upper disc above the necks, and everywhere if its covectors tend
  to zero at a puncture without a neck. -/
  isAbove : ∃ b : ℝ, 0 ≤ b ∧ (b = 0 ∨ ∀ j ∉ range p, V.action (e j) < 0) ∧ IsAbove T D.target b
  /-- They are those of the lower discs below the necks, and everywhere if the covectors of such a
  disc tend to infinity at a finite puncture. -/
  isBelow : ∀ i, ∃ b : ℝ, 0 ≤ b ∧ (b = 0 ∨ ∀ j, 0 < V.action (e' i j)) ∧ IsBelow T (E i).target b

end KnotContact.Gluing

end

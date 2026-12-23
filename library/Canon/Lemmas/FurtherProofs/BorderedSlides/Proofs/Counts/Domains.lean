/-
Domains read on the darts of a map.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlideMap

/-!
# Domains on the darts of a map

A domain of a diagram is read on the darts of its map: a function on the darts that is constant on
faces, vanishes on marked faces and has at every crossing of the diagram an alternating sum given by
the two generators.  Its index is counted by the darts of the bigons and by those at the points of
the generators.

## Main definitions

* `FurtherProofs.BorderedSlides.Curves`: the curves through the crossings, by labels.
* `FurtherProofs.BorderedSlides.IsTuple`: generators.
* `FurtherProofs.BorderedSlides.IsDomain`: non-negative domains from one generator to another.
* `FurtherProofs.BorderedSlides.weight`: four times the index of a domain without chords.
* `FurtherProofs.BorderedSlides.rigid`: the domains of a given weight with given values at some
  darts.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

noncomputable section

namespace FurtherProofs.BorderedSlides

variable {M : SquareMap}

/-- The sign of a quadrant. -/
def dartSign (d : M.Dart) : ℤ := if M.parity d then -1 else 1

/-- Two darts lie at the same crossing. -/
def AtCrossing (x y : M.Dart) : Prop := y = x ∨ y = M.fA x ∨ y = M.fB x ∨ y = M.fA (M.fB x)

variable (M) in
/-- The curves of a map, by labels: through every crossing there are an alpha and a beta curve.  The
free crossings are those of the diagram, not of its cap, and a generator has a point on each full
curve. -/
structure Curves (ι κ : Type) where
  /-- The alpha curve at a dart. -/
  alpha : M.Dart → ι
  /-- The beta curve at a dart. -/
  beta : M.Dart → κ
  /-- The darts at the crossings of the diagram. -/
  free : Set M.Dart
  /-- The alpha curves on which every generator has a point. -/
  fullA : Set ι
  /-- The beta curves on which every generator has a point. -/
  fullB : Set κ
  /-- An alpha edge lies on one alpha curve. -/
  alpha_sA : ∀ x, alpha (M.sA x) = alpha x
  /-- The quadrants at a crossing have the same alpha curve. -/
  alpha_fA : ∀ x, alpha (M.fA x) = alpha x
  /-- The quadrants at a crossing have the same alpha curve. -/
  alpha_fB : ∀ x, alpha (M.fB x) = alpha x
  /-- A beta edge lies on one beta curve. -/
  beta_sB : ∀ x, beta (M.sB x) = beta x
  /-- The quadrants at a crossing have the same beta curve. -/
  beta_fA : ∀ x, beta (M.fA x) = beta x
  /-- The quadrants at a crossing have the same beta curve. -/
  beta_fB : ∀ x, beta (M.fB x) = beta x
  /-- A crossing is free or not. -/
  free_fA : ∀ x, M.fA x ∈ free ↔ x ∈ free
  /-- A crossing is free or not. -/
  free_fB : ∀ x, M.fB x ∈ free ↔ x ∈ free

variable {ι κ : Type}

/-- A generator, as the set of the darts at its points: at most one point on each curve and exactly
one on the full ones. -/
structure IsTuple (C : Curves M ι κ) (X : Set M.Dart) : Prop where
  /-- The points are crossings of the diagram. -/
  free : X ⊆ C.free
  /-- All quadrants at a point belong to the set. -/
  fA_mem : ∀ x ∈ X, M.fA x ∈ X
  /-- All quadrants at a point belong to the set. -/
  fB_mem : ∀ x ∈ X, M.fB x ∈ X
  /-- There is at most one point on each alpha curve. -/
  alpha_unique : ∀ x ∈ X, ∀ y ∈ X, C.alpha x = C.alpha y → AtCrossing x y
  /-- There is at most one point on each beta curve. -/
  beta_unique : ∀ x ∈ X, ∀ y ∈ X, C.beta x = C.beta y → AtCrossing x y
  /-- There is a point on each full alpha curve. -/
  alpha_exists : ∀ i ∈ C.fullA, ∃ x ∈ X, C.alpha x = i
  /-- There is a point on each full beta curve. -/
  beta_exists : ∀ j ∈ C.fullB, ∃ x ∈ X, C.beta x = j

/-- The alternating sum of a function round the crossing of a dart. -/
def cornerSum (v : M.Dart → ℤ) (d : M.Dart) : ℤ :=
  v d - v (M.fA d) - v (M.fB d) + v (M.fA (M.fB d))

/-- A non-negative domain from `X` to `Y`. -/
structure IsDomain (F X Y : Set M.Dart) (v : M.Dart → ℤ) : Prop where
  /-- The function is constant on faces. -/
  sA : ∀ d, v (M.sA d) = v d
  /-- The function is constant on faces. -/
  sB : ∀ d, v (M.sB d) = v d
  /-- It vanishes on marked faces. -/
  marked : ∀ d, M.marked d → v d = 0
  /-- It is not negative. -/
  nonneg : ∀ d, 0 ≤ v d
  /-- Its corners at the free crossings are the points of the generators. -/
  corner : ∀ d ∈ F, cornerSum v d = dartSign d * (X.indicator 1 d - Y.indicator 1 d)

/-- The sum of the values at the darts of a set. -/
def dartSum (X : Set M.Dart) (v : M.Dart → ℤ) : ℤ := ∑ᶠ d ∈ X, v d

variable (M) in
/-- The darts of the bigons. -/
def bigonDarts : Set M.Dart := {d | M.sA d = M.sB d}

/-- Four times the index of a domain from `X` to `Y` without chords. -/
def weight (X Y : Set M.Dart) (v : M.Dart → ℤ) : ℤ :=
  dartSum (bigonDarts M) v + dartSum X v + dartSum Y v

/-- The domains from `X` to `Y` of weight `c` with the values `f` at the darts `z`. -/
def rigid (F : Set M.Dart) {σ : Type} (z : σ → M.Dart) (f : σ → ℤ) (c : ℤ) (X Y : Set M.Dart) :
    Set (M.Dart → ℤ) :=
  {v | IsDomain F X Y v ∧ (∀ j, v (z j) = f j) ∧ weight X Y v = c}

end FurtherProofs.BorderedSlides

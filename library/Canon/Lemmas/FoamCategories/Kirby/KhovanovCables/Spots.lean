/-
Crossings and points of towers of complexes of planar words, on the summands of the complexes.
-/
import Canon.FoamCategories.Kirby.LocalMove

/-!
# Crossings and points of towers

A summand of the complex of a tower smooths every crossing of the tower in one of two ways, and
through every point of a level of the tower runs a component of the summand, which can carry a dot.
So a crossing is a function on the summands and a point a family of dotted cobordisms from the
summands to themselves.

## Main definitions

* `FoamCat.SpotState`, `FoamCat.SpotDot`: such functions and families.
* `FoamCat.KeepsState`, `FoamCat.CarriesDot`: chain maps that respect them.
* `FoamCat.towerState`, `FoamCat.towerDot`: the crossings and the points of a tower.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- One of the two smoothings of a crossing for every summand of a complex. -/
abbrev SpotState (X : TangleKom k n) : Type := ∀ i, (X.1.X i).ι → Bool

/-- A dotted cobordism from every summand of a complex to itself. -/
abbrev SpotDot (X : TangleKom k n) : Type :=
  ∀ i (x : (X.1.X i).ι), DottedCobordism ((X.1.X i).X x).smoothing ((X.1.X i).X x).smoothing

/-- The chain map joins only summands on which the two functions agree. -/
def KeepsState {X Y : TangleKom k n} (f : X.1 ⟶ Y.1) (s : SpotState X) (t : SpotState Y) : Prop :=
  ∀ i x y, f.f i x y ≠ 0 → s i x = t i y

/-- The chain map commutes with the dotted cobordisms on its two sides. -/
def CarriesDot {X Y : TangleKom k n} (f : X.1 ⟶ Y.1) (A : SpotDot X) (B : SpotDot Y) : Prop :=
  ∀ i x y, Cob3Dotl.homMk k (A i x) ≫ (f.f i x y).hom =
    (f.f i x y).hom ≫ Cob3Dotl.homMk k (B i y)

/-! ### Spots of stacks -/

/-- No dot. -/
def noDot (X : TangleKom k n) : SpotDot X := fun _ _ => DottedCobordism.id _

/-- A dot at a boundary point. -/
def rimDot (X : TangleKom k n) (x : Fin n) : SpotDot X := fun _ _ => dotAt _ (Sum.inl x)

/-- Dotted cobordisms on the summands of the upper and of the lower factor of a stack. -/
def slotDots {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)} (A : SpotDot X) (B : SpotDot Y)
    (z : ∀ i, ComplexSummand (stackFamily X.1 Y.1 i)) :
    ∀ i, DottedCobordism (((stackFamily X.1 Y.1 i).X (z i).1).X (z i).2).smoothing
      (((stackFamily X.1 Y.1 i).X (z i).1).X (z i).2).smoothing
  | ⟨0, _⟩ => A _ (z 0).2
  | ⟨1, _⟩ => B _ (z 1).2

/-- Dotted cobordisms on the two factors of a stack, one on top of the other. -/
def SpotDot.stack {X : TangleKom k (b + c)} {Y : TangleKom k (a + b)} (A : SpotDot X)
    (B : SpotDot Y) : SpotDot (X.stack Y) :=
  fun _ z => (stackArcs a b c).dotMap (slotDots A B z.1)

/-- A crossing of the upper factor of a stack. -/
def SpotState.upper {X : TangleKom k (b + c)} (s : SpotState X) (Y : TangleKom k (a + b)) :
    SpotState (X.stack Y) :=
  fun _ z => s _ (upperSummand z.1).2

/-- A crossing of the lower factor of a stack. -/
def SpotState.lower (X : TangleKom k (b + c)) {Y : TangleKom k (a + b)} (s : SpotState Y) :
    SpotState (X.stack Y) :=
  fun _ z => s _ (lowerSummand z.1).2

/-! ### Spots of words -/

/-- The smoothing of a crossing of a word: the degree in which the summand of the piece number `p`
stands. -/
def wordState (k : Type) [CommRing k] : ∀ (n : ℕ) (w : List PlanarPiece), ℕ →
    SpotState (wordComplex k n w)
  | _, [], _ => fun _ _ => false
  | n, q :: w, 0 => .lower (wordComplex k (q.after n) w) (Y := pieceComplex k n q)
      fun i _ => decide (i = 1)
  | n, q :: w, p + 1 => (wordState k (q.after n) w p).upper (pieceComplex k n q)

/-- The dot at the place `x` of the level `l` of a word, which lies below its piece number `l`. -/
def wordDot (k : Type) [CommRing k] : ∀ (n : ℕ) (w : List PlanarPiece), ℕ → ℕ →
    SpotDot (wordComplex k n w)
  | n, _, 0, x => if h : x < n then rimDot _ (Fin.castAdd _ ⟨x, h⟩) else noDot _
  | _, [], _ + 1, _ => noDot _
  | n, q :: w, l + 1, x => (wordDot k (q.after n) w l x).stack (noDot (pieceComplex k n q))

/-! ### Spots of towers -/

/-- A crossing of a complex with a shift. -/
def SpotState.shift {X : TangleKom k n} (s : SpotState X) (h q : ℤ) : SpotState (X.shift h q) :=
  fun i => s (i - h)

/-- Dotted cobordisms on a complex with a shift. -/
def SpotDot.shift {X : TangleKom k n} (A : SpotDot X) (h q : ℤ) : SpotDot (X.shift h q) :=
  fun i => A (i - h)

/-- The smoothing of the crossing number `p` of a stage. -/
def stageState (k : Type) [CommRing k] (n : ℕ) : ∀ (s : TowerStage), ℕ → SpotState (s.toKom k n)
  | ⟨_, _, []⟩, _ => fun _ _ => false
  | ⟨h, q, r :: w⟩, p => (wordState k n (r :: w) p).shift h q

/-- The dot at the place `x` of the level `l` of a stage. -/
def stageSpotDot (k : Type) [CommRing k] (n : ℕ) :
    ∀ (s : TowerStage), ℕ → ℕ → SpotDot (s.toKom k n)
  | ⟨_, _, []⟩, _, x => if h : x < n then rimDot _ (Fin.castAdd _ ⟨x, h⟩) else noDot _
  | ⟨h, q, r :: w⟩, l, x => (wordDot k n (r :: w) l x).shift h q

/-- The smoothing of a crossing of a tower, given by its stage and its number there. -/
def towerState (k : Type) [CommRing k] : ∀ (n : ℕ) (S : List TowerStage), ℕ → ℕ →
    SpotState (towerComplex k n S)
  | _, [], _, _ => fun _ _ => false
  | n, [s], _, p => stageState k n s p
  | n, s :: t :: S, 0, p =>
    .lower (towerComplex k (wordAfter n s.word) (t :: S)) (stageState k n s p)
  | n, s :: t :: S, j + 1, p => (towerState k (wordAfter n s.word) (t :: S) j p).upper (s.toKom k n)

/-- The dot at a point of a tower, given by its stage, its level there and its place. -/
def towerDot (k : Type) [CommRing k] : ∀ (n : ℕ) (S : List TowerStage), ℕ → ℕ → ℕ →
    SpotDot (towerComplex k n S)
  | n, [], _, _, x => if h : x < n then rimDot _ (Fin.castAdd _ ⟨x, h⟩) else noDot _
  | n, [s], _, l, x => stageSpotDot k n s l x
  | n, s :: t :: S, 0, l, x =>
    (noDot (towerComplex k (wordAfter n s.word) (t :: S))).stack (stageSpotDot k n s l x)
  | n, s :: t :: S, j + 1, l, x =>
    (towerDot k (wordAfter n s.word) (t :: S) j l x).stack (noDot (s.toKom k n))

/-- A crossing of a complex whose number of points on top is renamed. -/
def SpotState.castTop {b' : ℕ} (h : b = b') {X : TangleKom k (a + b)} (s : SpotState X) :
    SpotState (castTop h X) := by
  subst h
  exact s

/-- Dotted cobordisms on a complex whose number of points on top is renamed. -/
def SpotDot.castTop {b' : ℕ} (h : b = b') {X : TangleKom k (a + b)} (A : SpotDot X) :
    SpotDot (castTop h X) := by
  subst h
  exact A

end FoamCat

end

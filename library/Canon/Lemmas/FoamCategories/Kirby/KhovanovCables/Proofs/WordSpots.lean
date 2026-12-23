/-
Crossings and points of words that are cut in two.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.SpotSeam

/-!
# Crossings and points of words

The complex of a word is the stack of the complexes of its two parts, with their crossings and their
points.

## Main definitions

* `FoamCat.wordSpot`: the crossings and the points of a word.
* `FoamCat.wordSplit`: a word cut in two.

## Main results

* `FoamCat.keeps_wordSplit_upper`, `FoamCat.keeps_wordSplit_lower`: the spots of the two parts.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {n a b c : ℕ}

/-- The spot `m` pieces higher. -/
def WordSpot.up (m : ℕ) : WordSpot → WordSpot :=
  Sum.map (· + m) (Prod.map (· + m) id)

variable (k) in
/-- The crossings and the points of a word. -/
def wordSpot (n : ℕ) (w : List PlanarPiece) (x : WordSpot) : Spot (wordComplex k n w) :=
  x.map (wordState k n w) fun q => wordDot k n w q.1 q.2

theorem wordSpot_cons_up (n : ℕ) (q : PlanarPiece) (w : List PlanarPiece) : ∀ x : WordSpot,
    wordSpot k n (q :: w) (x.up 1) = (wordSpot k (q.after n) w x).upper (pieceComplex k n q)
  | .inl _ => rfl
  | .inr _ => rfl

/-- The dot at a place below a complex. -/
def bottomDot (X : TangleKom k (n + b)) (y : ℕ) : SpotDot X :=
  if h : y < n then rimDot X (Fin.castAdd b ⟨y, h⟩) else noDot X

theorem wordSpot_bottom (n : ℕ) (w : List PlanarPiece) (y : ℕ) :
    wordSpot k n w (.inr (0, y)) = .inr (bottomDot _ y) := by
  cases w <;> rfl

theorem lower_bottomDot (X : TangleKom k (b + c)) (Y : TangleKom k (a + b)) (y : ℕ) :
    Spot.lower X (.inr (bottomDot Y y)) = .inr (bottomDot (X.stack Y) y) := by
  refine congrArg Sum.inr ?_
  unfold bottomDot
  split_ifs with h
  · exact noDot_stack_rimDot X Y ⟨y, h⟩
  · exact noDot_stack X Y

theorem keeps_bottomDot {X : TangleKom k (n + b)} {b' : ℕ} {X' : TangleKom k (n + b')} (h : b' = b)
    (f : X.1 ⟶ (castTop h X').1) (y : ℕ) :
    Keeps f (.inr (bottomDot X y)) (Spot.castTop h (.inr (bottomDot X' y))) := by
  subst h
  change CarriesDot f (bottomDot X y) (bottomDot X' y)
  unfold bottomDot
  split_ifs with h
  · exact carriesDot_rimDot f _
  · exact carriesDot_noDot f

variable (k) in
/-- The complex of a word cut in two. -/
def wordSplit : ∀ (n : ℕ) (v w : List PlanarPiece)
    (h : wordAfter (wordAfter n v) w = wordAfter n (v ++ w)),
    (wordComplex k n (v ++ w)).1 ≅
      (castTop h ((wordComplex k (wordAfter n v) w).stack (wordComplex k n v))).1
  | _, [], _, _ => (stackUnitBelowIso _).symm
  | n, p :: v, w, h => stackOnIso h (pieceComplex k n p) (wordSplit (p.after n) v w h)
      (stackAssociator k ..)

theorem keeps_wordSplit_upper : ∀ (n : ℕ) (v w : List PlanarPiece)
    (h : wordAfter (wordAfter n v) w = wordAfter n (v ++ w)) (x : WordSpot),
    Keeps (wordSplit k n v w h).hom (wordSpot k n (v ++ w) (x.up v.length))
      (((wordSpot k (wordAfter n v) w x).upper (wordComplex k n v)).castTop h)
  | n, [], w, h, x => by
    have e : x.up 0 = x := by rcases x with _ | ⟨_, _⟩ <;> rfl
    refine (congrArg (Keeps _ _) (Spot.castTop_rfl _)).mpr ?_
    exact (congrArg (fun y => Keeps _ (wordSpot k n w y) _) e).mpr
      (Keeps.inv (keeps_stackUnitBelowIso _ _))
  | n, p :: v, w, h, x => by
    have e : x.up (p :: v).length = (x.up v.length).up 1 := by rcases x with _ | ⟨_, _⟩ <;> rfl
    rw [e]
    exact (congrArg (Keeps _ · _) (wordSpot_cons_up n p (v ++ w) _)).mpr
      (Keeps.stackOnIso_upper (keeps_wordSplit_upper (p.after n) v w h x)
        (keeps_stackAssociator_upper _))

/-- The spot lies in a word with `m` pieces. -/
def WordSpot.IsIn (m : ℕ) : WordSpot → Prop
  | .inl p => p < m
  | .inr (l, _) => l ≤ m

theorem wordSpot_cons_zero (n : ℕ) (q : PlanarPiece) (w : List PlanarPiece) :
    wordSpot k n (q :: w) (.inl 0) =
      .lower (wordComplex k (q.after n) w) (.inl fun i (_ : ((pieceComplex k n q).1.X i).ι) =>
        decide (i = 1)) :=
  rfl

theorem keeps_wordSplit_lower : ∀ (n : ℕ) (v w : List PlanarPiece)
    (h : wordAfter (wordAfter n v) w = wordAfter n (v ++ w)) {x : WordSpot} (_ : x.IsIn v.length),
    Keeps (wordSplit k n v w h).hom (wordSpot k n (v ++ w) x)
      ((Spot.lower (wordComplex k (wordAfter n v) w) (wordSpot k n v x)).castTop h)
  | n, v, w, h, .inr (0, y), _ => by
    rw [wordSpot_bottom, wordSpot_bottom, lower_bottomDot]
    exact keeps_bottomDot h _ y
  | n, [], w, h, .inl _, hx => absurd hx (Nat.not_lt_zero _)
  | n, [], w, h, .inr (_ + 1, _), hx => absurd hx (Nat.not_succ_le_zero _)
  | n, p :: v, w, h, .inl 0, _ =>
    (congrArg (Keeps _ · _) (wordSpot_cons_zero n p (v ++ w))).mpr
      (Keeps.stackOnIso_lower _ (keeps_stackAssociator_lower _))
  | n, p :: v, w, h, .inl (q + 1), hx =>
    (congrArg (Keeps _ · _) (wordSpot_cons_up n p (v ++ w) (.inl q))).mpr
      (Keeps.stackOnIso_upper (keeps_wordSplit_lower (p.after n) v w h (x := .inl q)
        (Nat.lt_of_succ_lt_succ hx)) (keeps_stackAssociator_middle _))
  | n, p :: v, w, h, .inr (l + 1, y), hx =>
    (congrArg (Keeps _ · _) (wordSpot_cons_up n p (v ++ w) (.inr (l, y)))).mpr
      (Keeps.stackOnIso_upper (keeps_wordSplit_lower (p.after n) v w h (x := .inr (l, y))
        (Nat.le_of_succ_le_succ hx)) (keeps_stackAssociator_middle _))

end FoamCat

end

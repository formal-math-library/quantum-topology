/-
Braids on marked bundles and single strands, and the cumulants of their values.
-/
import Canon.Lemmas.LMOV.Cable.Basic
import Canon.Lemmas.LMOV.Congruence.Basic
import Canon.Lemmas.LMOV.Cumulant.Basic

/-!
# Configurations

A configuration is a word on `k` positions whose positions are labelled by classes.  A marked
class is one component, drawn as a bundle of `n` strands with the decoration on one position; an
ordinary class is a union of components drawn as single strands.  Deleting classes means bundles
of size zero.  The value of a set of classes is the trace of its sublink, and the cumulant over
all classes is the quantity of the congruences at roots of unity.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB Braid

/-- The parameters of the values: the bundle size, the framing unit `v`, the circle `circle`, the
trace parameter, the weight of a position of a marked class and the decoration. -/
structure Setting (R : Type*) [CommRing R] where
  /-- The unit with `z = s - s⁻¹`. -/
  s : Rˣ
  /-- The unit of the framing. -/
  v : Rˣ
  /-- The size of a marked bundle. -/
  n : ℕ
  /-- The value of a circle. -/
  circle : R
  /-- The parameter of the Ocneanu trace. -/
  param : R
  /-- The weight of a position of a marked class beyond its first. -/
  weight : R
  /-- The decoration of a marked class. -/
  deco : Hk s n

/-- The relations between the parameters of a setting. -/
structure Setting.IsStandard {R : Type*} [CommRing R] (P : Setting R) : Prop where
  circle_mul : P.circle * skeinZ P.s = ((P.v⁻¹ : Rˣ) : R) - P.v
  param_mul : P.param * (1 - (P.v : R) ^ 2) = P.s * skeinZ P.s
  isUnit_one_sub : IsUnit (1 - (P.v : R) ^ 2)

/-- A braid word on `k` positions with labelled classes. -/
structure Config where
  /-- The number of positions. -/
  k : ℕ
  /-- The word. -/
  word : List (ℕ × Bool)
  /-- The class of the position above the word. -/
  lab : ℕ → ℕ
  /-- The marked classes. -/
  marked : ℕ → Bool

namespace Config

variable (C : Config)

/-- The classes that occur. -/
def classes : Finset ℕ := (Finset.range C.k).image C.lab

/-- The positions of a class. -/
def positions (c : ℕ) : Finset ℕ := (Finset.range C.k).filter fun p => C.lab p = c

/-- The word stays on the positions, the classes are unions of cycles, and a marked class is one
cycle. -/
structure IsValid : Prop where
  isWordOn : IsWordOn C.k C.word
  lab_perm : ∀ p < C.k, C.lab (wordPerm C.word p) = C.lab p
  sameCycle : ∀ p < C.k, ∀ q < C.k, C.lab p = C.lab q → C.marked (C.lab p) = true →
    (wordPerm C.word).SameCycle p q

/-- The marked classes that occur. -/
def markedClasses : Finset ℕ := C.classes.filter fun c => C.marked c = true

/-- The number of positions of marked classes. -/
def markedPositions : ℕ :=
  ((Finset.range C.k).filter fun p => C.marked (C.lab p) = true).card

/-- The size of the bundle at a position in the sublink of the classes `S`. -/
def sizes (n : ℕ) (S : Finset ℕ) (p : ℕ) : ℕ :=
  if p < C.k ∧ C.lab p ∈ S then (if C.marked (C.lab p) then n else 1) else 0

/-- The number of strands of the sublink. -/
def strands (n : ℕ) (S : Finset ℕ) : ℕ := ∑ p ∈ Finset.range C.k, C.sizes n S p

/-- The first position of each marked class. -/
def firstPositions : Finset ℕ :=
  (Finset.range C.k).filter fun p => C.marked (C.lab p) = true ∧ ∀ q < p, C.lab q ≠ C.lab p

/-- A configuration after smoothing: the letters `u` and `v` around a deleted letter, the class
of `b` renamed to `a`. -/
def merge (u v : List (ℕ × Bool)) (a b : ℕ) (m : Bool) : Config where
  k := C.k
  word := u ++ v
  lab p := if C.lab p = b then a else C.lab p
  marked c := if c = a then m else C.marked c

open Classical in
/-- A configuration after smoothing a self-crossing: the cycle of `j` gets the new class `c`. -/
def split (u v : List (ℕ × Bool)) (j c : ℕ) : Config where
  k := C.k
  word := u ++ v
  lab p := if (wordPerm (u ++ v)).SameCycle p j then c else C.lab p
  marked d := if d = c then C.marked (C.lab j) else C.marked d

/-- The same configuration read from the position between `u` and `v`. -/
def rotate (u v : List (ℕ × Bool)) : Config where
  k := C.k
  word := v ++ u
  lab := sizesAfter u C.lab
  marked := C.marked

/-- The number of positions into which a position is split when the marked classes of `T` become
ordinary. -/
def parts (n : ℕ) (T : Finset ℕ) (p : ℕ) : ℕ :=
  if p < C.k then (if C.marked (C.lab p) = true ∧ C.lab p ∈ T then n else 1) else 0

open Classical in
/-- The position of which a position after splitting is a part. -/
def group (n : ℕ) (T : Finset ℕ) (q : ℕ) : ℕ :=
  if h : ∃ p, q < offset (C.parts n T) (p + 1) then Nat.find h else C.k

/-- The configuration in which the classes of `T` form the one ordinary class `c`, drawn as
single strands: the letters `x`, and below them the word `w`, whose bundles are those of `C` below
the letters `sw`. -/
def ordinary (n : ℕ) (T : Finset ℕ) (c : ℕ) (x sw w : List (ℕ × Bool)) : Config where
  k := offset (C.parts n T) C.k
  word := x ++ expandWord w (sizesAfter sw (C.parts n T))
  lab q := if C.lab (C.group n T q) ∈ T then c else C.lab (C.group n T q)
  marked d := if d = c then false else C.marked d

variable {R : Type*} [CommRing R] (P : Setting R)

/-- The decorations on the positions `F` in the sublink. -/
def decoProd (N : ℕ) (S F : Finset ℕ) : Hk P.s N :=
  ((List.range C.k).map fun p => if p ∈ F ∧ C.lab p ∈ S then
    slot _ _ N (offset (C.sizes P.n S) p) P.deco else 1).prod

/-- The weight of the sublink. -/
def weightProd (S : Finset ℕ) : R :=
  ∏ c ∈ C.markedClasses.filter fun c => c ∈ S, P.weight ^ ((C.positions c).card - 1)

/-- The value of the sublink with the decorations on the positions `F`. -/
def valueAt (N : ℕ) (S F : Finset ℕ) : R :=
  C.weightProd P S * P.circle ^ C.strands P.n S *
    Induced.family P.param N (C.decoProd P N S F *
      (crossHom P.s N (wordBraid N C.word (C.sizes P.n S)) : Hk P.s N))

/-- The value of the sublink of the classes `S`. -/
def value (N : ℕ) (S : Finset ℕ) : R :=
  C.valueAt P N S C.firstPositions

/-- The cumulant over the classes `A`. -/
def khat (N : ℕ) (A : Finset ℕ) : R :=
  Cumulant.cumulant (C.value P N) A

end Config

/-- The element of a word on single strands. -/
def wordElt {R : Type*} [CommRing R] (s : Rˣ) (N : ℕ) (x : List (ℕ × Bool)) : Hk s N :=
  (crossHom s N (wordBraid N x fun _ => 1) : Hk s N)

/-- A combination of words on single strands, as an element. -/
def wordsElt {R : Type*} [CommRing R] (s : Rˣ) (N : ℕ) (L : List (R × List (ℕ × Bool))) :
    Hk s N :=
  (L.map fun rx => rx.1 • wordElt s N rx.2).sum

/-- The setting of single strands at the powers `s ^ n` and `v ^ n` in a field. -/
def Setting.levelOne {R K : Type*} [CommRing R] [Field K] (P : Setting R) (f : R →+* K) :
    Setting K :=
  let s' : Kˣ := Units.map (f : R →* K) P.s ^ P.n
  let v' : Kˣ := Units.map (f : R →* K) P.v ^ P.n
  { s := s'
    v := v'
    n := 1
    circle := (((v'⁻¹ : Kˣ) : K) - v') / skeinZ s'
    param := s' * skeinZ s' / (1 - (v' : K) ^ 2)
    weight := 1
    deco := skeinZ s' • 1 }

/-- A functional invariant under the elements on the two bundles, in the same places. -/
def IsBundleTrace {R : Type*} [CommRing R] {s : Rˣ} {n : ℕ} (τ : Hk s (n + n) →ₗ[R] R) : Prop :=
  ∀ (a b : Hk s n) (g : Hk s (n + n)), τ (onBundles s a b * g) = τ (g * onBundles s a b)

/-- A functional invariant under the elements on the two bundles, with the places exchanged. -/
def IsSwapTrace {R : Type*} [CommRing R] {s : Rˣ} {n : ℕ} (τ : Hk s (n + n) →ₗ[R] R) : Prop :=
  ∀ (a b : Hk s n) (g : Hk s (n + n)), τ (onBundles s a b * g) = τ (g * onBundles s b a)

/-- The local identities of a setting, with the errors `ys` (self-crossing), `ym` (mixed
crossing), `ya`, `ya'` (bundle and strand), `yf`, `yf'` (framing). -/
structure Setting.HasLocal {R : Type*} [CommRing R] (P : Setting R) (ys ym : Hk P.s (P.n + P.n))
    (ya ya' : Hk P.s (P.n + 1)) (yf yf' : Hk P.s P.n) : Prop where
  /-- The weight is a sign. -/
  weight_mul : P.weight * P.weight = 1
  /-- A self-crossing. -/
  selfCrossing : ∀ τ : Hk P.s (P.n + P.n) →ₗ[R] R, IsBundleTrace τ →
    P.weight * τ (onBundles P.s P.deco 1 *
        ((bundleCross P.s (P.n + P.n) P.n P.n : Hk P.s (P.n + P.n)) -
          ((bundleCross P.s (P.n + P.n) P.n P.n)⁻¹ : (Hk P.s (P.n + P.n))ˣ))) =
      τ (onBundles P.s P.deco P.deco) + skeinE P.s P.n ^ 2 * τ ys
  /-- A crossing of two marked classes. -/
  mixedCrossing : ∀ τ : Hk P.s (P.n + P.n) →ₗ[R] R, IsSwapTrace τ →
    P.weight * τ (onBundles P.s P.deco P.deco *
        ((bundleCross P.s (P.n + P.n) P.n P.n : Hk P.s (P.n + P.n)) -
          ((bundleCross P.s (P.n + P.n) P.n P.n)⁻¹ : (Hk P.s (P.n + P.n))ˣ))) =
      (P.n : R) * skeinE P.s P.n ^ 2 * τ (onBundles P.s P.deco 1) +
        skeinE P.s P.n ^ 4 * τ ym
  /-- A bundle with a strand on its right. -/
  arcRight : ∀ τ : Hk P.s (P.n + 1) →ₗ[R] R,
    (∀ (a : Hk P.s P.n) g, τ (slot _ _ (P.n + 1) 0 a * g) = τ (g * slot _ _ (P.n + 1) 1 a)) →
    τ (slot _ _ (P.n + 1) 0 P.deco *
        ((bundleCross P.s (P.n + 1) 1 P.n : Hk P.s (P.n + 1)) -
          ((bundleCross P.s (P.n + 1) P.n 1)⁻¹ : (Hk P.s (P.n + 1))ˣ))) =
      skeinE P.s P.n ^ 2 * τ ya
  /-- A bundle with a strand on its left. -/
  arcLeft : ∀ τ : Hk P.s (P.n + 1) →ₗ[R] R,
    (∀ (a : Hk P.s P.n) g, τ (slot _ _ (P.n + 1) 1 a * g) = τ (g * slot _ _ (P.n + 1) 0 a)) →
    τ (slot _ _ (P.n + 1) 1 P.deco *
        ((bundleCross P.s (P.n + 1) P.n 1 : Hk P.s (P.n + 1)) -
          ((bundleCross P.s (P.n + 1) 1 P.n)⁻¹ : (Hk P.s (P.n + 1))ˣ))) =
      skeinE P.s P.n ^ 2 * τ ya'
  /-- A positive kink. -/
  kink : ∀ τ : Hk P.s P.n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
    P.weight * τ ((bundleTwist P.s P.n : Hk P.s P.n) * P.deco) =
      τ P.deco + skeinE P.s P.n ^ 2 * τ yf
  /-- A negative kink. -/
  kink_inv : ∀ τ : Hk P.s P.n →ₗ[R] R, (∀ a b, τ (a * b) = τ (b * a)) →
    P.weight * τ (((bundleTwist P.s P.n)⁻¹ : (Hk P.s P.n)ˣ) * P.deco) =
      τ P.deco + skeinE P.s P.n ^ 2 * τ yf'
  /-- The decorated circle. -/
  unknot : P.circle ^ P.n * Induced.family P.param P.n P.deco =
    ((P.v⁻¹ ^ P.n : Rˣ) : R) - ((P.v ^ P.n : Rˣ) : R)

end LMOV.Configuration

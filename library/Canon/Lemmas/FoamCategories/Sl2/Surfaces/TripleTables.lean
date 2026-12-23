/-
The weights of the exchange of two rungs at neighbouring nodes, case by case.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.PairTables

/-!
# The exchange of rungs at neighbouring nodes

The surface of the exchange of two rungs at neighbouring nodes changes the pigments on three
uprights by two membranes: the pigment of the lower rung moves back, then that of the upper rung
moves. As for two uprights, the finitely many cases are checked.

* `FoamCat.Sl2.TripleState`: the pigments on three uprights at one height.
* `FoamCat.Sl2.TripleState.fits_exchange`: the pigments that move.
* `FoamCat.Sl2.TripleState.stepExp_exchange`: the weight.
-/

open GlFoam.Brick

namespace FoamCat.Sl2

/-- The pigments on three successive uprights: for each of the two pigments, on which of them it
is. -/
abbrev TripleState : Type := (Bool × Bool × Bool) × (Bool × Bool × Bool)

namespace TripleState

/-- The three uprights for one pigment. -/
def pigment (S : TripleState) (p : Bool) : Bool × Bool × Bool := if p then S.2 else S.1

/-- The two uprights on the left for `false`, on the right for `true`. -/
def pair (k : Bool) (o : Bool × Bool × Bool) : Bool × Bool := if k then o.2 else (o.1, o.2.1)

/-- The pigments on two of the uprights. -/
def pairState (k : Bool) (S : TripleState) : PairState := (pair k S.1, pair k S.2)

/-- The state with a pigment put on one of two of the uprights. -/
def put (S : TripleState) (k p d : Bool) : TripleState :=
  let o := fun t : Bool × Bool × Bool =>
    let x := PairState.only d
    if k then (t.1, x.1, x.2) else (x.1, x.2, t.2.2)
  if p then (S.1, o S.2) else (o S.1, S.2)

/-- The height of a pigment on the left of three uprights, between them, and on their right. -/
def height (o : Bool × Bool × Bool) : Fin 4 → ℤ :=
  ![0, o.1.toNat, o.1.toNat + o.2.1.toNat, o.1.toNat + o.2.1.toNat + o.2.2.toNat]

/-- The column of the brick between two of the uprights. -/
def column (k : Bool) : Fin 4 := if k then 2 else 1

/-- The heights of a pigment at the neighbours of a brick between two of three uprights, less that
on the left of all. -/
def ring (k : Bool) (U M D : Bool × Bool × Bool) : Fin 6 → ℤ :=
  ![height U (column k), height U (column k + 1), height M (column k + 1), height D (column k),
    height D (column k - 1), height M (column k - 1)]

/-- The exponents of the weight of a membrane that changes the state `M` to `M'`. -/
def stepExp (k : Bool) (c : ℤ) (U M M' D : TripleState) : ℤ × ℤ :=
  ringExp c (fun p => ring k (U.pigment p) (M.pigment p) (D.pigment p))
    (fun p => height (M.pigment p) (column k)) fun p => height (M'.pigment p) (column k)

/-- The height of a pigment on the left of the two uprights. -/
def offset (k : Bool) (S : TripleState) : ℤ := if k then S.2.1.toNat else 0

/-- The pigment `q` can be moved by `ε` between two of the uprights in the state `M`. -/
def Fits (k q : Bool) (ε : ℤ) (U M D : TripleState) : Prop :=
  RingFits (fun p => ring k (U.pigment p) (M.pigment p) (D.pigment p))
    fun p => height (M.pigment p) (column k) + if p = q then ε else 0

instance (k q : Bool) (ε : ℤ) (U M D : TripleState) : Decidable (Fits k q ε U M D) :=
  inferInstanceAs (Decidable (RingFits _ _))

/-- A rung in the direction `d` can start and end at the labels of the state. -/
def IsLabelled (k d : Bool) (R : TripleState) : Prop :=
  let n := fun r : Bool => if r then ((pair k R.1).2.toNat + (pair k R.2).2.toNat)
    else ((pair k R.1).1.toNat + (pair k R.2).1.toNat)
  1 ≤ n d ∧ n (!d) ≤ 1

instance (k d : Bool) (R : TripleState) : Decidable (IsLabelled k d R) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A pigment can move in a direction between two of the uprights. -/
def CanMove (k d p : Bool) (R : TripleState) : Prop := pair k (R.pigment p) = PairState.only (!d)

instance (k d p : Bool) (R : TripleState) : Decidable (CanMove k d p R) :=
  inferInstanceAs (Decidable (_ = _))

/-- The pigment of the lower rung moves back. -/
theorem eq_of_fits : ∀ (k d e p q q' : Bool) (R : TripleState), CanMove (!k) e q R →
    CanMove k d p (R.put (!k) q e) → IsLabelled k d R →
    Fits (!k) q' (dirSign (!e)) ((R.put (!k) q e).put k p d) (R.put (!k) q e) R → q' = q := by
  decide +kernel

/-- Then the pigment of the upper rung moves, if it can. -/
theorem fits_exchange : ∀ (k d e p q p' : Bool) (R : TripleState), CanMove (!k) e q R →
    CanMove k d p (R.put (!k) q e) → IsLabelled k d R →
    (Fits (!k) q (dirSign (!e)) ((R.put (!k) q e).put k p d) (R.put (!k) q e) R ∧
        Fits k p' (dirSign d) ((R.put (!k) q e).put k p d) R R ↔ p' = p ∧ CanMove k d p R) := by
  decide +kernel

/-- The weight of the exchange. -/
theorem stepExp_exchange : ∀ (c : Fin 2) (k d e p q : Bool) (R : TripleState),
    CanMove (!k) e q R → CanMove k d p (R.put (!k) q e) → CanMove k d p R →
    SameExp (stepExp (!k) c ((R.put (!k) q e).put k p d) (R.put (!k) q e) R R +
        stepExp k c ((R.put (!k) q e).put k p d) R (R.put k p d) R +
        (PairState.gaugeExp ((c + offset (!k) (R.put k p d)) % 2) e (pairState (!k) (R.put k p d)) +
          PairState.gaugeExp ((c + offset k R) % 2) d (pairState k R)))
      (PairState.gaugeExp ((c + offset k (R.put (!k) q e)) % 2) d
          (pairState k (R.put (!k) q e)) +
        PairState.gaugeExp ((c + offset (!k) R) % 2) e (pairState (!k) R) +
        if d = e ∧ k = d then acrossExp d q else 0) := by
  decide +kernel

end TripleState

end FoamCat.Sl2

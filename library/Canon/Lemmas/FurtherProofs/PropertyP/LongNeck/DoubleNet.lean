/-
The net of two copies of a half with middle parts between their ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet

/-!
# The double of a half

The ends `l` of two copies of a half `P` are joined to the two ends of middle parts `M l`.  If the
words in the necks pass a base point, then they are cut there, and the signs are products of signs
of the halves with the words next to them.  The same holds if a middle part is closed up by another
half.

## Main definitions

* `FurtherProofs.PropertyP.doubleJoint`, `FurtherProofs.PropertyP.doublePiece`: the double.
* `FurtherProofs.PropertyP.pairJoint`: a half with two ends which is closed up.
* `FurtherProofs.PropertyP.IsBlockSign`: the signs are products.
-/

open scoped Manifold
open Function

namespace FurtherProofs.PropertyP

variable {ϑ K L : Type}

/-- The ends of two halves with the ends `L` and of the middle parts between them. -/
def DoubleEnd (L : Type) : Bool ⊕ L → Type
  | .inl _ => L
  | .inr _ => Bool

instance [Fintype L] : ∀ r, Fintype (DoubleEnd L r)
  | .inl _ => inferInstanceAs (Fintype L)
  | .inr _ => inferInstanceAs (Fintype Bool)

/-- The neck `(l, b)` leads from the end `l` of the half `b` to the end `b` of the middle part
`l`. -/
def doubleJoint (L : Type) : (Σ r, DoubleEnd L r) ≃ (L × Bool) × ℤˣ where
  toFun
    | ⟨.inl b, l⟩ => ((l, b), 1)
    | ⟨.inr l, b⟩ => ((l, b), -1)
  invFun i := if i.2 = 1 then ⟨.inl i.1.2, i.1.1⟩ else ⟨.inr i.1.1, i.1.2⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by
    rintro ⟨⟨l, b⟩, s⟩
    rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

/-- The neck `b` leads from the end `b` of the half `false` to the end `b` of the half `true`. -/
def pairJoint : (Σ _ : Bool, Bool) ≃ Bool × ℤˣ where
  toFun x := (x.2, if x.1 then -1 else 1)
  invFun i := ⟨i.2 = -1, i.1⟩
  left_inv := by decide
  right_inv := by decide

variable {N : L → Type}

/-- Two copies of the half `P` and the middle parts `M l`. -/
def doublePiece (P : MixedPiece ϑ N K) (M : ∀ l, MixedPiece ϑ (fun _ : Bool => N l) K) :
    ∀ r, MixedPiece ϑ (fun e : DoubleEnd L r => N (doubleJoint L ⟨r, e⟩).1.1) K
  | .inl _ => P
  | .inr l => M l

variable [Fintype L] [∀ l, TopologicalSpace (N l)]
  [∀ l, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (N l)] {P : MixedPiece ϑ N K}
  {M M' : ∀ l, MixedPiece ϑ (fun _ : Bool => N l) K} {a : ∀ l, NetPiece ϑ (N l) ℤˣ K}

/-- The signs `S` on the double and `S' l` on the middle parts which are closed up are products, if
all words are cut at the critical point `k₀`. -/
structure IsBlockSign
    (S : (∀ r, (doublePiece P M r).solutions) → (∀ i : L × Bool, List (a i.1).solutions) → ℤ)
    (S' : ∀ l, (∀ b : Bool, (cond b (M l) (M' l)).solutions) →
      (Bool → List (a l).solutions) → ℤ) (k₀ : K) (κ : ℤˣ) (κ' : L → ℤˣ)
    (g : P.solutions → (∀ l, List (a l).solutions) → ℤˣ)
    (h : ∀ l, (M l).solutions → (Bool → List (a l).solutions) → ℤˣ)
    (h' : ∀ l, (M' l).solutions → (Bool → List (a l).solutions) → ℤˣ) : Prop where
  nil_eq (x x' : P.solutions) : P.point x = (fun _ => k₀) → P.point x' = (fun _ => k₀) →
    g x (fun _ => []) = g x' fun _ => []
  double_eq (y : ∀ r, (doublePiece P M r).solutions)
    (w : ∀ j : (L × Bool) × ℤˣ, List (a j.1.1).solutions) :
    (∀ r e, IsWalk (fun z => (a (doubleJoint L ⟨r, e⟩).1.1).point z 1)
      (fun z => (a (doubleJoint L ⟨r, e⟩).1.1).point z (-1))
      (if (doubleJoint L ⟨r, e⟩).2 = 1 then (doublePiece P M r).point (y r) e else k₀)
      (w (doubleJoint L ⟨r, e⟩))
      (if (doubleJoint L ⟨r, e⟩).2 = 1 then k₀ else (doublePiece P M r).point (y r) e)) →
    S y (fun i => w (i, 1) ++ w (i, -1)) =
      (κ * (g (y (.inl false)) (fun l => w ((l, false), 1)) *
        g (y (.inl true)) (fun l => w ((l, true), 1)) *
          ∏ l, h l (y (.inr l)) fun b => w ((l, b), -1)) : ℤˣ)
  pair_eq (l : L) (y : ∀ b : Bool, (cond b (M l) (M' l)).solutions)
    (w : Bool × ℤˣ → List (a l).solutions) :
    (∀ r e : Bool, IsWalk (fun z => (a l).point z 1) (fun z => (a l).point z (-1))
      (if r then k₀ else (cond r (M l) (M' l)).point (y r) e) (w (e, if r then -1 else 1))
      (if r then (cond r (M l) (M' l)).point (y r) e else k₀)) →
    S' l y (fun b => w (b, 1) ++ w (b, -1)) =
      (κ' l * (h' l (y false) (fun b => w (b, 1)) * h l (y true) fun b => w (b, -1)) : ℤˣ)

end FurtherProofs.PropertyP

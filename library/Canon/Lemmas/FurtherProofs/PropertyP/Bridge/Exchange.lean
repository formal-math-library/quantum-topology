/-
Necks around surfaces which are cut and joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSpace

/-!
# Necks which are joined crosswise

An open part of a twisted space is bounded by the middles of necks around surfaces.  Its ends there
are joined to new necks in any order, and so another twisted space is made.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.IsCut a b V`: the part `V` ends at the middles of necks.
* `FurtherProofs.PropertyP.SurfaceNeck.IsExchange a b c ι`: a twisted space which is made from a
  part of another one by means of new necks.
* `FurtherProofs.PropertyP.SurfaceNeck.IsHole n k h`: an odd torus in the middle of a neck is
  removed, and this matters only for a sign of the numbers `n`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace SurfaceNeck

variable (K : SurfaceNeck) {ν : Type}

/-- The part `V` of a piece ends at the middles of necks.  The inner halves of the necks `a i` and
the outer halves of the necks `b i` lie in `V`.  The other halves of these necks are such halves,
too, or lie outside. -/
structure IsCut {X : Piece (Fin 2 → ℤˣ) pairTwist} (a b : ν → K.piece → X) (V : Opens X) :
    Prop where
  isPart_left (i : ν) : Piece.IsPart (a i)
  isPart_right (i : ν) : Piece.IsPart (b i)
  left_mem (i : ν) {x : K.piece} : ‖K.plane x‖ < 1 → a i x ∈ V
  right_mem (i : ν) {x : K.piece} : 1 < ‖K.plane x‖ → b i x ∈ V
  notMem (i : ν) {x : K.piece} : ‖K.plane x‖ = 1 → a i x ∉ V ∧ b i x ∉ V
  left_or (i : ν) : (∃ j, b j = a i) ∨ ∀ x, 1 < ‖K.plane x‖ → a i x ∉ V
  right_or (i : ν) : (∃ j, a j = b i) ∨ ∀ x, ‖K.plane x‖ < 1 → b i x ∉ V
  mem_or {y : X} : y ∈ closure (V : Set X) →
    y ∈ V ∨ ∃ i x, ‖K.plane x‖ = 1 ∧ (a i x = y ∨ b i x = y)

/-- The twisted space `Y` is made from the part `V` of the twisted space `X` by means of the necks
`c i`: in `Y` the inner half of `a i` and the outer half of `b i` are the two halves of `c i`. -/
structure IsExchange {X Y : TwistedSpace} (a b : ν → K.piece → X.toPiece)
    (c : ν → K.piece → Y.toPiece) {V : Opens X.toPiece}
    {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} (ι : X.toPiece.restrict V hV → Y.toPiece) :
    Prop where
  isPart : Piece.IsPart ι
  carriesField : Piece.CarriesField ι (fun x : V => X.complexField x.1) Y.complexField
  isIn (i : ν) : K.IsIn Y (c i)
  disjoint {i j : ν} : i ≠ j → Disjoint (range (c i)) (range (c j))
  apply_left (i : ν) (x : K.piece) (h : a i x ∈ V) : ‖K.plane x‖ < 1 → ι ⟨a i x, h⟩ = c i x
  apply_right (i : ν) (x : K.piece) (h : b i x ∈ V) : 1 < ‖K.plane x‖ → ι ⟨b i x, h⟩ = c i x
  mem_or (y : Y.toPiece) : y ∈ range ι ∨ ∃ i x, ‖K.plane x‖ = 1 ∧ c i x = y
  notMem (i : ν) {x : K.piece} : ‖K.plane x‖ = 1 → c i x ∉ range ι
  exists_time : ∃ r, ∀ x : V, Y.time (ι x) = lateTime (X.time x.1 - r) ∧ (r < X.time x.1 →
    ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
      mfderiv (𝓡 4) (𝓡 4) ι x ((X.toPiece.restrict V hV).frame i x) =
        ∑ j, A i j • Y.toPiece.frame j (ι x))

/-- **An odd torus in the middle of the neck is removed**: an end is made in the neck, and this
changes only the sign of the numbers with insertions off the neck. -/
structure IsHole (n : Counting) {X Y : TwistedSpace} (k : K.piece → X.toPiece) {U : Opens X.toPiece}
    {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} (h : X.toPiece.restrict U hU → Y.toPiece) :
    Prop where
  isPart : Piece.IsPart h
  surjective : Function.Surjective h
  carriesField : Piece.CarriesField h (fun x : U => X.complexField x.1) Y.complexField
  mem_or (x : X.toPiece) : x ∈ U ∨ ∃ y, ‖K.plane y‖ = 1 ∧ k y = x
  exists_mem : ∃ y, ‖K.plane y‖ = 1 ∧ k y ∈ U
  exists_late (t : ℝ) : ∃ y, ∃ hy : k y ∈ U, t < Y.time (h ⟨k y, hy⟩)
  exists_sign : ∃ ε : ℤˣ, ∀ (l : List (Place (X.toPiece.restrict U hU))) l₁ l₂, IsSeparated l →
    (∀ p ∈ l₁, Disjoint p.zeros (range k)) →
    List.Forall₂ (Place.IsImage (X := X.toPiece.restrict U hU) (Subtype.val : U → X.toPiece)) l l₁ →
    List.Forall₂ (Place.IsImage h) l l₂ → n Y l₂ = ε * n X l₁

end SurfaceNeck

/-- **Odd tori in necks may be removed.** -/
def HasHoles (n : Counting) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃X : TwistedSpace⦄ ⦃k : K.piece → X.toPiece⦄, K.IsIn X k → X.IsConnected →
    ∃ (Y : TwistedSpace) (U : Opens X.toPiece) (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U)
      (h : X.toPiece.restrict U hU → Y.toPiece), Y.IsConnected ∧ K.IsHole n k h

/-- **The law for necks which are joined crosswise.**  If the largest rate `r` contributes to the
necks `k` and `k'` of `X`, then it contributes to a new neck of `Y` which consists of the inner half
of `k` and the outer half of `k'`.  If the other halves of `k` and `k'` lie in the part `V`, too,
they form a second neck of `Y`. -/
def HasExchange (n : Counting) (α : ℝ) (σ : ℤ → Finset ℂ) : Prop :=
  ∀ ⦃K : SurfaceNeck⦄ ⦃X Y : TwistedSpace⦄ ⦃k k' : K.piece → X.toPiece⦄ (hk : K.IsIn X k)
    (hk' : K.IsIn X k') ⦃ν : Type⦄ [Fintype ν] ⦃a b : ν → K.piece → X.toPiece⦄
    ⦃c : ν → K.piece → Y.toPiece⦄ ⦃V : Opens X.toPiece⦄
    ⦃hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V⦄ ⦃ι : X.toPiece.restrict V hV → Y.toPiece⦄ (i : ν)
    (hc : K.IsIn Y (c i)) ⦃l : List (Place X.toPiece)⦄ ⦃r : ℂ⦄,
    X.IsConnected → Y.IsConnected → Disjoint (range k) (range k') →
    a i = k → b i = k' → (∀ j ≠ i, a j = k' ∧ b j = k) → K.IsCut a b V →
    Piece.HasEnds (V := X.toPiece.restrict V hV) (fun x : V => X.time x.1) → K.IsExchange a b c ι →
    IsSeparated l → (∀ p ∈ l, Disjoint p.zeros (range k ∪ range k')) → 0 < K.complexity →
    r ∈ σ K.complexity → ‖r‖ = α * K.complexity / 2 →
    sequenceForm (fun i => sequenceForm (fun j =>
      n X (K.places hk.isPart i ++ (K.places hk'.isPart j ++ l)))
        (Lagrange.basis (σ K.complexity) id r)) (Lagrange.basis (σ K.complexity) id r) ≠ 0 →
    ∃ l' : List (Place Y.toPiece), IsSeparated l' ∧
      (∀ p ∈ l', ∀ y ∈ p.zeros, (∃ x : V, ι x = y ∧ ∃ p ∈ l, x.1 ∈ p.zeros) ∨
        ∃ j ≠ i, y ∈ range (c j)) ∧
      sequenceForm (fun m => n Y (K.places hc.isPart m ++ l'))
        (Lagrange.basis (σ K.complexity) id r) ≠ 0

end FurtherProofs.PropertyP

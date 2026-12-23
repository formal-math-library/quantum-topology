/-
Graded vector spaces with dots, and calculi of arcs with values in them.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.Basis.Defs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcCalculus

/-!
# Cohomology with dots

The cohomology of two submanifolds of the fibre over the points of a line is a graded vector space
with an operator of degree two for every point, its dot.  Half twists of both submanifolds and
snakes keep the cohomology and move the dots, and a crossing gives an exact triangle.

## Main definitions

* `SeidelSmith.DottedSpace`: graded vector spaces with dots.
* `SeidelSmith.DottedSpace.IsSame`: isomorphisms.
* `SeidelSmith.DottedSpace.HasCircles`: a basis of labellings of circles, on which the dots act by
  changing the label of a circle.
* `SeidelSmith.ArcCalculus.Dots`: cohomology with dots for the pairs of a calculus of arcs.
-/

namespace SeidelSmith

/-- A graded vector space with operators of degree two, the dots. -/
structure DottedSpace (F : Type) [Field F] where
  /-- The vector space. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [module : Module F carrier]
  /-- The homogeneous parts. -/
  part : ℤ → Submodule F carrier
  /-- The dots. -/
  dot : ℕ → Module.End F carrier
  isInternal : DirectSum.IsInternal part
  dot_mem : ∀ p {k x}, x ∈ part k → dot p x ∈ part (k + 2)

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F]

/-- The space with other dots: the dot `p` is a multiple of the old dot `g p`. -/
def relabel (V : DottedSpace F) (g : ℕ → ℕ) (ε : ℕ → F) : DottedSpace F where
  carrier := V.carrier
  part := V.part
  dot p := ε p • V.dot (g p)
  isInternal := V.isInternal
  dot_mem _ _ _ h := (V.part _).smul_mem _ (V.dot_mem _ h)

/-- The spaces are isomorphic, the degrees moved by `s`. -/
def IsSame (V W : DottedSpace F) (s : ℤ) : Prop :=
  ∃ e : V.carrier ≃ₗ[F] W.carrier, (∀ k, ∀ x ∈ V.part k, e x ∈ W.part (k + s)) ∧
    ∀ p x, e (V.dot p x) = W.dot p (e x)

/-- An exact triangle of spaces with dots; the first map has degree one. -/
def IsTriangle (U V W : DottedSpace F) : Prop :=
  ∃ (f : U.carrier →ₗ[F] V.carrier) (g : V.carrier →ₗ[F] W.carrier)
    (h : W.carrier →ₗ[F] U.carrier),
    (LinearMap.range f = LinearMap.ker g ∧ LinearMap.range g = LinearMap.ker h ∧
      LinearMap.range h = LinearMap.ker f) ∧
    (∀ k, (∀ x ∈ U.part k, f x ∈ V.part (k + 1)) ∧ (∀ x ∈ V.part k, g x ∈ W.part k) ∧
      ∀ x ∈ W.part k, h x ∈ U.part k) ∧
    ∀ p, (∀ x, f (U.dot p x) = V.dot p (f x)) ∧ (∀ x, g (V.dot p x) = W.dot p (g x)) ∧
      ∀ x, h (W.dot p x) = U.dot p (h x)

/-- The nonzero homogeneous elements have degrees of the parity of `s`. -/
def HasParity (V : DottedSpace F) (s : ℤ) : Prop := ∀ k, ∀ x ∈ V.part k, x ≠ 0 → Even (k + s)

/-- The space `V` of one more circle is an extension of the space `W` by itself.  The two points of
the new circle are the first ones, and its dot is `ε` times that of the next point on the quotient
and `-ε` times on the subspace. -/
def IsExtension (V W : DottedSpace F) (ε : F) : Prop :=
  ∃ (φ : W.carrier →ₗ[F] V.carrier) (ψ : V.carrier →ₗ[F] W.carrier),
    (Function.Injective φ ∧ Function.Surjective ψ ∧ LinearMap.range φ = LinearMap.ker ψ) ∧
    (∀ k, (∀ x ∈ W.part k, φ x ∈ V.part (k + 1)) ∧ ∀ x ∈ V.part k, ψ x ∈ W.part (k + 1)) ∧
    ((∀ x, V.dot 0 (φ x) = -ε • φ (W.dot 0 x)) ∧ ∀ x, ψ (V.dot 0 x) = ε • W.dot 0 (ψ x)) ∧
    ∀ p, (∀ x, V.dot (p + 2) (φ x) = φ (W.dot p x)) ∧ ∀ x, ψ (V.dot (p + 2) x) = W.dot p (ψ x)

/-- The space has a basis of labellings of circles, where `r p` is the circle of the point `p`.  A
circle labelled by `true` has degree one and every other circle has degree minus one.  The dot of a
point changes the label of its circle to `true`, up to a sign, and gives zero if it is `true`. -/
def HasCircles (V : DottedSpace F) {m : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (r : Fin m → C) : Prop :=
  ∃ z : Module.Basis (C → Bool) F V.carrier,
    (∀ l, z l ∈ V.part (∑ c, if l c then 1 else -1)) ∧ ∀ (p : Fin m) (l : C → Bool),
      V.dot p (z l) = if l (r p) then 0 else (-1 : F) ^ p.val • z (Function.update l (r p) true)

end DottedSpace

namespace ArcCalculus

/-- The place to which the point `p` of a line goes when the points `j`, `j + 1` and `j + 2 + 2 * l`
are made one. -/
def collapse (j l p : ℕ) : ℕ := if p < j then p else if p ≤ j + 1 then j + 2 * l else p - 2

/-- The sign of the dot `p` when the points `j`, `j + 1` and another one are made one. -/
def collapseSign (F : Type) [Field F] (j p : ℕ) : F := if p = j + 1 then -1 else 1

/-- The place to which the point `p` goes when the points `j` and `j + 1` go to the left end. -/
def moveOut (j p : ℕ) : ℕ := if p < j then p + 2 else if p ≤ j + 1 then p - j else p

variable {Obj V : Type*}

/-- Cohomology with dots for the pairs of a calculus of small arcs and half twists. -/
structure Dots (F : Type) [Field F] (S : ArcCalculus Obj V) where
  /-- The cohomology of a pair. -/
  value : Obj → Obj → DottedSpace F
  /-- The arc between two points. -/
  arc : Obj
  value_twist : ∀ {j b A B}, S.size A = S.size B → j + 2 ≤ 2 * S.size A →
    ((value (S.twist j b A) (S.twist j b B)).relabel (Equiv.swap j (j + 1)) 1).IsSame (value A B) 0
  value_cup_left : ∀ {i A B}, S.size A = S.size B → i < 2 * S.size A →
    (value (S.cup i A) (S.cup (i + 1) B)).IsSame
      ((value A B).relabel (collapse i 0) (collapseSign F i)) 0
  value_cup_right : ∀ {i A B}, S.size A = S.size B → i < 2 * S.size A →
    (value (S.cup (i + 1) A) (S.cup i B)).IsSame
      ((value A B).relabel (collapse i 0) (collapseSign F i)) 0
  value_turn : ∀ {i b A B}, 1 ≤ S.size A → S.size B = S.size A + 1 → i ≤ 2 * S.size A →
    (value (S.twist i b (S.cup i A)) B).IsSame (value (S.cup i A) B) (if b then -1 else 1)
  triangle : ∀ {i b A B}, 1 ≤ S.size A → S.size B = S.size A + 2 → i ≤ 2 * S.size A →
    DottedSpace.IsTriangle (value B (S.cup (if b then i + 1 else i) (S.cup i A)))
      (value B (S.cup (if b then i else i + 1) (S.cup i A)))
      (value B (S.twist (i + 2) b (S.cup (i + 1) (S.cup i A))))
  size_arc : S.size arc = 1
  cup_arc : S.cup 2 arc = S.cup 0 arc
  exists_basis : ∃ z : Module.Basis Bool F (value arc arc).carrier,
    z false ∈ (value arc arc).part (-1) ∧ z true ∈ (value arc arc).part 1 ∧
      (value arc arc).dot 0 (z false) = z true

namespace Dots

variable {S : ArcCalculus Obj V} {F : Type} [Field F] (D : S.Dots F)

/-- The cohomology of `c + 1` small circles. -/
def smallCircles (c : ℕ) : DottedSpace F :=
  D.value (S.arcs (List.replicate c 0) D.arc) (S.arcs (List.replicate c 0) D.arc)

end Dots

end ArcCalculus

end SeidelSmith

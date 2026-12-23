/-
The numberings of the vertices and covers of a stable map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.Shape

/-!
# Numbered stable maps

The vertices and the covers of a stable map can be numbered, and its automorphisms act on the
numberings.  A map that is put together from parts with numbers gets their numbers.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.Numbering`: the numberings.
* `GromovWitten.FixedMaps.HasNumbering`: the numbering of an assembled map.
-/

open GromovWitten.TorusKnotBrane MulAction
open scoped OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

namespace StableMap

variable {g n d : ℕ} (f : StableMap g n d) (a b e : ℕ)

/-- The numberings of the vertices over `0`, of those over `∞` and of the covers. -/
def Numbering : Type :=
  (Fin a ≃ f.Vertex ((0 : ℂ) : OnePoint ℂ)) × (Fin b ≃ f.Vertex ∞) × (Fin e ≃ f.Cover)

instance : MulAction f.automorphisms (f.Numbering a b e) where
  smul σ ν := (ν.1.trans (toPerm σ), ν.2.1.trans (toPerm σ), ν.2.2.trans (toPerm σ))
  one_smul ν := Prod.ext (Equiv.ext fun x => one_smul f.automorphisms (ν.1 x))
    (Prod.ext (Equiv.ext fun x => one_smul f.automorphisms (ν.2.1 x))
      (Equiv.ext fun x => one_smul f.automorphisms (ν.2.2 x)))
  mul_smul σ τ ν := Prod.ext (Equiv.ext fun x => mul_smul σ τ (ν.1 x))
    (Prod.ext (Equiv.ext fun x => mul_smul σ τ (ν.2.1 x))
      (Equiv.ext fun x => mul_smul σ τ (ν.2.2 x)))

variable {a b e}

/-- A point of the normalisation lies at a vertex over `q`. -/
def LiesAt {q : OnePoint ℂ} (x : f.curve.carrier) (V : f.Vertex q) : Prop :=
  ∃ h : f.toFun x = q, Quot.mk _ ⟨x, h⟩ = V

variable {f}

/-- The vertex with a number. -/
def Numbering.vertex (ν : f.Numbering a b e) : ∀ v : Fin a ⊕ Fin b, f.Vertex (endPoint v.isRight)
  | .inl k => ν.1 k
  | .inr k => ν.2.1 k

end StableMap

variable {g d h n a b e : ℕ}

/-- The stable map `f` is put together by the maps `i` and `j` from parts whose numbers are those of
the numbering `ν` of its vertices and covers. -/
structure HasNumbering {f : StableMap g (h + n) d} (ν : f.Numbering a b e)
    (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b) {N : Fin a ⊕ Fin b → ℕ}
    (C : ∀ v, StableNodalCurve (Γ.genus v) (N v)) (i : ∀ v, (C v).carrier → f.curve.carrier)
    (j : Fin e → OnePoint ℂ → f.curve.carrier) : Prop where
  cover : ∀ k z, ConnectedComponents.mk (j k z) = (ν.2.2 k).1
  ends : ∀ s, f.LiesAt (j s.1 (endPoint s.2)) (ν.vertex (slotVertex Γ m (.inl s)))
  curve : ∀ v, ¬ IsPoint Γ m v → ∀ x, f.LiesAt (i v x) (ν.vertex v)

end GromovWitten.FixedMaps

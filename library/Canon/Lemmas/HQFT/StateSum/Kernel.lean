/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.HQFT.StateSum.Homeomorphs
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# State sums on marked manifolds

`HQFT.StateSum.MatrixKernel` is what a state sum on marked X-manifolds provides: a finite set of
colours of every mark, a matrix of every X-cobordism between marked bases, and a matrix of every
X-homeomorphism between two marks, in the concrete case the value of a cylinder.  The latter
compose, so that the matrices of the identity from a mark to itself are idempotents; the
matrices of cobordisms commute with them.

The laws mention a matrix of an X-homeomorphism only between the marks in question; nothing is
asked about the choice of marks.
-/

open scoped Manifold ContDiff Kronecker
open Matrix

universe u v w s t

noncomputable section

namespace HQFT.StateSum

variable (X : Type v) [TopologicalSpace X] (x : X) (n : ℕ) (K : Type w) [Field K]

/-- The matrices of a state sum on marked X-manifolds, with the laws that make them a homotopy
quantum field theory. -/
structure MatrixKernel where
  /-- The marks of an X-manifold. -/
  Mark : XManifold.{u} X x n → Type s
  nonempty : ∀ M, Nonempty (Mark M)
  /-- The colours of a mark. -/
  Col : ∀ {M : XManifold.{u} X x n}, Mark M → Type t
  /-- The colours are finitely many. -/
  fintype : ∀ {M : XManifold.{u} X x n} (m : Mark M), Fintype (Col m)
  /-- The matrix of an X-homeomorphism from one mark to another. -/
  act : ∀ {M N : XManifold.{u} X x n}, M.XHomeomorph N → ∀ (m : Mark M) (m' : Mark N),
    Matrix (Col m') (Col m) K
  act_comp : ∀ {M N L : XManifold.{u} X x n} (f : M.XHomeomorph N) (g : N.XHomeomorph L)
    (h : M.XHomeomorph L), (∀ a, h.toDiffeomorph a = g.toDiffeomorph (f.toDiffeomorph a)) →
    ∀ (m : Mark M) (m' : Mark N) (m'' : Mark L), act h m m'' = act g m' m'' * act f m m'
  act_isotopic : ∀ {M N : XManifold.{u} X x n} (f g : M.XHomeomorph N), f.Isotopic g →
    act f = act g
  /-- The mark of a disjoint union made of marks of the pieces. -/
  union : ∀ {M N L : XManifold.{u} X x n}, M.DisjointUnion N L → Mark M → Mark N → Mark L
  /-- The colours of a union of marks are the pairs of colours. -/
  colUnion : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) (a : Mark M) (b : Mark N),
    Col (union D a b) ≃ Col a × Col b
  act_union : ∀ {M N L M' N' L' : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L'), (∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a)) →
    (∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b)) →
    ∀ (a : Mark M) (b : Mark N) (a' : Mark M') (b' : Mark N'),
      (act h (union D a b) (union D' a' b')).submatrix (colUnion D' a' b').symm
          (colUnion D a b).symm = act f a a' ⊗ₖ act g b b'
  act_swap : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L), (∀ b, D'.i b = D.j b) → (∀ a, D'.j a = D.i a) →
    ∀ (a : Mark M) (b : Mark N),
      act (XManifold.XHomeomorph.refl L) (union D a b) (union D' b a) =
        (act (XManifold.XHomeomorph.refl L) (union D a b) (union D a b)).submatrix
          (fun c => (colUnion D a b).symm (colUnion D' b a c).swap) id
  act_assoc : ∀ {M N P MN NP L : XManifold.{u} X x n} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L),
    (∀ a, D₂.i (D₁.i a) = E₂.i a) → (∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b)) →
    (∀ c, D₂.j c = E₂.j (E₁.j c)) → ∀ (a : Mark M) (b : Mark N) (c : Mark P),
      act (XManifold.XHomeomorph.refl L) (union D₂ (union D₁ a b) c)
          (union E₂ a (union E₁ b c)) =
        (act (XManifold.XHomeomorph.refl L) (union D₂ (union D₁ a b) c)
            (union D₂ (union D₁ a b) c)).submatrix
          (fun q => (colUnion D₂ (union D₁ a b) c).symm
            ((colUnion D₁ a b).symm ((colUnion E₂ a (union E₁ b c) q).1,
              (colUnion E₁ b c (colUnion E₂ a (union E₁ b c) q).2).1),
              (colUnion E₁ b c (colUnion E₂ a (union E₁ b c) q).2).2)) id
  act_union_empty : ∀ {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L), IsEmpty N.M →
    ∀ e : M.XHomeomorph L, (∀ a, e.toDiffeomorph a = D.i a) → ∀ (a : Mark M) (b : Mark N),
      act e a (union D a b) =
        (act (XManifold.XHomeomorph.refl M) a a).submatrix (fun c => (colUnion D a b c).1) id
  unique_col : ∀ {M : XManifold.{u} X x n}, IsEmpty M.M → ∀ m : Mark M, Nonempty (Unique (Col m))
  act_empty : ∀ {M : XManifold.{u} X x n}, IsEmpty M.M → ∀ (m m' : Mark M) i j,
    act (XManifold.XHomeomorph.refl M) m m' i j = 1
  /-- The matrix of an X-cobordism between marked bases. -/
  mat : ∀ (W : XCobordism.{u} X x n) (m₀ : Mark W.xBase₀) (m₁ : Mark W.xBase₁),
    Matrix (Col m₁) (Col m₀) K
  mat_natural : ∀ {W W' : XCobordism.{u} X x n} (F : W.XHomeomorph W') (a : Mark W.xBase₀)
    (b : Mark W.xBase₁) (a' : Mark W'.xBase₀) (b' : Mark W'.xBase₁),
    mat W' a' b' * act F.base₀ a a' = act F.base₁ b b' * mat W a b
  mat_union : ∀ {W₁ W₂ W : XCobordism.{u} X x n} (D : W₁.DisjointUnion W₂ W)
    (a₁ : Mark W₁.xBase₀) (b₁ : Mark W₁.xBase₁) (a₂ : Mark W₂.xBase₀) (b₂ : Mark W₂.xBase₁),
    (mat W (union D.base₀ a₁ a₂) (union D.base₁ b₁ b₂)).submatrix
        (colUnion D.base₁ b₁ b₂).symm (colUnion D.base₀ a₁ a₂).symm =
      mat W₁ a₁ b₁ ⊗ₖ mat W₂ a₂ b₂
  mat_gluing : ∀ {W₀ W₁ W : XCobordism.{u} X x n} (f : W₀.xBase₁.XHomeomorph W₁.xBase₀)
    (G : XCobordism.Gluing W₀ W₁ W f) (a : Mark W₀.xBase₀) (b : Mark W₀.xBase₁)
    (c : Mark W₁.xBase₀) (d : Mark W₁.xBase₁) (a' : Mark W.xBase₀) (d' : Mark W.xBase₁),
    mat W a' d' * act G.base₀ a a' = act G.base₁ d d' * (mat W₁ c d * (act f b c * mat W₀ a b))
  mat_cylinder : ∀ {M : XManifold.{u} X x n} {W : XCobordism.{u} X x n} (C : M.Cylinder W)
    (m : Mark M) (a : Mark W.xBase₀) (b : Mark W.xBase₁),
    mat W a b * act C.base₀ m a = act C.base₁ m b
  mat_homotopy : ∀ (W : XCobordism.{u} X x n) (g : C(W.W, X))
    (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
    (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x),
    W.charMap.HomotopicRel g ((𝓡∂ (n + 1)).boundary W.W) →
    ∀ (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
    (∀ m, e₀.toDiffeomorph m = m) → (∀ m, e₁.toDiffeomorph m = m) →
    ∀ (a : Mark W.xBase₀) (b : Mark W.xBase₁)
      (a' : Mark (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (b' : Mark (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁),
      mat (XCobordism.mk W.toCobordism g h₀ h₁) a' b' * act e₀ a a' = act e₁ b b' * mat W a b

variable {X x n K} in
/-- The colours of a mark are finitely many. -/
instance MatrixKernel.instFintypeCol (Z : MatrixKernel.{u, v, w, s, t} X x n K)
    {M : XManifold.{u} X x n} (m : Z.Mark M) : Fintype (Z.Col m) :=
  Z.fintype m

end HQFT.StateSum

end

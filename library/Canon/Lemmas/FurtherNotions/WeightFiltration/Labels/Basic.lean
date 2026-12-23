/-
Cycles of labelled simplices above a weight.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Cycles of labelled simplices

A class of weight at most `k` on a hypercovering can be told by the cycles on which it vanishes: the
combinations of singular simplices of the levels, each with nearby points as labels, in the degrees
that the weight `k` does not allow.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.IsCycleAbove H k N z`: the labelled simplices `z` are a
  cycle above the weight `k`.
* `FurtherNotions.CompactifiedHypercovering.VanishesAbove H k N a`: the cochain `a` vanishes on these
  cycles.
* `FurtherNotions.CompactifiedHypercovering.IsWeightLE H k c`: so does a cocycle of the class `c`, for
  some neighbourhoods.
-/

open AlgebraicTopology CategoryTheory Module Simplicial Topology

noncomputable section

namespace FurtherNotions

attribute [local instance] Grassmannian.classicalTopology

/-- The singular `q`-simplices of the space `S`, each with `b + 1` points of `S` as labels. -/
abbrev LabelledSimplex (S : Type) [TopologicalSpace S] (b q : ℕ) : Type :=
  (Fin (b + 1) → S) × (TopCat.toSSet.obj (TopCat.of S)) _⦋q⦌

/-- The alternating sum of the maps of formal combinations that the functions `f 0, f 1, …`
induce. -/
def alternatingSum {α β : Type} {n : ℕ} (f : Fin n → α → β) : (α →₀ ℤ) →ₗ[ℤ] β →₀ ℤ :=
  ∑ j : Fin n, (-1 : ℤ) ^ (j : ℕ) • Finsupp.lmapDomain ℤ ℤ (f j)

namespace CompactifiedHypercovering

variable {M : Type} [TopologicalSpace M] {X : ComplexVariety M} {i : ℕ}

/-- The combinations `z p b q` of labelled simplices of the levels of `H` are a **cycle above the
weight `k`** for the neighbourhoods `N` of the points of the levels.  Only those with
`p + b + q = i` and `q > k - i + p` are not zero; their simplices have no point over infinity and
lie in the neighbourhoods of their labels; and the boundaries of the simplices cancel with what
arises from leaving out labels and from the faces of the hypercovering. -/
def IsCycleAbove (H : CompactifiedHypercovering X (i + 1)) (k : ℕ)
    (N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points)
    (z : ∀ (p : Fin (i + 2)) (b q : ℕ), LabelledSimplex (H.levels.obj p).points b q →₀ ℤ) : Prop :=
  (∀ p b q, z p b q ≠ 0 → p + b + q = i ∧ k + p < i + q) ∧
  (∀ p b q, ∀ u ∈ (z p b q).support, ∀ t,
    H.toBase p (TopCat.toSSetObjEquiv _ _ u.2 t) ≠ OnePoint.infty ∧
      ∀ j, TopCat.toSSetObjEquiv _ _ u.2 t ∈ N p (u.1 j)) ∧
  ∀ (p : ℕ) (hp : p + 1 < i + 2) (b q : ℕ),
    alternatingSum (fun j => Prod.map id ((TopCat.toSSet.obj (TopCat.of _)).δ j))
        (z ⟨p, Nat.lt_of_succ_lt hp⟩ b (q + 1)) =
      alternatingSum (fun j : Fin (b + 2) => Prod.map (· ∘ j.succAbove) id)
        (z ⟨p, Nat.lt_of_succ_lt hp⟩ (b + 1) q) +
      (-1 : ℤ) ^ b • alternatingSum (fun j => Prod.map (H.levels.face p hp j ∘ ·)
        ((TopCat.toSSet.map (TopCat.ofHom ⟨_, H.levels.continuous_face p hp j⟩)).app (.op ⦋q⦌)))
        (z ⟨p + 1, hp⟩ b q)

/-- The cochain `a` vanishes on the image in `M` of every cycle above the weight `k`.  Only the part
of the cycle in level `0` with one label counts; `g` gives the images of its simplices, which have
no point over infinity. -/
def VanishesAbove (H : CompactifiedHypercovering X (i + 1)) (k : ℕ)
    (N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points) (a : singularCochain M ℚ i) :
    Prop :=
  ∀ z, H.IsCycleAbove k N z →
    ∀ g : LabelledSimplex (H.levels.obj 0).points 0 i → (TopCat.toSSet.obj (TopCat.of M)) _⦋i⦌,
      (∀ u ∈ (z 0 0 i).support, ∀ t, (TopCat.toSSetObjEquiv _ _ (g u) t : M) =
        H.toBase 0 (TopCat.toSSetObjEquiv _ _ u.2 t)) →
      Finsupp.linearCombination ℤ (a ∘ g) (z 0 0 i) = 0

/-- The class `c` has **weight at most `k`** on the hypercovering `H`: for some neighbourhoods of
the points of the levels, a cocycle of `c` vanishes on the cycles above the weight `k`. -/
def IsWeightLE (H : CompactifiedHypercovering X (i + 1)) (k : ℕ)
    (c : singularCohomologyB ℚ M ℚ i) : Prop :=
  ∃ (a : singularCocyclesB ℚ M ℚ i)
    (N : ∀ p, (H.levels.obj p).points → Set (H.levels.obj p).points),
    Submodule.Quotient.mk a = c ∧ (∀ p x, N p x ∈ 𝓝 x) ∧ H.VanishesAbove k N a.1

end CompactifiedHypercovering

end FurtherNotions

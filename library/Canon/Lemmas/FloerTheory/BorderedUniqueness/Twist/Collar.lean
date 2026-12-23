/-
A collar of the first annulus of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram

/-!
# Collars of the first annulus

The annulus `G 0` of a bordered diagram joins the loop of the vertical axis to that axis.  A collar
of it thickens it on both sides within the compression body, off the discs, so that the other
annulus meets it in one segment, the fibre through the base point, and so that on the boundary it
is the parametrisation near the axis.

## Main definitions

* `FloerTheory.BorderedUniqueness.AnnulusCollar`: the collars.
* `FloerTheory.BorderedUniqueness.HasCollaredDiagram`: parametrisations with a collared nice diagram.
-/

open Set Topology BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M]

/-- The boundary `bd` with the parametrisation `φ`, the pieces `C`, `U` and the cut `D`, `G`. -/
structure AnnulusCollar {g : ℕ} (bd : Set M) (φ : ℝ × ℝ → M) (C U : Set M)
    (D : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M)
    (c : ℝ) where
  /-- The thickened annulus. -/
  toFun : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 → M
  /-- It is embedded. -/
  isEmbedding : IsEmbedding toFun
  /-- The width is less than half a period. -/
  width : 0 < c ∧ 2 * c < 1
  /-- It lies in the compression body. -/
  subset : range toFun ⊆ C
  /-- Its inner side is on the surface. -/
  mem_U_iff : ∀ p, toFun p ∈ U ↔ (p.2.2 : ℝ) = 0
  /-- Its outer side is on the boundary. -/
  mem_bd_iff : ∀ p, toFun p ∈ bd ↔ (p.2.2 : ℝ) = 1
  /-- Its middle is the annulus. -/
  apply_zero : ∀ u r, toFun (u, ⟨0, by norm_num, by norm_num⟩, r) = G 0 (u, r)
  /-- On the boundary it is the parametrisation. -/
  apply_one : ∀ (x : Icc (-1 : ℝ) 1) (t : ℝ),
    toFun (Circle.exp (2 * Real.pi * t), x, 1) = φ (c * x, t)
  /-- Off its sides it is open in the compression body. -/
  exists_isOpen : ∃ O, IsOpen O ∧ O ∩ C = toFun '' {p | (p.2.1 : ℝ) ∈ Ioo (-1 : ℝ) 1}
  /-- It misses the discs. -/
  disjoint_disc : ∀ i, Disjoint (range toFun) (range (D i))
  /-- The second annulus meets it in the fibre through the base point. -/
  meet_one : ∀ u r p, G 1 (u, r) = toFun p ↔
    p.1 = 1 ∧ p.2.2 = r ∧ u = Circle.exp (2 * Real.pi * (c * p.2.1))

/-- Some nice diagram of the parametrised manifold, with a code, has a cut with a collar of its
first annulus. -/
def HasCollaredDiagram [T2Space M] (bd : Set M) (φ : ℝ × ℝ → M) : Prop :=
  ∃ (g : ℕ) (C U : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (low : Fin m → Fin g ⊕ Fin 2) (up : Fin m → Fin (g + 1)) (P : Finset (Fin m × ZMod 4)),
    IsBorderedDiagramOf bd φ g C U a b l ∧ IsNiceBorderedDiagram (C ∩ U) a b l ∧
      IsBorderedCode (C ∩ U) a b l p₀ edge low up P ∧
      IsPreconnected ((C ∩ U) \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) ∧
      (∃ N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
        (∀ x, N.idem x = generatorIdem low x.1) ∧ N.δ = typeDMatrix p₀ edge low up P) ∧
      ∃ (D : Fin g → Metric.closedBall (0 : ℂ) 1 → M) (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M)
        (c : ℝ),
        (∀ i (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = a i u) ∧
        (∀ s u, G s (u, 0) = l s u) ∧
        (∀ s (t : ℝ), G s (Circle.exp (2 * Real.pi * t), 1) = φ (axisPoint s t)) ∧
        Nonempty (AnnulusCollar bd φ C U D G c)

end FloerTheory.BorderedUniqueness

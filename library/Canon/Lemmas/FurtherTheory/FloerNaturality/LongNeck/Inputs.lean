/-
What the count of triangles with a long neck takes.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Chains
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRegular
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegular

/-!
# Triangles and strips to be joined by a long neck

A family `F` over the triangle with the path `J` at its top vertex can be followed by a family `S`
that joins `J` to a path `J'`.  When the two are regular for solutions of index zero, the triangles
of index zero of a long neck are near pairs of a triangle of `F` and a disc of `S`.

## Main definitions

* `FloerAnalysis.MultiAnalyticData.NeckInputs`: the regularity of `F` and `S`, on sets of
  generators and up to a bound for the multiplicities.
* `FloerAnalysis.MultiDiagram.neckPairs`: the pairs that splice to given classes.
-/

open Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open Continuation (IsPathJoining IsRegularMember discs)
open FurtherTheory.FloerNaturality (HasPositiveIndexOn)

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The strips of `S` join the path `J` of the triangles of `F` at the top vertex to `J'`.  Between
members of the sets `A`, `B`, `C` of generators the paths have no non-constant discs of index below
one; no disc of `S` and no triangle of `F` has negative index, those of index zero are regular, and
those with multiplicities at most `M` at the marked points are finitely many.  Of the triangles only
those with such multiplicities are restricted. -/
structure MultiAnalyticData.NeckInputs (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T₀ : ℝ)
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (T' : ℝ)
    (A : Set (D.Generator i j)) (B : Set (D.Generator j l)) (C : Set (D.Generator i l)) (M : ℕ) :
    Prop where
  /-- The path at the first vertex. -/
  path_fst : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jij
  /-- The path at the second vertex. -/
  path_snd : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jjl
  /-- The family over the triangle. -/
  family : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J T₀ F
  /-- Its ends start beyond the centre. -/
  one_le : 1 ≤ T₀
  /-- The family over the strip. -/
  joining : IsPathJoining S J J' T'
  /-- Its paths. -/
  path_strip : ∀ t, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (S t)
  /-- The discs at the first vertex. -/
  fst : HasPositiveIndexOn D Jij A
  /-- The discs at the second vertex. -/
  snd : HasPositiveIndexOn D Jjl B
  /-- The discs before the strip. -/
  bottom : HasPositiveIndexOn D J C
  /-- The discs after the strip. -/
  top : HasPositiveIndexOn D J' C
  /-- The discs of the family over the strip. -/
  strip : ∀ v ∈ C, ∀ v' ∈ C, ∀ φ : D.DiscClass v v',
    ∀ w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 v'.1 φ, ∀ μ,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ μ → 0 ≤ μ ∧ (μ = 0 →
        IsRegularMember p S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 v'.1 w)
  /-- The triangles. -/
  triangle : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p F (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
  /-- Finitely many discs of the family over the strip. -/
  finite_strip : ∀ v ∈ C, ∀ v' ∈ C, {w | ∃ φ : D.DiscClass v v',
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 ∧
    (∀ z ∈ Δ.marked, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) z φ k → k ≤ (M : ℤ)) ∧
    w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v.1 v'.1 φ}.Finite
  /-- Finitely many triangles. -/
  finite_triangle : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, {u | ∃ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
    u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ}.Finite

/-- The pairs of a triangle of `F` and a disc of `S` from its top vertex, both of index zero, that
splice to a class in `Λ`. -/
def MultiDiagram.neckPairs
    (F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (Λ : Set (D.TriClass x y v)) :
    Set (C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
  {q | ∃ (v' : D.Generator i l) (c : D.TriClass x y v') (φ : D.DiscClass v' v),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 ∧
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 ∧
    q.1 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c ∧
    q.2 ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 φ ∧
    spliceThird c φ ∈ Λ}

end FloerAnalysis

/-
Paths of families over the triangle that are regular in the classes of small multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.ChainMap
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.InnerRegularPath

/-!
# Regular homotopies up to a multiplicity

Two families over the triangle with the same paths at the vertices whose triangles of index at most
zero and multiplicity at most `b` at the basepoints are regular are joined by a smooth path of
families that is regular together with the time in the same classes.  The pairs of a time and a
triangle of index minus one, next to discs of index one at the vertices, are what its
one-dimensional spaces end at.

## Main definitions

* `FurtherProofs.FloerNaturality.MultiplicityLE`: the classes of multiplicity at most `b`.
* `FurtherProofs.FloerNaturality.IsRegularUpTo`: the regularity of one family.
* `FurtherProofs.FloerNaturality.IsRegularHomotopy`: the paths.
* `FurtherProofs.FloerNaturality.PathConfigurations`: a disc next to a triangle of a path.

## Main results

* `FurtherProofs.FloerNaturality.exists_isRegularHomotopy`: the existence of the paths.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Configurations

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (a b c : Fin d → Set S)
  (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
  (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The triangles of index minus one at the times of a path of families. -/
abbrev PathTriangles (x y v : SymmetricProductSpace S d) : Type _ :=
  Σ ψ : {ψ : TriangleClass (torus a) (torus b) (torus c) x y v // IsTriangleIndex a b c ψ (-1)},
    pathModuli H ψ.1

/-- The discs of index one next to a triangle of index minus one of a path of families, at each of
the three vertices. -/
abbrev PathConfigurations (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c)) : Type _ :=
  ((Σ x' : ↥(torus a ∩ torus b),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a b Jab
          (x : SymmetricProductSpace S d) x' ×
        PathTriangles a b c H (x' : SymmetricProductSpace S d) y v) ⊕
    (Σ y' : ↥(torus b ∩ torus c),
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk b c Jbc
          (y : SymmetricProductSpace S d) y' ×
        PathTriangles a b c H (x : SymmetricProductSpace S d) y' v)) ⊕
    (Σ v' : ↥(torus a ∩ torus c),
      PathTriangles a b c H (x : SymmetricProductSpace S d) y v' ×
        MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk a c Jac
          (v' : SymmetricProductSpace S d) v)

/-- The class that a configuration of a path splices to. -/
def pathGlue (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    PathConfigurations a b c Jab Jbc Jac H x y v →
      TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v :=
  Sum.elim (Sum.elim (fun t => spliceFirst t.2.1.1.1 t.2.2.1.1)
    fun t => spliceSecond t.2.1.1.1 t.2.2.1.1) fun t => spliceThird t.2.1.1.1 t.2.2.1.1

end Configurations

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

/-- The multiplicities of the class at the basepoints are at most `b`. -/
def MultiplicityLE (b : ℤ) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (ψ : D.TriClass x y v) : Prop :=
  ∀ m k, IsTriangleMultiplicity (D.w m) ψ k → k ≤ b

/-- The triangles of the family of index at most zero and multiplicity at most `b` at the
basepoints are regular. -/
def IsRegularUpTo (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j l : Fin N) (b : ℤ) (K : D.FamilyOn) : Prop :=
  ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (ψ : D.TriClass x y v)
    (μ : ℤ), IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    μ ≤ 0 → MultiplicityLE b ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ,
      IsRegularTriangle p K (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u

/-- A family with regular triangles is regular up to each multiplicity. -/
theorem isRegularUpTo_of_hasRegularTriangles {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : D.FamilyOn} (b : ℤ)
    (h : HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K) :
    IsRegularUpTo p i j l b K :=
  fun x y v ψ _ _ _ _ u hu => h x.1 y.1 v.1 ψ u hu

/-- A smooth path of families over the triangle, with fixed paths at the vertices, from `K` to
`K'`, that is regular together with the time in the classes of index at most zero and multiplicity
at most `b` at the basepoints. -/
structure IsRegularHomotopy (Δ : MultiAnalyticData D) (p : ℝ≥0∞) [Fact (1 ≤ p)] (i j l : Fin N)
    (Jab Jbc Jac : D.PathOn) (b : ℤ) (T : ℝ) (K K' : D.FamilyOn)
    (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :
    Prop where
  /-- The members are families with the given paths at the vertices. -/
  isTriangleFamily : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (H τ)
  /-- The path is smooth in the time and the point together. -/
  contDiffOn : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))
  /-- The path is continuous in the space of families. -/
  continuous : Continuous H
  /-- Up to time zero the path is the first family. -/
  eq_start : ∀ τ ≤ 0, EqOn (H τ) K (ball 0 1)
  /-- From time one on the path is the second family. -/
  eq_end : ∀ τ, 1 ≤ τ → EqOn (H τ) K' (ball 0 1)
  /-- In the classes of the bounds the equation with the time has derivative onto. -/
  surjective : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ : D.TriClass x y v) (μ : ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → μ ≤ 0 →
    MultiplicityLE b ψ → ∀ a : pathModuli H ψ, ∀ Φ Ψ V₀ W₀ ρ R,
      IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
      ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
          (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ))

variable (Δ : MultiAnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **Two families that are regular up to a multiplicity are joined by a regular homotopy.** -/
theorem exists_isRegularHomotopy (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T p)
    {K K' : D.FamilyOn} {T₀ T₁ : ℝ} (hT₀ : 1 ≤ T₀)
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₀ K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T₁ K') {b : ℤ}
    (hreg : IsRegularUpTo p i j l b K) (hreg' : IsRegularUpTo p i j l b K') :
    ∃ (T : ℝ) (H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)), 1 ≤ T ∧
      IsRegularHomotopy Δ p i j l Jab Jbc Jac b T K K' H := by
  obtain ⟨T, H, hT, hH, hHs, hHc, hH₀, hH₁, hsurj⟩ :=
    exists_path_regular_inside Δ hij hjl hil hab hbc hac hp hp' hfred hT₀ hK hK'
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := ball_subset_puncturedTriangle
  refine ⟨T, H, hT, hH, hHs, hHc, fun τ hτ => (hH₀ τ hτ).mono hball,
    fun τ hτ => (hH₁ τ hτ).mono hball,
    fun x y v ψ μ hμ hμ0 hb a Φ Ψ V₀ W₀ ρ R hc ξ hξ => hsurj x y v ψ a ?_ Φ Ψ V₀ W₀ ρ R hc ξ hξ⟩
  rcases le_or_gt a.1.1 0 with h0 | h0
  · refine Or.inr ((hreg x y v ψ μ hμ hμ0 hb _ ?_).congr_family (hH₀ _ h0).symm)
    exact (triangleModuli_congr ((hH₀ _ h0).mono hball) ψ).subset a.2
  rcases le_or_gt 1 a.1.1 with h1 | h1
  · refine Or.inr ((hreg' x y v ψ μ hμ hμ0 hb _ ?_).congr_family (hH₁ _ h1).symm)
    exact (triangleModuli_congr ((hH₁ _ h1).mono hball) ψ).subset a.2
  exact Or.inl ⟨h0, h1⟩

end FurtherProofs.FloerNaturality

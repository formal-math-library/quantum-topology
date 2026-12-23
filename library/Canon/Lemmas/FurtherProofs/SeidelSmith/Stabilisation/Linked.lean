import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Grading
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.MoserPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Motions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Traces

/-!
# Graded submanifolds over homotopy classes of paths

A homotopy class of paths of configurations leads from graded exact Lagrangian submanifolds of one
fibre to such submanifolds of another, through exact Lagrangian submanifolds of the fibres between
or, more flexibly, through submanifolds that are exact for potentials.

## Main definitions

* `SeidelSmith.JoinedAlong`: graded exact Lagrangian submanifolds joined over a class of paths.
* `SeidelSmith.LinkedAlong`: the same through submanifolds that are exact for potentials.
* `SeidelSmith.IsExactFor`, `SeidelSmith.IsTamedFor`: submanifolds and structures for a potential.
* `SeidelSmith.HasAngleDegree`: the degree of a pair of planes in a basis that need not be
  orthonormal.
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov HeegaardFloer
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- A path of submanifolds that are exact for potentials, with a grading `θ`. -/
structure IsGradedPotentialPath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
    (η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ) (F : ℝ → Set E) (Φ : ℝ → E → ℝ) (L : Set E) (f : ℝ → E → E)
    (θ : E → ℝ → ℝ) : Prop extends IsPotentialPath d F Φ L f where
  continuousOn : ContinuousOn (uncurry θ) (L ×ˢ Icc 0 1)
  hasSquaredPhase : ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1,
    HasSquaredPhase (η (f r y)) (tangent (f r '' L) (f r y))
      (Circle.exp (2 * Real.pi * θ y r))

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ}

/-- A graded exact Lagrangian submanifold `L` of the fibre over `x` is joined to `L'` over some path
of configurations in the class of `p`. -/
def JoinedAlong (p : Path x y) (L : Set (Slice m)) (a : Slice m → ℝ) (L' : Set (Slice m))
    (a' : Slice m → ℝ) : Prop :=
  ∃ (c : ℝ → Fin (2 * m) → ℂ) (q : Path x y), ContDiff ℝ ∞ c ∧ HasTrace c q ∧ q.Homotopic p ∧
    AreJoined (fibreVolume m) (fun r => fibre m (c r)) L a L' a'

/-- A graded submanifold `K` of the fibre over `x` is linked to `K'` over some path of configurations
in the class of `p`, through submanifolds that are exact for potentials. -/
def LinkedAlong (p : Path x y) (K : Set (Slice m)) (a : Slice m → ℝ) (K' : Set (Slice m))
    (a' : Slice m → ℝ) : Prop :=
  ∃ (c : ℝ → Fin (2 * m) → ℂ) (q : Path x y) (Φ : ℝ → Slice m → ℝ) (f : ℝ → Slice m → Slice m)
    (θ : Slice m → ℝ → ℝ), ContDiff ℝ ∞ c ∧ HasTrace c q ∧ q.Homotopic p ∧
    IsPotentialFamily (fibreEquation m) c (Icc 0 1) 1 Φ ∧
    IsGradedPotentialPath (fibreVolume m) (fun r => fibre m (c r)) Φ K f θ ∧
    (∀ y ∈ K, θ y 0 = a y) ∧ f 1 '' K = K' ∧ ∀ y ∈ K, a' (f 1 y) = θ y 1

/-- The submanifold `K` is exact for the potential `Ψ`. -/
def IsExactFor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Ψ : E → ℝ) (K : Set E) :
    Prop :=
  ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ K, ∀ v ∈ tangent K y, potentialForm Ψ y v = fderiv ℝ k y v

/-- The Kähler form of the potential `Ψ`. -/
def kahlerFormOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (Ψ : E → ℝ) (y v w : E) : ℝ :=
  fderiv ℝ (fderiv ℝ Ψ) y w (Complex.I • v) - fderiv ℝ (fderiv ℝ Ψ) y v (Complex.I • w)

/-- The path `J` of structures is tamed by the Kähler form of `Ψ` and is the complex structure off
`C`. -/
structure IsTamedFor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (ι : X → E)
    (Ψ : E → ℝ) (C : Set X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : Prop where
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : X) (v : Fin d → ℂ), v ≠ 0 →
    0 < kahlerFormOf Ψ (ι p) (differentialAt (d := d) ι p v) (differentialAt (d := d) ι p (J s p v))
  eq_complexStructure : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ C, J s p = complexStructure X p

/-- The degree `k` of a transverse pair of planes in the tangent space of `Y` at `y`, with the lifts
`a₀`, `a₁` of their squared phases.  This is the Maslov degree, but for the basis, which need not be
orthonormal. -/
def HasAngleDegree {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (Y : Set E) (y : E)
    (Λ₀ : Submodule ℝ E) (a₀ : ℝ) (Λ₁ : Submodule ℝ E) (a₁ : ℝ) (k : ℤ) : Prop :=
  ∃ (d : ℕ) (e : Fin d → E) (α : Fin d → ℝ), LinearIndependent ℂ e ∧
    (Submodule.span ℂ (range e)).restrictScalars ℝ = tangent Y y ∧
    (∀ j, α j ∈ Ioo (0 : ℝ) 1) ∧ Λ₀ = Submodule.span ℝ (range e) ∧
    Λ₁ = Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * α j) : ℂ) • e j) ∧
    (k : ℝ) = a₁ - a₀ + d - ∑ j, α j

end SeidelSmith

/-
Matched systems of orientations of pointed diagrams placed in a manifold.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.Flavours.SignedPairCounts
import Canon.Lemmas.FloerAnalysis.ISO.Chain
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.HeegaardFloer.OrientationClass

/-!
# Matched systems of pointed diagrams

Diagrams of one manifold with other complex structures or other data are compared through pointed
diagrams placed in the manifold, with systems of orientations for all paths tamed for the two
tori, of which those for any data are restrictions.  Two placed diagrams with sets of generators
are matched when one map of systems keeps the differences, as homomorphisms on the first
cohomology of the manifold, and gives isomorphic homology over the integers at generic paths of
any data (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, p.40 and Theorem 7.1).

## Main definitions

* `HeegaardFloer.TamedOrientations D`: systems for all tamed paths.
* `HeegaardFloer.tamedCount õ J S`: the signed counts of every multiplicity on a set.
* `HeegaardFloer.PlacedSet Y`: a pointed diagram in a manifold with a set of generators.
* `HeegaardFloer.HasTamedDifference P õ õ' δ`: the difference of two systems.
* `HeegaardFloer.SignedMatched f P Q`: the relation.

## Main results

* `HeegaardFloer.SignedMatched.trans`: composition.
-/

open scoped Manifold ContDiff Polynomial
open Set FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace HeegaardFloer

/-- The coherent systems of orientations of a pointed diagram for all tamed paths. -/
abbrev TamedOrientations (D : PointedDiagram) : Type :=
  CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      FloerAnalysis.Orientation.IsTamedPath (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) J}
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper))

/-- The signed number of orbits of index one of each multiplicity at a basepoint, between the
generators of a set. -/
def tamedCount {D : PointedDiagram} (õ : TamedOrientations D) (m : Fin D.k)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) : S → S → ℤ → ℤ :=
  fun a b => DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
    (fun x y (t : Disc D.lower D.upper J x y) => õ.diskSign (x := x) (y := y) J t.1.1 t.2.1)
    (D.w m) a.1 b.1

/-- A pointed diagram with its two sides and its map in a space, and a set of generators. -/
structure PlacedSet (Y : Type) : Type 1 where
  /-- The diagram. -/
  diagram : PointedDiagram
  /-- The body of the lower circles. -/
  lowerBody : Set Y
  /-- The body of the upper circles. -/
  upperBody : Set Y
  /-- The map of the surface. -/
  map : diagram.Surface → Y
  /-- The generators. -/
  gens : Set diagram.Generator

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]

/-- The homomorphism `δ` is the difference of two systems for tamed paths on a placed set: over
each class from a generator of the set to itself that misses the basepoints, any class in genus
one, whose domain closed by discs is dual to `θ`, their ratio is `δ θ`. -/
def HasTamedDifference (P : PlacedSet Y) (õ õ' : TamedOrientations P.diagram)
    (δ : C(Y, Circle) →* ℤˣ) : Prop :=
  ∀ x ∈ P.gens, ∀ (φ : Cls P.diagram.lower P.diagram.upper x x) (T : Y → ℤ) (θ : C(Y, Circle)),
    ((∀ m, IsClassMultiplicity (range ∘ P.diagram.lower) (range ∘ P.diagram.upper)
        (P.diagram.w m) φ 0) ∨ P.diagram.genus = 1) →
    (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper),
      IsClassMultiplicity (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) p φ (T (P.map p))) →
    HasChernPairing.IsDual P.lowerBody P.upperBody (fun i => P.map ∘ P.diagram.lower i)
      (fun i => P.map ∘ P.diagram.upper i) T (fun y => (θ y : ℂ)) →
    FloerAnalysis.Orientation.HasSignRatio õ õ' φ (δ θ)

/-- Two placed sets are matched: one map of systems keeps the differences where both have
generators and gives isomorphic homology over the integers at generic paths of any data. -/
def SignedMatched (f : Flavour) (P Q : PlacedSet Y) : Prop :=
  ∃ μ : TamedOrientations P.diagram → TamedOrientations Q.diagram,
    (P.gens.Nonempty → Q.gens.Nonempty → ∀ õ õ' δ, HasTamedDifference P õ õ' δ →
      HasTamedDifference Q (μ õ) (μ õ') δ) ∧
    ∀ (A : AnalyticData P.diagram) (A' : AnalyticData Q.diagram), ∃ Good Good',
      A.HoldsForGenericPath Good ∧ A'.HoldsForGenericPath Good' ∧
      ∀ J J', Good J → Good' J' → ∀ (m : Fin P.diagram.k) (m' : Fin Q.diagram.k) õ,
        Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels ≃ₗ[ℤ[X]]
          levelHomology (tamedCount (μ õ) m' J' Q.gens) f.levels)

variable {f : Flavour} {P Q R : PlacedSet Y}

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **Matchings compose**, where the middle set has generators as soon as the outer ones do. -/
theorem SignedMatched.trans (h : SignedMatched f P Q) (h' : SignedMatched f Q R)
    (hk : 0 < Q.diagram.k) (hne : P.gens.Nonempty → R.gens.Nonempty → Q.gens.Nonempty) :
    SignedMatched f P R := by
  obtain ⟨μ, hμ, hiso⟩ := h
  obtain ⟨ν, hν, hiso'⟩ := h'
  refine ⟨ν ∘ μ, fun hP hR õ õ' δ hd => hν (hne hP hR) hR _ _ δ (hμ hP (hne hP hR) õ õ' δ hd),
    fun A A'' => ?_⟩
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.diagram
  obtain ⟨G₀, G₁, hG₀, hG₁, e₁⟩ := hiso A A'
  obtain ⟨G₁', G₂, hG₁', hG₂, e₂⟩ := hiso' A' A''
  obtain ⟨K, hK, hK'⟩ :=
    A'.toNearlySymmetricData.exists_of_holdsForGenericPath hG₁ hG₁'
  exact ⟨G₀, G₂, hG₀, hG₂, fun J J' hJ hJ' m m' õ =>
    ⟨(e₁ J K hJ hK m ⟨0, hk⟩ õ).some.trans (e₂ K J' hK' hJ' ⟨0, hk⟩ m' (μ õ)).some⟩⟩

/-- The pointed diagram of a diagram with analytic data, placed, with a set of generators. -/
abbrev placedSet {o : Manifold.Orientation (𝓡 3) Y} (X : AnalyticDiagram o)
    (hd : 0 < X.genus + 1 - 1) (G : Set X.Generator) : PlacedSet Y where
  diagram := FloerAnalysis.AnalyticBridge.pointed X hd
  lowerBody := X.lowerBody
  upperBody := X.upperBody
  map := X.inclusion
  gens := G

end HeegaardFloer

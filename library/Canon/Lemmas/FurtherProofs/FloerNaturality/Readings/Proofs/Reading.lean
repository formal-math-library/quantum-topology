/-
Vertices on one embedded surface, read on the surface of one diagram.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.MoveInputsOfTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.PathFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.UnitalFamilies

/-!
# Reading vertices on one surface

The diagrams of all vertices on one embedded surface can be read on the surface of one of them: the
circles of a vertex are families of circles there, its complex structure makes the surface a marked
one, and its path is a path over the marked surface.  The generators of the vertex are the same
tuples of points of the embedded surface.

## Main definitions

* `FurtherProofs.FloerNaturality.IsPair`: two families that can be the circles of a diagram.
* `FurtherProofs.FloerNaturality.AreFamilies.generators`: the generators of two of some families.
* `FurtherProofs.FloerNaturality.IsReading`: the readings of a vertex.
* `FurtherProofs.FloerNaturality.readingMap`: the map of chains of a reading.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} (s : X.SpinClass)
  {B : AnalyticDiagram X.orientation} {hd : 0 < B.genus + 1 - 1}
  {a b : Fin (B.genus + 1 - 1) → Circle → B.Surface}

/-- Two families of circles on the surface of `B` that can be the circles of a diagram. -/
structure IsPair (hd : 0 < B.genus + 1 - 1) (a b : Fin (B.genus + 1 - 1) → Circle → B.Surface) :
    Prop where
  /-- The lower circles. -/
  lower : IsDiagramFamily (AnalyticBridge.pointed B hd) a
  /-- The upper circles. -/
  upper : IsDiagramFamily (AnalyticBridge.pointed B hd) b
  /-- They cross. -/
  crosses : CurveFamily.Crosses a b

/-- The diagram of the two families. -/
abbrev IsPair.diagram (h : IsPair hd a b) : PointedDiagram := withCircles h.lower h.upper h.crosses

/-- The unordered tuples of points of the surface of `B` with the `Spin^c` structure `s`, for two
families of circles. -/
def spinTuples (B : AnalyticDiagram X.orientation)
    (a b : Fin (B.genus + 1 - 1) → Circle → B.Surface) : Set B.SymProduct :=
  {x | ∃ p : Fin (B.genus + 1 - 1) → B.Surface, SymmetricProductSpace.mk p = x ∧
    IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.inclusion ∘ a i)
      (fun i => B.inclusion ∘ b i) (B.inclusion B.basepoint) (B.inclusion ∘ p) s}

/-- The generators of the two families with the `Spin^c` structure `s`. -/
abbrev IsPair.generators (h : IsPair hd a b) : Set h.diagram.Generator :=
  {x | x.1 ∈ spinTuples s B a b}

/-- The generators with the `Spin^c` structure `s` of each two of some families. -/
abbrev AreFamilies.generators {N : ℕ} {c : Fin N → Fin (B.genus + 1 - 1) → Circle → B.Surface}
    (hc : AreFamilies (AnalyticBridge.pointed B hd) c) (i j : Fin N) :
    Set (hc.multi.Generator i j) :=
  {x | x.1 ∈ spinTuples s B (c i) (c j)}

variable (h : IsPair hd a b) (n : FloerVertex X f s)

/-- The path `r` over the marked surface `Z` *reads* the vertex `n`: by the biholomorphism `k` of
the surfaces, which is the identity of the embedded surface, it is the path of `n`, and the families
`a` and `b` are the circles of `n`. -/
structure IsReading (Z : MarkedSurface B.Surface) (r : PathDatum (h.generators s) Z)
    (k : Z.Carrier ≃ₜ n.diagram.Surface) : Prop where
  /-- The map of the surfaces is holomorphic in both directions. -/
  holomorphic : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k.symm
  /-- The splitting is the same. -/
  bodies : n.diagram.lowerBody = B.lowerBody ∧ n.diagram.upperBody = B.upperBody
  /-- The map is the identity of the embedded surface. -/
  inclusion : n.diagram.inclusion ∘ k ∘ Z.map = B.inclusion
  /-- The basepoint is the same. -/
  basepoint : k (Z.map B.basepoint) = n.diagram.basepoint
  /-- The lower circles. -/
  lower : (range fun i => range (k ∘ Z.map ∘ a i)) = range (range ∘ n.diagram.lower)
  /-- The upper circles. -/
  upper : (range fun i => range (k ∘ Z.map ∘ b i)) = range (range ∘ n.diagram.upper)
  /-- The path is that of the vertex. -/
  path : IntertwinesPaths k r.2.1 n.path

/-- The map of chains `[x, i] ↦ [y, i]` from the generators of the vertex `n` to the same tuples of
points, for a map `k` from the surface of `B` to that of `n`. -/
def readingMap (k : B.Surface → n.diagram.Surface) :
    n.Chains →ₗ[ZMod 2] (h.generators s × f.levels →₀ ZMod 2) :=
  levelMap (pointCoefficient fun (x : n.diagram.spinGenerators s) (y : h.generators s) =>
    Carries k y.1.1 x.1.1) f.levels

end FurtherProofs.FloerNaturality

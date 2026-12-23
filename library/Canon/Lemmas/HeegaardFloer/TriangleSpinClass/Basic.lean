/-
The Spin^c structure of a class of triangles.
-/
import Canon.HeegaardFloer.CobordismMap
import Canon.HeegaardFloer.SpinClass

/-!
# The `Spin^c` structure of a class of triangles

Let `X` be the four-manifold of a Heegaard triple, or the trace of the surgery along a framed link
that a triple is subordinate to.  It contains the three-manifolds `M` and `N` of the first and
second, and of the first and third family of circles, and the product of the lower handlebody `U`
with the interval, which joins them.  A triangle `u` in the symmetric product of the surface gives a
tuple of points of the surface for every time `t` of its first edge.  Let `F` be the surface in `X`
that is swept over `U × [0, 1]` by the gradient flow lines through these points and through the
basepoint `z`, and in `M` and `N` by those through the tuples of the two vertices and through `z`.
Off `F` there is a field of planes, tangent to the levels of the height functions.

The `Spin^c` structure `s_z(u)` of Ozsváth and Szabó, *Holomorphic disks and topological invariants
for closed three-manifolds*, section 8.1.4, is the one whose almost complex structures keep this
field of planes off neighbourhoods of `F`.  They prove that it depends only on the class of `u`.

## Main definitions

* `FloerAnalysis.IsPositiveNormalAt oY j J y v`: the vector `v` is a positive normal of the complex
  tangencies at `y`.
* `FloerAnalysis.TriangleSpinClass.flowSurface c j U ι ι' z w w' u`: the surface `F`.
* `FloerAnalysis.IsTriangleSpinClass oM oN s c j U V U' V' ι ι' a b g z ψ`: the structure `s` is
  `s_z(ψ)`.
-/

open scoped Manifold ContDiff Real
open HeegaardFloer HeegaardFloer.IsGeneratorSpinClass Manifold Metric Module Set

noncomputable section

namespace FloerAnalysis

/-- At the point `y` the vector `v` is a positive normal of the complex tangencies `ξ = TY ∩ J TY`
of the three-manifold `Y`, which `j` maps to the four-manifold `X`: it is transverse to `ξ`, and
`(v, e, J e)` is a positive basis for `e` in `ξ` not zero. -/
def IsPositiveNormalAt {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    [IsManifold (𝓡 3) ∞ Y] (oY : Manifold.Orientation (𝓡 3) Y) (j : Y → X)
    (J : ∀ x : X, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x) (y : Y)
    (v : TangentSpace (𝓡 3) y) : Prop :=
  (∀ w, J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) ≠ mfderiv (𝓡 3) (𝓡∂ 4) j y w) ∧
    ∀ b : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) y), b 0 = v →
      J (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (b 1)) = mfderiv (𝓡 3) (𝓡∂ 4) j y (b 2) →
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oY.toFun y

namespace TriangleSpinClass

/-- The closure of the trajectory of the vector field `w` through the point `p`. -/
def trajectory {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (w : ∀ q : M, TangentSpace (𝓡 3) q) (p : M) : Set M :=
  {q | ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = p ∧ q ∈ closure (range γ)}

/-- The points of the tuple to which the triangle `u` maps the point of its first edge at the time
`t`, and the point `z`.  The edge starts at `-i` and ends at `i`. -/
def edgePoints {S : Type*} [TopologicalSpace S] [Nonempty S] {d : ℕ} (z : S)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) (t : ℝ) : Set S :=
  insert z {p | p ∈ SymmetricProductSpace.points
    (diskExtension u (Complex.exp ((π * t - π / 2 : ℝ) * Complex.I)))}

variable {X M N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {S : Type} [TopologicalSpace S] [Nonempty S] {d : ℕ}

/-- The surface `F` of the triangle `u`, for the basepoint `z`: for the times `t` of the first edge
the trajectories of the field `w` in the lower handlebody `U` through the points of `u` and `z`, in
the incoming end the whole trajectories for the time `0`, and in the outgoing end those of the field
`w'` for the time `1`.  The maps `c` and `j` place the cylinder over the incoming end and the
outgoing end, and `ι` and `ι'` place the Heegaard surface in the two ends. -/
def flowSurface (c : M × unitInterval → X) (j : N → X) (U : Set M) (ι : S → M) (ι' : S → N) (z : S)
    (w : ∀ q : M, TangentSpace (𝓡 3) q) (w' : ∀ q : N, TangentSpace (𝓡 3) q)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) : Set X :=
  {x | ∃ t : unitInterval, ∃ p ∈ edgePoints z u t, ∃ q ∈ trajectory w (ι p),
    (t = 0 ∨ q ∈ U) ∧ c (q, t) = x} ∪
  {x | ∃ p ∈ edgePoints z u 1, ∃ q ∈ trajectory w' (ι' p), j q = x}

end TriangleSpinClass

open TriangleSpinClass

variable {X M N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [Nonempty S] {d : ℕ}

/-- The `Spin^c` structure `s` of the four-manifold `X` is the structure `s_z(ψ)` *of the class* `ψ`
*of triangles*.  Here `c` places a cylinder over the three-manifold `M` in `X`, `j` a boundary
component `N`, and `ι` and `ι'` place the surface of a Heegaard triple `(a, b, g, z)` in `M`,
between the handlebodies `U` and `V` of `a` and `b`, and in `N`, between those of `a` and `g`.
There are gradient-like fields `w` and `w'` of Morse functions compatible with these diagrams such
that, for every triangle `u` of the class and every neighbourhood of the surface `F` of `u`, some
almost complex structure of the class `s`, defined along all of the product of `U` and the interval,
keeps the planes normal to the fields off the neighbourhood: there `w` is a positive normal of the
complex tangencies of `M` at the time `0` and of `U` at all times, and `w'` is one of those of `N`.

Ozsváth and Szabó describe the planes over the whole triangle.  The four-manifold retracts to the
two ends and the product of `U` with the interval, so the planes there determine the structure.
The fields need only be transverse to the planes: a homotopy makes the planes tangent to the levels
of the height functions.  That a class has only one such structure is their Proposition 8.4; the
theorems on `s_z(ψ)` hold for every `s` that satisfies the definition.  By
`FloerAnalysis.exists_isTriangleSpinClass` there is one for every class of triangles. -/
def IsTriangleSpinClass (oM : Manifold.Orientation (𝓡 3) M) (oN : Manifold.Orientation (𝓡 3) N)
    (s : SpinCStructure oX) (c : M × unitInterval → X) (j : N → X) (U V : Set M) (U' V' : Set N)
    (ι : S → M) (ι' : S → N) (a b g : Fin d → Circle → S) (z : S)
    {x y v : SymmetricProductSpace S d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v) : Prop :=
  ∃ (w : ∀ q : M, TangentSpace (𝓡 3) q) (w' : ∀ q : N, TangentSpace (𝓡 3) q),
    IsCompatibleField U V (fun i => ι ∘ a i) (fun i => ι ∘ b i) w ∧
    IsCompatibleField U' V' (fun i => ι' ∘ a i) (fun i => ι' ∘ g i) w' ∧
    ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ g)) x y v u),
      Quot.mk _ ⟨u, hu⟩ = ψ → ∀ O : Set X, IsOpen O → flowSurface c j U ι ι' z w w' u ⊆ O →
        ∃ J : AlmostComplexPair oX, J.spinC = s ∧ (∀ q ∈ U, ∀ t, c (q, t) ∉ J.punctures) ∧
          (∀ q t, (t = 0 ∨ q ∈ U) → c (q, t) ∉ O →
            IsPositiveNormalAt oM (fun p => c (p, t)) J.J q (w q)) ∧
          ∀ q, j q ∉ O → IsPositiveNormalAt oN j J.J q (w' q)

end FloerAnalysis

end

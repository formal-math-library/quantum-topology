/-
The coefficient that a class of triangles gives for all regular families.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.MovingCorners

/-!
# Coefficients of triangle maps from one class

Let one class alone, of index zero, have its multiplicity at a point and no negative multiplicity at
points that see the discs, and let its multiplicities there be zero.  Then the coefficient of the
triangle map is the parity of the number of its triangles.  So it is the same for all families over
the triangle whose triangles in the class are regular.

## Main results

* `FurtherNotions.UnbrokenTriangles.triangleLevelCount_eq_ncard`: the coefficient of a family.
* `FurtherNotions.UnbrokenTriangles.triangleLevelCount_eq`: it is the same for all families.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {z : D.Surface} (hz : z ∉ ⋃ a, familySet D.curve a) {n : ℤ} (hn : IsTriangleMultiplicity z k n)
  (huniq : ∀ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleMultiplicity z ψ n → (∀ s ∈ P, ∀ m, IsTriangleMultiplicity s ψ m → 0 ≤ m) → ψ = k)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ hij hjl hil hP hμ hz hn huniq in
/-- **The coefficient of a family** is the parity of the number of triangles of the class. -/
theorem triangleLevelCount_eq_ncard {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac T K) :
    triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) z K x.1 y.1 v.1
      n = (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard := by
  refine congrArg (fun s : Set _ => (s.ncard : ZMod 2)) (Subset.antisymm ?_ fun u hu => ?_)
  · rintro u ⟨ψ, hψ, hψn, hu⟩
    rwa [← huniq ψ ((hψ 0).2 rfl) ((hψn n).2 rfl) fun s hs m hm =>
      (Δ.multiplicity_nonneg_of_triangle hK hu (hP.notMem s hs) hm).1]
  · refine ⟨k, fun μ => ⟨fun h => (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) k).unique h hμ, fun h => h ▸ hμ⟩, fun m =>
      ⟨fun h => (existsUnique_isTriangleMultiplicity (D.notMem_circle hz i) (D.notMem_circle hz j)
        (D.notMem_circle hz l) k).unique h hn, fun h => h ▸ hn⟩, hu⟩

include Δ hij hjl hil hP hμ hz hn huniq in
/-- **The coefficient is the same for all families** whose triangles in the class are regular. -/
theorem triangleLevelCount_eq (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {J J' : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
    (hJ' : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J' m))
    {T T' : ℝ}
    {K K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T' K')
    (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u)
    (hreg' : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) z K x.1 y.1 v.1
        n =
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) z K' x.1 y.1
        v.1 n := by
  rw [triangleLevelCount_eq_ncard Δ hij hjl hil hP hμ hz hn huniq hK,
    triangleLevelCount_eq_ncard Δ hij hjl hil hP hμ hz hn huniq hK']
  exact natCast_ncard_triangleModuli_eq Δ hij hjl hil hP hk hμ hp hp' hJ hK hreg hJ' hK' hreg'

end FurtherNotions.UnbrokenTriangles

end

/-
A single immersed triangle of the complex structure gives the coefficient one for all families.
-/
import Canon.Lemmas.FloerAnalysis.HS.ImmersedTriangle
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.LevelCount

/-!
# Counts from one immersed triangle

Let a class from whose triangles no disc can split off have a single triangle for the complex
structure, and let it be immersed.  Then every family over the triangle whose triangles in the class
are regular has an odd number of them.

## Main results

* `FurtherNotions.UnbrokenTriangles.natCast_ncard_eq_one_of_immersed`: the number of triangles.
* `FurtherNotions.UnbrokenTriangles.triangleLevelCount_eq_one_of_immersed`: the coefficient.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu : triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k = {u})
  (Λ : ImmersedTriangle (D.curve i) (D.curve j) (D.curve l) u)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
  (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1 u)

include hu Λ in
/-- A class with an immersed triangle has index zero. -/
theorem isTriangleIndex_of_immersed :
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0 := by
  obtain ⟨hw, rfl, -⟩ : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k := hu ▸ rfl
  exact Λ.isTriangleIndex (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) hw

include Δ hij hjl hil hP hk hu Λ hp hp' hJ hK hreg in
/-- **One immersed triangle.**  Every regular family has an odd number of triangles in its class. -/
theorem natCast_ncard_eq_one_of_immersed :
    ((triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard : ZMod 2) = 1 := by
  have h := natCast_ncard_triangleModuli_eq Δ hij hjl hil hP hk (isTriangleIndex_of_immersed hu Λ)
    hp hp' (fun _ => Δ.isNearlySymmetricPathFor_complexStructurePath)
    (Δ.isTriangleFamily_complexStructure i j l)
    (fun w hw => by
      obtain rfl : w = u := hu.le hw
      exact ImmersedTriangle.isRegularTriangle Δ hij hjl hil Λ hw hp hp') hJ hK hreg
  rw [← h, hu, ncard_singleton, Nat.cast_one]

include Δ hij hjl hil hP hk hu Λ hp hp' hJ hK hreg in
/-- **The coefficient is one** for every regular family, when the class alone contributes. -/
theorem triangleLevelCount_eq_one_of_immersed {z : D.Surface}
    (hz : z ∉ ⋃ a, familySet D.curve a) {n : ℤ} (hn : IsTriangleMultiplicity z k n)
    (huniq : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity z ψ n → (∀ s ∈ P, ∀ m, IsTriangleMultiplicity s ψ m → 0 ≤ m) →
      ψ = k) :
    triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) z K x.1 y.1 v.1
      n = 1 := by
  rw [triangleLevelCount_eq_ncard Δ hij hjl hil hP (isTriangleIndex_of_immersed hu Λ) hz hn huniq
    hK]
  exact natCast_ncard_eq_one_of_immersed Δ hij hjl hil hP hk hu Λ hp hp' hJ hK hreg

end FurtherNotions.UnbrokenTriangles

end

/-
Lifts to the plane of maps of the triangle to the torus, and triangles of the torus off squares.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.OffSquares
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleLift

/-!
# Lifts of maps to the torus

The sum in the torus along a triangle of a long neck lifts to the plane.  Three circles near the
cross of the torus have small lifts when the Dirichlet integral of the lift is at most a constant,
which does not depend on the surface, and what the failure of holomorphy adds; away from the real
line it is at most the latter.  This holds for the lower circle, a thin one and the upper circle.

Off small squares the sums are holomorphic maps to the torus with their edges on the three circles.

## Main definitions

* `FurtherProofs.NeckTriangles.IsTorusLift`: a lift with bounds of its Dirichlet integrals.
* `FurtherProofs.NeckTriangles.HasSmallLifts`: three circles with small lifts.
* `FurtherProofs.NeckTriangles.IsTorusTriangleOffSquares`: holomorphic triangles off squares.

## Main results

* `FurtherProofs.NeckTriangles.exists_hasSmallLifts`: the thin triples.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Pinch FloerAnalysis.OneHandle

/-- A lift `F` to the plane of the map `q` of the closed disc to the torus, whose Dirichlet integral
in each of the two charts of the triangle is at most `A`, and at most `A'` away from the real
line. -/
structure IsTorusLift (A A' : ℝ≥0∞) (q : ℂ → AngleTorus) (F : ℂ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn F (closedBall 0 1)
  /-- It lifts `q`. -/
  proj_eq : ∀ z ∈ closedBall (0 : ℂ) 1, AngleTorus.proj (F z) = q z
  /-- It is differentiable off a countable set. -/
  differentiableAt : ∀ r : ℂ, r = 1 ∨ r = -Complex.I → ∃ P : Set (ℝ × ℝ), P.Countable ∧
    ∀ p ∈ openStrip, p ∉ P → DifferentiableAt ℝ (cornerForm r F) p
  /-- The Dirichlet integral. -/
  dirichlet_le : ∀ r : ℂ, r = 1 ∨ r = -Complex.I →
    ∫⁻ p in openStrip, ENNReal.ofReal (sqLength (cornerForm r F) p) ≤ A
  /-- The Dirichlet integral away from the real line. -/
  dirichlet_off_le : ∀ r : ℂ, r = 1 ∨ r = -Complex.I →
    ∫⁻ p in openStrip ∩ {p | (1 - Real.cos (1 / 4)) / 2 ≤ |(cornerForm r F p).im|},
      ENNReal.ofReal (sqLength (cornerForm r F) p) ≤ A'

/-- Along the triangles of every multi-diagram the sum in the torus of a map of the surface lifts to
the plane, when it has values on the three circles `δ` along the tori.  If it is nearly holomorphic
with constant `C`, the Dirichlet integral of the lift is at most `C` times the area and `E`, and
away from the real line at most `C` times the area. -/
def HasSmallLifts (δ : Fin 3 → Circle → AngleTorus) (E : ℝ) : Prop :=
  ∀ {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n} (_ : i ≠ j) (_ : j ≠ l)
    (_ : i ≠ l) {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {τ : ℝ} {J : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (_ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (_ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac τ J)
    {π : D.Surface → AngleTorus} (_ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ π)
    (_ : ∀ q ∈ torus (range ∘ D.curve i), torusSum π q ∈ range (δ 0))
    (_ : ∀ q ∈ torus (range ∘ D.curve j), torusSum π q ∈ range (δ 1))
    (_ : ∀ q ∈ torus (range ∘ D.curve l), torusSum π q ∈ range (δ 2)) {C : ℝ} (_ : 0 ≤ C)
    (_ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin D.d → D.Surface) (v w : Fin D.d → ℂ),
      Function.Injective p → J z (SymmetricProductSpace.mk p) (mkDeriv p v) = mkDeriv p w →
      ‖∑ k, torusDeriv π (p k) (v k) + Complex.I * ∑ k, torusDeriv π (p k) (w k)‖ ^ 2 ≤
        C * factorArea Δ.metric p v w)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (_ : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J ψ) {N : ℝ≥0∞} (_ : N ≠ ⊤)
    (_ : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity Δ.metric (diskExtension u) z) ≤ N),
    ∃ F : ℂ → ℂ, IsTorusLift (ENNReal.ofReal C * N + ENNReal.ofReal E) (ENNReal.ofReal C * N)
      (fun z => torusSum π (diskExtension u z)) F

/-- **Thin triples have small lifts**: for every bound all of small height. -/
theorem exists_hasSmallLifts {E : ℝ} (hE : 0 < E) :
    ∃ h₀ > 0, ∀ h : ℝ, |h| ≤ h₀ → HasSmallLifts (thinTriple h) E := by
  obtain ⟨K, hK0, hK⟩ := exists_triangle_lift
  have hcos : 0 < (1 - Real.cos (1 / 4)) / 4 := by
    have : Real.cos (1 / 4) < Real.cos 0 :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl
        (by linarith [Real.pi_gt_three]) (by norm_num)
    rw [Real.cos_zero] at this
    linarith
  refine ⟨min (min 1 ((1 - Real.cos (1 / 4)) / 4)) (E / (K + 1)), by positivity, fun h hh => ?_⟩
  have h1 : |h| ≤ 1 := hh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : |h| ≤ (1 - Real.cos (1 / 4)) / 4 :=
    hh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : K * |h| ≤ E := by
    have := mul_le_mul_of_nonneg_left (hh.trans (min_le_right _ _)) hK0
    refine this.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  intro n D Δ i j l hij hjl hil Jab Jbc Jac τ J hab hbc hac hfam π hπ t0 t1 t2 C hC hdbar x y v ψ u
    hu N hN harea
  obtain ⟨F, hF⟩ := hK Δ hij hjl hil hab hbc hac hfam hπ h1 t0 t1 t2 hC hdbar hu hN harea
  refine ⟨F, hF.continuousOn, hF.proj_eq, hF.differentiableAt, fun r hr =>
    (hF.dirichlet_le r hr).trans (by gcongr), fun r hr => ?_⟩
  have := hF.dirichlet_off_le r hr _ hcos h2
  rwa [show 2 * ((1 - Real.cos (1 / 4)) / 4) = (1 - Real.cos (1 / 4)) / 2 by ring] at this

/-- **A holomorphic triangle of the torus outside squares.**  The map `q` of the disc to the torus
has a lift to the plane of Dirichlet integral at most `A`.  In the strip farther than `ε` from the
puncture and in the chart at `-1` before the time `-c`, off squares of half side `r` about the
points `Z₁ a` and `Z₂ a`, it is holomorphic with its edges on the circles `δ`. -/
structure IsTorusTriangleOffSquares (δ : Fin 3 → Circle → AngleTorus) (A : ℝ≥0∞) (ε c r : ℝ)
    {ι₁ ι₂ : Type*} (Z₁ : ι₁ → ℝ × ℝ) (Z₂ : ι₂ → ℝ × ℝ) (q : ℂ → AngleTorus) : Prop where
  /-- The lift. -/
  exists_lift : ∃ F : ℂ → ℂ, IsTorusLift A A q F
  /-- The equation and the first two edges. -/
  lower : IsStripSolution (range (δ 1)) (range (δ 0))
    (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
      TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x))
    (lowerDomain ∩ ({p | ε < dist p 0} ∩ farFrom Z₁ r)) (cornerForm 1 q)
  /-- The equation and the first and third edges. -/
  upper : IsStripSolution (range (δ 2)) (range (δ 0))
    (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
      TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x))
    (upperDomain ∩ ({p | ε < dist p 0} ∩ farFrom Z₁ r)) (cornerForm 1 q)
  /-- The equation and the last two edges. -/
  corner : IsStripSolution (range (δ 2)) (range (δ 1))
    (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
      TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x))
    ({p | p.2 < -c} ∩ farFrom Z₂ r) (cornerForm (-Complex.I) q)

end FurtherProofs.NeckTriangles

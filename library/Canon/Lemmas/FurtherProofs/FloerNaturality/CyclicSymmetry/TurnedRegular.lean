/-
Regular triangles of a family over the triangle that is changed in the ends, with the vertices
permuted.
-/
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleDensity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationFamily
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegular
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedTriangles

/-!
# Regular triangles with the vertices permuted

A family over the triangle that is changed in its ends gives coefficients of the equation in every
chart family along a triangle, as its values in the ends are values at a compact set.  So a regular
triangle of it, rotated, is a regular triangle of the family with the vertices permuted.

## Main results

* `FurtherProofs.FloerNaturality.exists_isPuncturedCoeff_moveEnds`: the coefficients.
* `FurtherProofs.FloerNaturality.isRegularTriangle_rotate_moveEnds`: regular triangles.
-/

open Complex Filter Function Metric Set FloerAnalysis HeegaardFloer
open scoped Manifold Topology Real ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R T : ℝ}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) (hR : 1 ≤ R) (hRT : R < T)
include hij hjl hab hbc hac hK hR hRT

/-- **The coefficients** of the changed family in a chart family along a triangle. -/
theorem exists_isPuncturedCoeff_moveEnds {x y v : SymmetricProductSpace D.Surface D.d}
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))} {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)}
    {ρ S : ℝ} (h : IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v Φ Ψ V W ρ S) :
    ∃ R₁, Punctured.IsPuncturedCoeff ({0} : Finset ℝ) univ ρ R₁
      (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => moveEnds T (vertexPaths Jab Jbc Jac) K)
      (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) =>
        moveEnds T (vertexPaths Jab Jbc Jac) K) := by
  set F := moveEnds T (vertexPaths Jab Jbc Jac) K with hF
  have hends := eq_vertexPaths (zero_le_one.trans hR) hK.2.2.1 hK.2.2.2.1 hK.2.2.2.2
  have hsm := contMDiffOn_moveEnds hR hRT hends (fun k => by
    fin_cases k
    exacts [hab.1, hbc.1, (isNearlySymmetricPathFor_reverse Δ hac).1]) hK.1
  have hfam := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT
  obtain ⟨L₁, K₁, hK₁, hK₁s, hend₁⟩ := h.exists_compact_rotateFamily_paths
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily F) (U := univ)
    (Jab := fun s => Jac (1 - s)) (Jbc := Jab) (Jac := fun s => Jbc (1 - s))
    (fun _ _ => hfam.2.2.1) (fun _ _ => hfam.2.2.2.1) (fun _ _ => hfam.2.2.2.2)
  obtain ⟨L₂, K₂, hK₂, hK₂s, hend₂⟩ := exists_compact_rotateFamily
    (J := fun _ : EuclideanSpace ℝ (Fin 0) => rotateFamily (rotateFamily F)) hK₁ hK₁s hend₁
  have h3 : ∀ z ∈ puncturedTriangle, rotateFamily (rotateFamily (rotateFamily F)) z = F z :=
    fun z hz => rotateFamily_rotateFamily_rotateFamily _ (mem_closedBall_zero_iff.1 hz.1)
  exact h.exists_isPuncturedCoeff_of_compact (J := fun _ : EuclideanSpace ℝ (Fin 0) => F)
    isOpen_univ (fun x₀ => (contDiffOn_coefficients_family hsm x₀).comp contDiff_snd.contDiffOn
      fun _ hq => hq.2)
    (fun _ _ z hz => (isNearlySymmetric_moveEnds Δ hK hR hRT.le hz).1.1 0
      (left_mem_Icc.2 zero_le_one)) hK₂ hK₂s (L := L₂)
    (fun q hq hc => (hend₂ q hq hc).imp fun z hz => ⟨hz.1, fun c hc =>
      ((h3 _ (trianglePoint_mem hq)).symm.trans (hz.2 c hc)).trans (h3 z (hK₂s hz.1))⟩)
    fun Tk hTk _ _ z hz q hq =>
      Δ.exists_straightening hij hjl (isNearlySymmetric_moveEnds Δ hK hR hRT.le hz) hTk hq

include hil in
/-- **A regular triangle** of the changed family, rotated, is a regular triangle of the family with
the vertices permuted. -/
theorem isRegularTriangle_rotate_moveEnds {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {ψ : D.TriClass x y v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (moveEnds T (vertexPaths Jab Jbc Jac) K) ψ)
    (hreg : IsRegularTriangle p (moveEnds T (vertexPaths Jab Jbc Jac) K)
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    IsRegularTriangle p (rotateFamily (moveEnds T (vertexPaths Jab Jbc Jac) K))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      v.1 x.1 y.1 (rotateTriangle u) := by
  have hfam := isTriangleFamily_rotateFamily_moveEnds Δ hab hbc hac hK hR hRT
  have hac' := isNearlySymmetricPathFor_reverse Δ hac
  have hbc' := isNearlySymmetricPathFor_reverse Δ hbc
  obtain ⟨Φ', Ψ', V', W', ρ', S', h', ξ', hξ'⟩ := Δ.hasTriangleCharts hil.symm hij hjl.symm hac'
    hab hbc' hp' (T + 2) ⟨_, hfam⟩ v.1 x.1 y.1 _ (Δ.isSmoothTriangle_of_mem hil.symm hij hjl.symm
      hac' hab hbc' (J := ⟨_, hfam⟩) (rotateTriangle_mem_of_moveEnds Δ hK hR hRT.le hu))
  exact isRegularTriangle_rotateTriangle hp hp' (fun z hz =>
      (isNearlySymmetric_moveEnds Δ hK hR hRT.le (mem_puncturedTriangle_of_mem_ball hz)).1.1 0
        (left_mem_Icc.2 zero_le_one))
    (fun _ _ _ _ _ _ h => exists_isPuncturedCoeff_moveEnds Δ hij hjl hab hbc hac hK hR hRT h)
    (fun _ _ _ _ _ _ h => (Δ.hasTriangleCoefficients hil.symm hij _ _ _ (T + 2)).exists_const h
      ⟨_, hfam⟩ 0) hu.2.2.1 hreg h' hξ'

end FurtherProofs.FloerNaturality

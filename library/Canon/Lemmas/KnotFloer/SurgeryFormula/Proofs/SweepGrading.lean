/-
The degree of a sweep of a geometry in the gradings of the knot.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Proofs.DiagramSpan
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.Geometry
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SweepPurity

/-!
# The degree of a sweep in the gradings of the knot

On a geometry of a surgery the lower circles and the cores are those of a diagram of the sphere,
so they span the surface.  In the knot complex of that diagram the Maslov grading is relative at
`w` and the Maslov grading less twice the Alexander grading at `z`, so a sweep changes the second
into the first by one number and twice the multiplicity.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_core_span`: the span.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_sweep_degree_maslov`: the degree.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen existsUnique_mult)

noncomputable section

namespace KnotFloer.SurgeryFormula.SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The cores and the lower circles span the surface.** -/
theorem exists_core_span (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (c : C(Circle, G.S)) : ∃ i j : Fin (G.t + 1) → ℤ, ∀ u : C(G.S, Circle),
      Circle.degree (u.comp c) =
        ∑ k, i k * Circle.degree (u.comp ⟨G.F.lower k, G.F.isCurveFamily_lower.continuous k⟩) +
          ∑ k, j k * Circle.degree (u.comp ⟨G.F.core k, G.F.isCurveFamily_core.continuous k⟩) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact PointedDiagram.IsDiagramOf.degree_eq_sum
    (G.frame.isDiagramOf_tripleW_core G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves
      0 0) c

variable {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
    (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
    (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι}
  {A₂ : AnalyticData G.knotPair}
  {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
  {C : KnotComplex (Gen G.F.lower G.F.core)}

/-- **The degree of a sweep in the gradings of the knot**: counts between the copies that are only
where three triangles of the moves compose take the Maslov grading less twice the Alexander
grading to the Maslov grading by one number and twice the multiplicity. -/
theorem exists_sweep_degree_maslov (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hC : IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C)
    {a₀ δ₀ κ ν : ℝ} {p : ℕ} {i : ℤ} {δ : Circle → G.S} {Z : Set G.S} {B : ℝ × ℝ → G.S}
    {e : G.S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ G.S} (P : IsFingerPush G.F a₀ δ₀ p i κ ν δ Z B e)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 8) (hp : 0 < p) (hδ : 0 < δ₀) (hδ1 : δ₀ ≤ 1)
    (hZ : ∀ r : ℝ, |r| ≤ 1 / 4 → G.F.band G.F.μ (G.F.s₀, r) ∈ Z)
    (hdip : ∀ u, e (graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀) u) =
      graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀) u)
    (h₁ : IsMovePair G.F 0 dipWave (G.F.core G.F.μ)
      (graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀)))
    (h₂ : IsMovePair G.F dipWave lowWave (graphCircle (G.F.band G.F.μ) (dipHeight κ G.F.s₀))
      (⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀)))
    (h₃ : IsMovePair G.F lowWave 0 (⇑e ∘ graphCircle (G.F.band G.F.μ) (lowHeight κ ν G.F.s₀))
      (G.F.core G.F.μ))
    (hA₁ : Crosses G.F.lower (dipFamily G.F κ))
    (hA₂ : Crosses G.F.lower (pushedFamily G.F κ ν e))
    {T₁ T₂ T₃ : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (τ₁ : Gen G.F.core (dipFamily G.F κ))
    (τ₂ : Gen (dipFamily G.F κ) (pushedFamily G.F κ ν e))
    (τ₃ : Gen (pushedFamily G.F κ ν e) G.F.core) {N₀ : ℕ}
    {kz : Gen G.F.lower G.F.core → Gen G.F.lower G.F.core → ℤ → ZMod 2}
    (hkz : ∀ x v, ∀ j < (N₀ : ℤ), kz x v j ≠ 0 →
      ∃ (v₁ : Gen G.F.lower (dipFamily G.F κ)) (v₂ : Gen G.F.lower (pushedFamily G.F κ ν e))
        (u₁ : Weighted.Triangle G.F.lower G.F.core (dipFamily G.F κ) T₁ x τ₁ v₁)
        (u₂ : Weighted.Triangle G.F.lower (dipFamily G.F κ) (pushedFamily G.F κ ν e) T₂ v₁ τ₂ v₂)
        (u₃ : Weighted.Triangle G.F.lower (pushedFamily G.F κ ν e) G.F.core T₃ v₂ τ₃ v)
        (n₁ n₂ n₃ : ℤ),
        IsTriangleMultiplicity G.F.zPoint u₁.1.1 n₁ ∧
          IsTriangleMultiplicity G.F.zPoint u₂.1.1 n₂ ∧
          IsTriangleMultiplicity G.F.wPoint u₃.1.1 n₃ ∧ n₁ + n₂ + n₃ = j) :
    ∃ k : ℤ, ∀ x v, ∀ j < (N₀ : ℤ), kz x v j ≠ 0 →
      C.maslov v = C.maslov x - 2 * C.alexander x + 2 * j + k := by
  have hw : G.F.wPoint ∈ offCurves (range ∘ G.F.lower) (range ∘ G.F.core) :=
    WindingFrame.mid_mem_offCurves (G.F.notMem_lower (by norm_num))
      (G.F.notMem_core (by norm_num) (by norm_num))
  obtain ⟨_, _, hK⟩ := hC
  obtain ⟨k, hk⟩ := P.exists_sweep_degree hκ hν hκν hp hδ hδ1 hZ hdip h₁ h₂ h₃
    (G.first.crosses 0 3 (by decide)) hA₁ hA₂ (G.exists_core_span ho)
    (Mw := C.maslov) (Mz := fun x => C.maslov x - 2 * C.alexander x)
    (fun x x' φ μ l hμ hl => hK.relative.1 x x' φ μ l hμ hl)
    (fun x x' φ μ l hμ hl => by
      obtain ⟨l', hl', -⟩ := existsUnique_mult φ hw
      have hM := hK.relative.1 x x' φ μ l' hμ hl'
      have hA := hK.relative.2 x x' φ l' l hl' hl
      linarith) τ₁ τ₂ τ₃ hkz
  exact ⟨k, fun x v j hj hne => by have := hk x v j hj hne; linarith⟩

end KnotFloer.SurgeryFormula.SurgeryGeometry

end

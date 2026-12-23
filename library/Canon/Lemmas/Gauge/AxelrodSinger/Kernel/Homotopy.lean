/-
The Laplacian commutes with the derivative: the homotopy identity for solutions.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Codifferential

/-!
# Solutions of the twisted Laplace equation and the derivative

If `Δ φ = ψ` then `Δ (d φ) = d ψ`, so the operator `d* Δ⁻¹` is a homotopy between zero and the
identity: `ψ = d (d* φ) + d* (d φ)`.

## Main results

* `Gauge.AxelrodSinger.isTwistedLaplacian_twistedDeriv`.
* `Gauge.AxelrodSinger.eq_homotopy`, `Gauge.AxelrodSinger.eq_twistedCodiff_twistedDeriv`.
-/

open Module Set
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

/-- An alternating form of degree above three on three-space is zero. -/
theorem eq_zero_of_three_lt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (h : 3 < k) (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] V) : a = 0 := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Basis.ext_alternating (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis fun v hv => ?_)
  exact absurd (Fintype.card_le_of_injective v hv) (by simp [h])

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] [T2Space G]
  [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

/-- The derivative of the zero form is zero. -/
theorem twistedDeriv_zero {k : ℕ} :
    twistedDeriv Θ (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) = 0 :=
  (eq_twistedDeriv isAdjointForm_zero isTwistedDeriv_zero).symm

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] in
/-- The star of the zero form is zero. -/
theorem starAdjoint_zero {k : ℕ} (l : ℕ) :
    starAdjoint g o l (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) = 0 :=
  funext fun p => congrFun (Manifold.hodgeStar g o l).map_zero (P.proj p)

/-- The codifferential of the zero form is zero. -/
theorem twistedCodiff_zero {k : ℕ} :
    twistedCodiff g o Θ (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E) = 0 := by
  simp [twistedCodiff, starAdjoint_zero, twistedDeriv_zero]

/-- The square of the derivative of a smooth form is zero. -/
theorem twistedDeriv_twistedDeriv {k : ℕ}
    {η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hη : IsAdjointForm Θ η) :
    twistedDeriv Θ (twistedDeriv Θ η) = 0 :=
  (eq_twistedDeriv (isAdjointForm_twistedDeriv hη)
    ((isTwistedDeriv_twistedDeriv hη).isTwistedDeriv_zero hη)).symm

/-- A solution of the Laplace equation in positive degree gives `ψ = d (d* φ) + d* (d φ)`. -/
theorem eq_homotopy {k : ℕ} {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (h : IsTwistedLaplacian Θ g o φ ψ) :
    ψ = twistedDeriv Θ (twistedCodiff g o Θ φ) + twistedCodiff g o Θ (twistedDeriv Θ φ) := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, rfl⟩ := h
  rw [eq_twistedCodiff g o hφ ha] at hc
  rw [eq_twistedDeriv hφ hb] at hd
  rw [eq_twistedDeriv (isAdjointForm_twistedCodiff g o hφ) hc,
    eq_twistedCodiff g o (isAdjointForm_twistedDeriv hφ) hd]

/-- A solution of the Laplace equation in degree zero gives `ψ = d* (d φ)`. -/
theorem eq_twistedCodiff_twistedDeriv
    {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin 0]→L[ℝ] E}
    (hφ : IsAdjointForm Θ φ) (h : IsTwistedLaplacian Θ g o φ ψ) :
    ψ = twistedCodiff g o Θ (twistedDeriv Θ φ) := by
  obtain ⟨b, hb, hd⟩ := h
  rw [eq_twistedDeriv hφ hb] at hd
  exact eq_twistedCodiff g o (isAdjointForm_twistedDeriv hφ) hd

/-- **The Laplacian commutes with the derivative.** -/
theorem isTwistedLaplacian_twistedDeriv {k : ℕ}
    {φ ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E} (hφ : IsAdjointForm Θ φ)
    (h : IsTwistedLaplacian Θ g o φ ψ) :
    IsTwistedLaplacian Θ g o (twistedDeriv Θ φ) (twistedDeriv Θ ψ) := by
  have hb := isAdjointForm_twistedDeriv hφ
  have hd0 : IsTwistedCodiff Θ g o
      (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1 + 1)]→L[ℝ] E) 0 := by
    have h0 := isTwistedCodiff_twistedCodiff g o (Θ := Θ) (k := k + 1)
      (η := (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1 + 1)]→L[ℝ] E)) isAdjointForm_zero
    rwa [twistedCodiff_zero] at h0
  have hca := isAdjointForm_twistedCodiff g o hb
  refine ⟨twistedCodiff g o Θ (twistedDeriv Θ φ), 0,
    twistedDeriv Θ (twistedCodiff g o Θ (twistedDeriv Θ φ)), 0,
    isTwistedCodiff_twistedCodiff g o hb,
    (isTwistedDeriv_twistedDeriv hφ).isTwistedDeriv_zero hφ,
    isTwistedDeriv_twistedDeriv hca, hd0, ?_⟩
  rw [add_zero]
  match k, φ, ψ, hφ, h, hb, hca with
  | 0, φ, ψ, hφ, h, hb, hca => rw [eq_twistedCodiff_twistedDeriv hφ h]
  | k + 1, φ, ψ, hφ, h, hb, hca =>
    have ha := isAdjointForm_twistedCodiff g o hφ
    rw [eq_homotopy hφ h]
    refine (eq_twistedDeriv (isAdjointForm_add (isAdjointForm_twistedDeriv ha) hca) ?_).symm
    have hz := isTwistedDeriv_add (isAdjointForm_twistedDeriv ha) hca
      ((isTwistedDeriv_twistedDeriv ha).isTwistedDeriv_zero ha) (isTwistedDeriv_twistedDeriv hca)
    rwa [zero_add] at hz

end Gauge.AxelrodSinger

end

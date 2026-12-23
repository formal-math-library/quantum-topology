/-
The torsion of a flat connection on two triangulations that a cochain map compares.
-/
import Canon.Lemmas.Gauge.TorsionInvariance.ConeValue
import Canon.Lemmas.Gauge.TorsionInvariance.HarmonicBasis

/-!
# The torsion on two triangulations that a cochain map compares

Let a map of complexes carry the cochains of a triangulation `T` with coefficients in the parallel
sections of a flat connection to those of a triangulation `S`, and the cocycles that correspond to a
closed form to cocycles that correspond to it.  If the cone of this map has torsion `1` or `-1`, the
torsion in given bases of the cohomology is the same on `T` and on `S`.
-/

namespace Gauge.IsReidemeisterTorsion

open scoped Manifold ContDiff Matrix

open SpineCalculus.Torsion (matTorsion coneMat)

set_option maxSynthPendingDepth 3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r r' : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {S : TriangulationB M} {e' : Finset (Fin S.numVertices) → Fin r' → M → 𝔸}
  {g' : Finset (Fin S.numVertices) → Finset (Fin S.numVertices) → Matrix (Fin r') (Fin r') ℝ}
  {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
  {Z' : ∀ q, Matrix (Face (faces S) q × Fin r') (Fin (k q)) ℝ}

/-- **Two triangulations that a cochain map compares.** -/
theorem IsHarmonicBasis.value_eq_of_cochainMap (hA : HasLocalFrames A B r')
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B S e' g')
    (hZ : IsHarmonicBasis A T e g h Z)
    (hdet : ∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0)
    (hZ' : IsHarmonicBasis A S e' g' h Z')
    (hdet' : ∀ q, (laplacian (faces S) g' q + Z' q * (Z' q)ᵀ).det ≠ 0 ∧
      ((Z' q)ᵀ * Z' q).det ≠ 0)
    {f : ∀ q, Matrix (Face (faces S) q × Fin r') (Face (faces T) q × Fin r) ℝ}
    (hf : ∀ q, f (q + 1) * coboundary (faces T) g (q + 1) q =
      coboundary (faces S) g' (q + 1) q * f q)
    (hcone : |matTorsion (coneMat (fun q => (coboundary (faces T) g (q + 1) q)ᵀ)
      (fun q => (coboundary (faces S) g' (q + 1) q)ᵀ) fun q => (f q)ᵀ)| = 1)
    (hrel : ∀ q (η : LinearMap.ker (A.covariantExtDerivLinear q)) z,
      IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q z) →
        IsDeRhamCocycle A S e' q 0 (fun _ => η.1.1) (cochainExt (faces S) q (f q *ᵥ z))) :
    value (faces S) g' Z' = value (faces T) g Z := by
  rw [value_eq_abs_matTorsion_mul hFS.coboundary_mul_coboundary (fun q => (hZ q).1) hdet
    hFS'.coboundary_mul_coboundary (fun q => (hZ' q).1) hdet' hf fun q =>
      hZ'.exists_eq_add hA hFS' fun j => ?_, hcone, one_mul]
  obtain ⟨η, hη, hc⟩ := (hZ q).2 j
  exact ⟨η, hη, hrel q η (fun a => Z q a j) hc⟩

end Gauge.IsReidemeisterTorsion

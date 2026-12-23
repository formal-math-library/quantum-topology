/-
The Reidemeister torsion of a flat connection does not depend on the triangulation.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.Frames
import Canon.Lemmas.Gauge.TorsionInvariance.CochainMap
import Canon.Lemmas.Gauge.TorsionInvariance.HarmonicBasis
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.FineRefinement
import Canon.Lemmas.Gauge.TorsionInvariance.Proofs.FrameComparison

/-!
# The torsion does not depend on the triangulation

On a closed connected 3-manifold the torsion of a flat connection in given bases of its cohomology
is the same on all triangulations and in all systems of frames.

## Main results

* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.value_eq_of_closed`: two triangulations.
* `Gauge.isReidemeisterTorsion_iff_of_isFrameSystem`: the torsion, read on one given triangulation.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

namespace IsReidemeisterTorsion

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection (𝓡 3) M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {T T' : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {e' : Finset (Fin T'.numVertices) → Fin r → M → 𝔸}
  {g' : Finset (Fin T'.numVertices) → Finset (Fin T'.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
  {Z' : ∀ q, Matrix (Face (faces T') q × Fin r) (Fin (k q)) ℝ}

/-- **Two triangulations.**  On a closed connected 3-manifold the torsion of a flat connection in
given bases of its cohomology is the same on all triangulations and in all systems of frames. -/
theorem IsHarmonicBasis.value_eq_of_closed (hA : HasLocalFrames A B r)
    (hFS : IsFrameSystem A B T e g) (hFS' : IsFrameSystem A B T' e' g')
    (hZ : IsHarmonicBasis A T e g h Z)
    (hdet : ∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0)
    (hZ' : IsHarmonicBasis A T' e' g' h Z')
    (hdet' : ∀ q, (laplacian (faces T') g' q + Z' q * (Z' q)ᵀ).det ≠ 0 ∧
      ((Z' q)ᵀ * Z' q).det ≠ 0) : value (faces T) g Z = value (faces T') g' Z' := by
  obtain ⟨S, eS, gS, hS, hfine, hfine'⟩ := exists_fine_frameSystem hA T T'
  obtain ⟨W, hW, hdetW⟩ := exists_isHarmonicBasis_of_frames h hA hS
  obtain ⟨f, hf, hcone, hrel⟩ := TorsionInvariance.exists_cochainMap hA hS hFS hfine
  obtain ⟨f', hf', hcone', hrel'⟩ := TorsionInvariance.exists_cochainMap hA hS hFS' hfine'
  exact (hZ.value_eq_of_cochainMap hA hFS hS hdet hW hdetW hf hcone hrel).symm.trans
    (hZ'.value_eq_of_cochainMap hA hFS' hS hdet' hW hdetW hf' hcone' hrel')

end IsReidemeisterTorsion

open IsReidemeisterTorsion

/-- **The torsion on a given triangulation.**  Let `A` be a flat connection on a closed connected
3-manifold, for a compact group of unitary matrices, and let `e`, `g` be a system of frames on any
triangulation `T`.  The number `t` is the torsion of `A` in the bases `h` of the cohomology exactly
when it is the torsion of the cochains of `T` for the harmonic cocycles of the classes `h`. -/
theorem isReidemeisterTorsion_iff_of_isFrameSystem {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
    {A : Connection (𝓡 3) M G} {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hB : IsInvariantInnerProduct G B) (hA : A.IsFlat) {k : ℕ → ℕ}
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)) {T : TriangulationB M}
    {e : Finset (Fin T.numVertices) → Fin r → M → Matrix (Fin n) (Fin n) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    (hFS : IsFrameSystem A B T e g) (t : ℝ) :
    IsReidemeisterTorsion A B h t ↔
      ∃ Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ, IsHarmonicBasis A T e g h Z ∧
        (∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        t = value (faces T) g Z := by
  constructor
  · rintro ⟨-, -, -, -, r', T', e', g', Z', hFS', hZ', hdet', rfl⟩
    obtain ⟨m, v, hv⟩ := hB.exists_basis
    have hA' := hasLocalFrames_of_isFlat hG hc hB hv hA
    obtain rfl := hFS.rank_eq_of_hasLocalFrames hA'
    obtain rfl := hFS'.rank_eq_of_hasLocalFrames hA'
    obtain ⟨Z, hZ, hdet⟩ := exists_isHarmonicBasis_of_frames h hA' hFS
    exact ⟨Z, hZ, hdet, hZ'.value_eq_of_closed hA' hFS' hFS hdet' hZ hdet⟩
  · rintro ⟨Z, hZ, hdet, ht⟩
    exact ⟨hG, hc, hB, hA, r, T, e, g, Z, hFS, hZ, hdet, ht⟩

end Gauge

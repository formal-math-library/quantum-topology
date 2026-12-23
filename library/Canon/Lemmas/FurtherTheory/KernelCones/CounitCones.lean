/-
The counit of convolution with a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.CounitAdjunction
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.FurtherTheory.KernelCones.Covers
import Canon.Lemmas.StatementNotions.EquivariantSheaf.KernelAdjoints.Convolution

/-!
# The counit of convolution with a cap

Convolution with the kernel `U[-1]{1}` is right adjoint to convolution with the kernel of a cap, and
the map from their composite to the diagonal induces the counit.  So the cones of the counit are
convolutions with the twisted sheaf of a crossing.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_adjunction_capKernel_convolution`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram DerivedCategory

namespace FurtherTheory.EquivariantSheaf

open CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The transform of the right adjoint of a cap sends flat coherent sheaves to degrees one and
two. -/
theorem isZero_homology_rightAdjointKernel_of_flat {L : (chartDiagram hn 2 w).Modules}
    (hL : isCoherentFlat (chartDiagram hn 2 w) L) (j : ℤ) (hj : j < 1 ∨ 1 + 1 < j) :
    IsZero ((homologyFunctor _ j).obj (((fourierMukai (chartDiagram hn 2 w)
      (chartDiagram hn' 2 w)).obj (rightAdjointKernel w hn hn' i)).obj
        ((singleFunctor _ 0).obj L))) := by
  by_cases h : j = 0
  · subst h
    exact isZero_homology_fourierMukai_shiftTwist_cupKernel w hn hn' i rfl
      (isZero_homology_fourierMukai_cupSheaf_of_flat hn' hn 2 w i L hL.1 hL.2 (by omega))
  · exact isZero_homology_fourierMukai_rightAdjointKernel w hn hn' i L hL.1 0 j (by omega)

/-- **The convolution with `U[-1]{1}` is right adjoint to that with a cap**, and the twisted sheaf of
a crossing gives the cones of the counit. -/
theorem exists_adjunction_capKernel_convolution :
    ∃ (hG : _) (hP : _)
      (adj : boundedCoherentRestrict ((convolution (chartDiagram hn 2 w) (chartDiagram hn' 2 w)
          (chartDiagram hn 2 w)).obj (capKernel w hn' hn i)) hG ⊣
        boundedCoherentRestrict ((convolution (chartDiagram hn 2 w) (chartDiagram hn 2 w)
          (chartDiagram hn' 2 w)).obj (rightAdjointKernel w hn hn' i)) hP),
      ∀ B, ∃ s t, Triangle.mk (Z := ((convolution (chartDiagram hn 2 w) (chartDiagram hn 2 w)
          (chartDiagram hn 2 w)).obj (twistedObject hn 2 w i)).obj B.obj)
        (adj.counit.app B).hom s t ∈ distTriang _ := by
  have hX := isPolynomialLocalization_chartDiagram hn 2 w
  have hY := isPolynomialLocalization_chartDiagram hn' 2 w
  have hG := isBoundedCoherent_capKernel w hn' hn i
  have hP := isBoundedCoherent_rightAdjointKernel w hn hn' i
  obtain ⟨η, g, δ, hT⟩ := exists_distTriang_rightAdjointKernel w hn hn' i
  obtain ⟨β, s, t, hC⟩ := exists_distTriang_counitCone w hn hn' i
  exact ⟨_, _, exists_adjunction_convolution_counit
    (fun K hK => isBoundedCoherent_convolution hn' 2 w hX hX hG hK)
    (fun K hK => isBoundedCoherent_convolution hn 2 w hX hY hP hK)
    (hasTwoDegreeCovers_convolution hn hn' 2 w hX hG (c := 0) fun L hL j hj =>
      isZero_homology_fourierMukai_capKernel w hn hn' i L hL.1 0 j (by omega))
    (hasTwoDegreeCovers_convolution hn hn 2 w hY hP fun L hL =>
      isZero_homology_rightAdjointKernel_of_flat w hn hn' i hL)
    (convolutionDiagonalSheafRightIso hn' 2 w _) (convolutionDiagonalSheafRightIso hn 2 w _) hT hC
    (isSplitEpi_kernelComp_map_app w hn hn' i hC) (isSplitEpi_kernelComp_obj_map w hn hn' i hC)⟩

end FurtherTheory.EquivariantSheaf

end

/-
The unit of convolution with a cap.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.AdjointTransforms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.DiagonalUnit
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.UnitKernels
import Canon.Lemmas.FurtherTheory.KernelCones.Covers
import Canon.Lemmas.StatementNotions.EquivariantSheaf.KernelAdjoints.Convolution

/-!
# The unit of convolution with a cap

Convolution with a shifted and twisted cup is left adjoint to convolution with the kernel of a cap,
and the map from the diagonal to their composite induces the unit.  So the cones of the unit are
convolutions with the shifted sheaf of a crossing.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_adjunction_convolution_capKernel`
-/

noncomputable section

open CategoryTheory Limits Pretriangulated AlgebraicGeometry GradedRingDiagram DerivedCategory

namespace FurtherTheory.EquivariantSheaf

open CautisKamnitzer

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (i : Fin (n + 1))

/-- The transform of the left adjoint of a cap sends flat coherent sheaves to degrees minus one and
zero. -/
theorem isZero_homology_leftAdjointKernel_of_flat {L : (chartDiagram hn 2 w).Modules}
    (hL : isCoherentFlat (chartDiagram hn 2 w) L) (j : ℤ) (hj : j < -1 ∨ -1 + 1 < j) :
    IsZero ((homologyFunctor _ j).obj (((fourierMukai (chartDiagram hn 2 w)
      (chartDiagram hn' 2 w)).obj (leftAdjointKernel w hn hn' i)).obj
        ((singleFunctor _ 0).obj L))) := by
  by_cases h : j = -2
  · subst h
    exact isZero_homology_fourierMukai_shiftTwist_cupKernel w hn hn' i rfl
      (isZero_homology_fourierMukai_cupSheaf_of_flat hn' hn 2 w i L hL.1 hL.2 (by omega))
  · exact isZero_homology_fourierMukai_leftAdjointKernel w hn hn' i L hL.1 0 j (by omega)

/-- **The convolution with the shifted and twisted cup is left adjoint to that with a cap**, and the
shifted sheaf of a crossing gives the cones of the unit. -/
theorem exists_adjunction_convolution_capKernel :
    ∃ (hP : _) (hG : _)
      (adj : boundedCoherentRestrict ((convolution (chartDiagram hn 2 w) (chartDiagram hn 2 w)
          (chartDiagram hn' 2 w)).obj (leftAdjointKernel w hn hn' i)) hP ⊣
        boundedCoherentRestrict ((convolution (chartDiagram hn 2 w) (chartDiagram hn' 2 w)
          (chartDiagram hn 2 w)).obj (capKernel w hn' hn i)) hG),
      ∀ B, ∃ s t, Triangle.mk (Z := ((convolution (chartDiagram hn 2 w) (chartDiagram hn 2 w)
          (chartDiagram hn 2 w)).obj ((crossingObject hn 2 w i)⟦(1 : ℤ)⟧)).obj B.obj)
        (adj.unit.app B).hom s t ∈ distTriang _ := by
  have hX := isPolynomialLocalization_chartDiagram hn 2 w
  have hY := isPolynomialLocalization_chartDiagram hn' 2 w
  have hG := isBoundedCoherent_capKernel w hn' hn i
  have hP := isBoundedCoherent_leftAdjointKernel w hn hn' i
  obtain ⟨k, ε, δ, hT⟩ := exists_distTriang_leftAdjointKernel w hn hn' i
  obtain ⟨σ, s, t, hC⟩ := exists_distTriang_leftUnit w hn hn' i
  exact ⟨_, _, exists_adjunction_convolution_unit
    (fun K hK => isBoundedCoherent_convolution hn' 2 w hX hX hG hK)
    (fun K hK => isBoundedCoherent_convolution hn 2 w hX hY hP hK)
    (hasTwoDegreeCovers_convolution hn hn' 2 w hX hG (c := 0) fun L hL j hj =>
      isZero_homology_fourierMukai_capKernel w hn hn' i L hL.1 0 j (by omega))
    (hasTwoDegreeCovers_convolution hn hn 2 w hY hP fun L hL =>
      isZero_homology_leftAdjointKernel_of_flat w hn hn' i hL)
    (convolutionDiagonalSheafRightIso hn' 2 w _) (convolutionDiagonalSheafRightIso hn 2 w _) hT hC
    (isSplitMono_leftUnit_conv_capKernel w hn hn' i hC)
    (isSplitMono_leftAdjointKernel_conv_leftUnit w hn hn' i hC)⟩

end FurtherTheory.EquivariantSheaf

end

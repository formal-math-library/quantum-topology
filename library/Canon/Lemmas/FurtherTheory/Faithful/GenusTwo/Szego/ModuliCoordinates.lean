/-
Homogeneous coordinates of the moduli space in genus two from Szegő kernels.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ExtendsConstants
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Curvature
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ModuliFrame

/-!
# Homogeneous coordinates of the moduli space in genus two

The moduli space of flat `SU(2)`-connections on a closed surface of genus two has four homogeneous
coordinates that depend smoothly on the marking.  Their ratios are the conjugates of values of the
determinant of the Szegő kernel.

## Main result

* `FurtherTheory.Faithful.exists_isProjectiveFamily_szego`
-/

open FlatConnection LowDimensionalTopology.TwistedHodge QuantumRep.SUn Filter Set Topology
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- **Homogeneous coordinates in genus two** that depend smoothly on the marking. -/
theorem exists_isProjectiveFamily_szego (Q : QuantumModuli 2 2 0) {T : Type}
    [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {h : T → SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : ∀ z, IsTeichmullerPoint (h z))
    (hs : ∀ x i j, ContDiff ℝ ∞ fun z => (markedGenerator (h z) x).1 i j) (z₀ : T) :
    ∃ (U : Set T) (x : Fin 3 → ℂ)
      (β : T → irreducibleModuli 2 2 0 → EuclideanSpace ℝ (Fin (moduliDim 2 2)) →L[ℝ] ℂ)
      (F : T → Q.Total → Fin 4 → ℂ), IsOpen U ∧ z₀ ∈ U ∧ IsProjectiveFamily Q hh U F ∧
        (∀ z ∈ U, ∃ m, Szego.IsTriple (markingHom (h z)) x m) ∧
        (∀ z ∈ U, ∀ y, IsSolutionAt Q 0 (spinorLocus (h z)) (szegoCoordinates (h z) x)
          (fun m => β z m) (F z) y) ∧
        ∀ z, IsHiggsForm Q (h z) (Subtype.val ⁻¹' (spinorLocus (h z))ᶜ)
          (fun ρ => szegoDiagonal (szegoKernel (markingHom (h z)) (surfaceHom ρ.1))) (β z) := by
  have := Tip.locallyConnectedSpace_moduli
  have := Tip.preconnectedSpace_irreducibleModuli
  have hpc := fun z => isProperCocompact_markingHom le_rfl (hh z)
  have hs' : ∀ z x i j, ContDiffAt ℝ ∞ (fun z => (markedGenerator (h z) x).1 i j) z :=
    fun z x i j => (hs x i j).contDiffAt
  obtain ⟨x, m, hx, -⟩ := Szego.exists_isTriple (finrank_differentials (hpc z₀)) countable_empty
  have hx' := Szego.eventually_isTriple (ι := fun z => markingHom (h z)) (hpc z₀) (fun γ i j =>
    (contDiffAt_markingHom le_rfl hh (hs' z₀) γ i j).continuousAt)
      (.of_forall fun z => finrank_differentials (hpc z)) hx
  choose β hβJ hβ using fun z => exists_higgsForm Q (h z) (hh z)
    (isHiggsField_szegoDiagonal le_rfl (hh z))
  have hhol : ∀ z, (∃ m, Szego.IsTriple (markingHom (h z)) x m) → IsHolomorphicData Q (h z) (hh z)
      (spinorLocus (h z)) (szegoCoordinates (h z) x) fun m => β z m := by
    let := Q.charted
    refine fun z ⟨m, hm⟩ => ⟨fun y hy i => ?_, fun y hy X => hβJ z y hy X⟩
    have hne : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
    refine Fin.cases (.const _) (fun k => ?_) i
    exact isHolomorphicFunctionAt_szegoDet Q (hh z) (hm.mem _) (hm.mem _)
      (fun γ => hm.moebius_ne (hne k) γ) hy
  obtain ⟨U, hU, hzU, F, hF, hFs⟩ := exists_isProjectiveFamily (Q := Q) Tip.dense_irreducibleModuli
    extendsConstants_genusTwo hh (b := (0 : Fin 4)) (D := fun z => spinorLocus (h z))
    (c := fun z => szegoCoordinates (h z) x) (β := fun z m => β z m)
    (hx'.mono fun z hz => ⟨hhol z hz,
      isRatioChart_szegoCoordinates Q (hh z) hz.choose_spec, dense_compl_spinorLocus Q (hh z)⟩)
    (exists_isFrameAt_szegoCoordinates Q hh hs' hβ
      (fun z m hm => hasBundleCurvature_szegoDiagonal Q (hh z) (hβ z) hm) hx')
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hx'
  exact ⟨U ∩ V, x, β, F, hU.inter hVo, ⟨hzU, hzV⟩, hF.mono inter_subset_left,
    fun z hz => hV z hz.2, fun z hz => hFs z hz.1, hβ⟩

end FurtherTheory.Faithful

end

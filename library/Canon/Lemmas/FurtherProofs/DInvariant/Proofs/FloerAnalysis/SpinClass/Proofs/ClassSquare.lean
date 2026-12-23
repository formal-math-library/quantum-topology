import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses

/-!
# The square of the differential on a class

At a generic path of an admissible diagram the differential of `CF⁺` squares to zero on the
generators of every `Spin^c` class at once, as classes of disks do not leave them.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 4.1.

## Main result

*
  `FurtherProofs.DInvariant.FloerAnalysis.SpinClass.holdsForGenericPath_levelDifferential_sq_spinGenerators`
  -/

open scoped Manifold ContDiff

open Set Function HeegaardFloer

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinClass

open _root_.FloerAnalysis

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **`∂⁺ ∂⁺ = 0` on every class** at a generic path. -/
theorem holdsForGenericPath_levelDifferential_sq_spinGenerators
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (hadm : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => ∀ (s : Manifold.VectorFieldClass (𝓡 3) M) v,
      levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.plus.levels
        (levelDifferential (fun x y : D.spinGenerators s => levelCount SymmetricProductSpace.mk
          (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
          (y.1 : D.SymProduct)) Flavour.plus.levels v) = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨U, hUo, hU, G, hG, hdense, hJ⟩ := AnalyticBridge.holdsForGenericPath_isRegular D hd
  refine ⟨U, hUo, hU, G, hG, hdense, fun J hmem s v => ?_⟩
  have hJ := hJ J hmem
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
  have hu := AnalyticBridge.levelInputs hJ hadm
    (MinusParity.parity_eq_zero MinusParity.systemInputs _ rfl (AnalyticBridge.data D hd) hJ.1 hJ.2)
  have h : DiscLevels.Inputs D.lower D.upper D.basepoint J.1 (D.spinGenerators s) :=
    { off := hu.off
      finite := fun x _ y _ n => hu.finite x trivial y trivial n
      nonneg := hu.nonneg
      even := hu.even
      parity_eq_zero := fun x _ => hu.parity_eq_zero x trivial
      closed := fun x y hx hc => (mem_spinGenerators_iff_joined D hx).2 hc }
  exact AnalyticBridge.levelMap_sq_eq_zero h Flavour.plus
    (FlavourLevels.isSummable_hat_plus fun x y _ hn => DiscLevels.count_of_neg x.1 y.1 hn).2 v

end FurtherProofs.DInvariant.FloerAnalysis.SpinClass

/-
The skein algebra of a marked surface that need not be compact, and its irreducible diagrams.
-/
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.MarkedSurface.Basis.Assembly
import Canon.Lemmas.MarkedSurface.DiskTangle.Main
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Moves.Invariance
import Canon.Lemmas.MarkedSurface.StateSum.Exists
import Canon.Lemmas.MarkedSurface.StateSum.SimpleReduction
import Canon.Lemmas.FurtherNotions.OpenSurface.Fragmentation

/-!
# Irreducible diagrams on a surface that need not be compact

* `FurtherNotions.OpenSurface.exists_linearMap_stateModule`: the linear map from the skein algebra to
  the free module on the isotopy classes of irreducible diagrams, as for compact surfaces
  (`MarkedSurface.exists_linearMap_stateModule`).
-/

open MarkedSurface
open scoped Manifold ContDiff

namespace FurtherNotions.OpenSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [T2Space S]
  [SecondCountableTopology S] [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}

/-- On a marked surface no connected component of which is a sphere with exactly one marked point,
there is a linear map from the skein algebra to the free `ℤ`-module on the ambient isotopy classes
of the irreducible diagrams which sends the class of every irreducible diagram to the basis vector
of that diagram. -/
theorem exists_linearMap_stateModule (hSM : IsMarkedSurface I S M)
    (hS : ∀ x : S,
      Nonempty (connectedComponent x ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        (connectedComponent x ∩ M).ncard ≠ 1) :
    ∃ Φ : SkeinAlgebra M →ₗ[ℤ] StateModule M,
      ∀ (K : Set S) (h : IsIrreducible M K), Φ (SkeinAlgebra.mk M K) = StateModule.of M h := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ hSM.1
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
  obtain ⟨N, hN⟩ := exists_isStateSum hSM hS
  have hM : M.Finite := hSM.finite
  obtain ⟨Φ, hΦ⟩ := hN.exists_linearMap hM.isClosed
    (fun K L hK hL => by
      obtain ⟨L', hLL', hKL'⟩ := exists_ambientIsotopic_inGeneralPosition hM hK hL
      exact ⟨L', hLL', hKL'.1, hKL'.2⟩)
    (fun K L L' hK hL hLL' hKL hKL' hu hu' => hN.union_eq_of_forall_simple hM
      (fun K L L' hK hL hLL' hKL hKL' => union_eq_of_simple_of
        (fun hL h hc h0 hfix _ hW hMW => exists_chain_isCrosscutMove hM hL h hc h0 hfix hW hMW)
        (fun hK hL hKL => hN.exists_isOpen_forall_chain_union_eq hM hK hL hKL)
        (fun hK _ _ hΛ hchain h0 hn => hN.union_eq_of_chain hM hK hΛ hchain h0 hn)
        hK hL hLL' hKL hKL')
      hK hL hLL' ⟨hKL, hu⟩ ⟨hKL', hu'⟩)
    (fun K L L' hK _ hL' hKL hu h => hN.union_loop hSM hK hL' hKL hu h)
    (fun K L L' p hK _ hL' hKL hu h => hN.union_puncture hSM hK hL' hKL hu h)
    (fun K L hK _ hKL hu h => hN.union_monogon hSM hK hKL hu h)
  exact ⟨Φ, fun K h => (hΦ K h.1).trans (hN.irreducible K h)⟩

end FurtherNotions.OpenSurface

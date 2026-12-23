import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Invariant.Proofs.Clause
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.CorrectionTerm.Proofs.TowerBottoms

/-!
# Non-vanishing on one diagram

If the plus homology of a torsion structure is not zero on one admitted diagram at generic paths,
it is not zero on every admitted diagram of the structure, by invariance.  It is not zero where
the folded complex has more cycles than boundaries, since the index of `U` on it is the
difference.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.eq_finrank_of_subsingleton_plus`: zero
  homology is folded exact.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.holdsForGenericPath_exists_ne_zero`: the
  transfer. -/

open scoped Manifold ContDiff Polynomial

open Set Function Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.FlavourLevels

open HeegaardFloer.AnalyticDiagram (holdsForGenericPath_mono)

open FloerAnalysis.AnalyticBridge (pointed data)

open FloerTheory.AbsoluteGrading FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory

/-- Where the plus homology is zero the folded cycles are the folded boundaries. -/
theorem eq_finrank_of_subsingleton_plus {K G : Type*} [Field K] [Finite G] {c : G → G → ℤ → K}
    {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    [Subsingleton (levelHomology c Flavour.plus.levels)] :
    finrank K (LinearMap.ker (foldedDifferential c)) =
      finrank K (LinearMap.range (foldedDifferential c)) := by
  let : Module K (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : K →+* K[X])
  have : IsScalarTower K K[X] (levelHomology c Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  have h := (LargeSurgery.hasFiniteIndex_and_index_eq_folded H hsq).2
  have h0 : (plusVariable c).index = 0 := by
    simp [LinearMap.index, finrank_zero_of_subsingleton]
  omega

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The transfer**: if the plus homology of a torsion structure is not zero at generic paths of
one admitted diagram, it is not zero at those of every admitted diagram. -/
theorem holdsForGenericPath_exists_ne_zero {δ : PointedDegree} (hδ : IsMoveDegree δ)
    (hs : HasTorsionChernClass o s) (D E : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (hd' : 0 < E.genus + 1 - 1) (hD : D.IsAdmissibleFor .plus s)
    (hE : E.IsAdmissibleFor .plus s)
    (hne : E.HoldsForGenericPath fun J : E.StructurePath =>
      ∃ h : E.homology J .plus (E.spinGenerators s), h ≠ 0) :
    D.HoldsForGenericPath fun J : D.StructurePath =>
      ∃ h : D.homology J .plus (D.spinGenerators s), h ≠ 0 := by
  classical
  let deg : DegreeFamily := fun _ _ _ _ _ _ _ A x =>
    if h : 0 < A.genus + 1 - 1 then δ (pointed A h) x else 0
  have hdeg : ∀ (A : AnalyticDiagram o) (h : 0 < A.genus + 1 - 1) x,
      IsTorsionAt (pointed A h) x → deg A x = δ (pointed A h) x := fun A h x _ => dif_pos h
  have hΦ : o.Preserves o (Diffeomorph.refl (𝓡 3) Y ∞) := o.preserves_diffeomorph_refl
  have hcar : IsCarriedBy (Diffeomorph.refl (𝓡 3) Y ∞) s s := CorrectionTerm.isCarriedBy_refl s
  refine holdsForGenericPath_mono (holdsForGenericPath_exists_equiv_hasPlusDegree_iff hδ hΦ hcar hs
    D E hd hd' (hdeg D hd) (hdeg E hd') hD hE) fun J hJ => ?_
  obtain ⟨J', ⟨φ, -⟩, h, hh⟩ := exists_path E (holdsForGenericPath_and E hJ hne)
  exact ⟨φ.symm h, fun h0 => hh (φ.symm.map_eq_zero_iff.1 h0)⟩

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end

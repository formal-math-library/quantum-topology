import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.LevelStabilisation
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageClassClosed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageSpinSets
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageSurface

/-!
# Stabilisations between strongly admissible stages

A diagram with analytic data over a stage has, by the identification of the surfaces, the homology
of the stage in every flavour on the generators of a `Spin^c` structure for which the stage is
strongly admissible.  A bend stabilises next to the basepoint and keeps the structure of every
generator, so diagrams over the two stages of a bend step have isomorphic homology modulo two for
generic paths (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 10.2).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.IsDiagramOverStage.areLevelEquivalentOn`: a diagram and
  the stage under it.
* `FurtherProofs.DInvariant.HeegaardFloer.holdsForGenericPath_homology_equiv_of_isBendStep`:
  diagrams at a bend. -/

open scoped Manifold ContDiff Polynomial

open Set Function FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.MOV
  FurtherProofs.DInvariant.FloerAnalysis.MOV FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

variable {M : Canon.ClosedOrientedManifold 3}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The generators of a structure follow the identification with the stage. -/
theorem IsDiagramOverStage.isImageSet_spinSet (h : IsDiagramOverStage X A)
    (hd : 0 < X.genus + 1 - 1)
    {e : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (pointed X hd).Surface}
    (he : ∀ a, X.inclusion (e a) = A.map a) :
    IsImageSet e (A.spinSet s) (X.spinGenerators s : Set (pointed X hd).Generator) := by
  intro hdd x y q hx hy
  refine (h.mem_spinGenerators_iff (x := y) (y := x) hy.symm hx.symm (finCongr hdd).symm
    fun k => ?_).symm
  exact ((he _).trans (congrArg (fun i => A.map (q i)) ((finCongr hdd).apply_symm_apply k))).symm

/-- The generators of a strongly admissible structure of a diagram over a stage have a strong
domain antichain. -/
theorem IsDiagramOverStage.hasStrongDomainAntichain (h : IsDiagramOverStage X A)
    (hA : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hd : 0 < X.genus + 1 - 1) :
    HasStrongDomainAntichain (pointed X hd) (X.spinGenerators s) :=
  AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
    (((h.isAdmissibleFor_iff hA.1).2 (hA.isAdmissibleFor .infinity)).1 trivial)
    (AnalyticBridge.hasIndexPairing X (subset_refl _))

variable [ConnectedSpace M.carrier]

/-- **A diagram over a strongly admissible stage has the homology of the stage** on the generators
of the structure, and the set of the stage has a strong domain antichain. -/
theorem IsDiagramOverStage.areLevelEquivalentOn (h : IsDiagramOverStage X A)
    (hA : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hd : 0 < X.genus + 1 - 1) :
    HasStrongDomainAntichain A.diagram (A.spinSet s) ∧
      ∀ f, AreLevelEquivalentOn f A.diagram (A.spinSet s) (pointed X hd) (X.spinGenerators s) := by
  obtain ⟨φ, hφ, he⟩ := h.exists_pointedDiffeomorphism hA.1 hd
  have himg := h.isImageSet_spinSet (s := s) hd (e := φ.symm) fun a =>
    (he (φ.symm a)).symm.trans (congrArg A.map (φ.apply_symm_apply a))
  have hX := h.hasStrongDomainAntichain hA hd
  have hA' := hX.of_isImageSet (isPointedDiffeomorphism_symm hφ) himg
  exact ⟨hA', fun f => areLevelEquivalentOn_of_isPointedDiffeomorphism A.k_eq_one φ.symm
    (isPointedDiffeomorphism_symm hφ) (Stage.isClassClosed_spinSet hA.1 s)
    (isClassClosed_spinGenerators hd s) hA' hX himg f⟩

omit [ConnectedSpace M.carrier] in
/-- Sets with isomorphic homology at regular paths give isomorphic homologies of the diagrams for
generic paths. -/
theorem holdsForGenericPath_homology_equiv_of_areLevelEquivalentOn {f : Flavour}
    {G : Set X.Generator} {G' : Set Y.Generator} {hd : 0 < X.genus + 1 - 1}
    {hd' : 0 < Y.genus + 1 - 1}
    (h : AreLevelEquivalentOn f (pointed X hd) G (pointed Y hd') G') :
    X.HoldsForGenericPath fun J => Y.HoldsForGenericPath fun J' =>
      Nonempty (X.homology J f G ≃ₗ[(ZMod 2)[X]] Y.homology J' f G') :=
  AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_isRegular X hd)
    fun J hJ => AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_isRegular Y hd') fun J' hJ' =>
        h (data X hd) (data Y hd') J J' hJ hJ' (0 : Fin 1) (0 : Fin 1)

/-- **At a bend between strongly admissible stages the homology modulo two is unchanged**, in
both orders, for diagrams with analytic data over the two stages. -/
theorem holdsForGenericPath_homology_equiv_of_isBendStep (hX : IsDiagramOverStage X A)
    (hY : IsDiagramOverStage Y B)
    (hA : A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hB : B.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (hAB : Stage.IsBendStep A B) (f : Flavour) :
    (X.HoldsForGenericPath fun J => Y.HoldsForGenericPath fun J' =>
      Nonempty (X.homology J f (X.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        Y.homology J' f (Y.spinGenerators s))) ∧
    (Y.HoldsForGenericPath fun J' => X.HoldsForGenericPath fun J =>
      Nonempty (Y.homology J' f (Y.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
        X.homology J f (X.spinGenerators s))) := by
  have hdX : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  have hdY : 0 < Y.genus + 1 - 1 := by have := hY.genus_pos; omega
  obtain ⟨hAs, hAX⟩ := hX.areLevelEquivalentOn hA hdX
  obtain ⟨hBs, hBY⟩ := hY.areLevelEquivalentOn hB hdY
  obtain ⟨q, g, hg, hw, hq, hsets⟩ := hAB.exists_isStabilisedSet_spinSet hA.1
  have hρ := isCountRelation_levelIso f
  have hAB' := areLevelEquivalentOn_of_isStabilisationMap A.k_eq_one hA.2.1 hg hw.symm hq
    (Stage.isClassClosed_spinSet hA.1 s) (Stage.isClassClosed_spinSet hB.1 s) (hsets s) hAs hBs f
  have hXY := ((hAX f).symm hρ).trans hρ (by rw [A.k_eq_one]; exact one_pos)
    (hAB'.trans hρ (by rw [B.k_eq_one]; exact one_pos) (hBY f))
  exact ⟨holdsForGenericPath_homology_equiv_of_areLevelEquivalentOn hXY,
    holdsForGenericPath_homology_equiv_of_areLevelEquivalentOn (hXY.symm hρ)⟩

end FurtherProofs.DInvariant.HeegaardFloer

end

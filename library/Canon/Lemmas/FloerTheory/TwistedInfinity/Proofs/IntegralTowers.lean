/-
Lemmas only: one tower of signed counts on each part of a diagram of a rational homology sphere.
-/
import Canon.Lemmas.FloerTheory.InfinityLarge.Field.Proofs.Towers
import Canon.Lemmas.FloerTheory.InfinityPrime.Proofs.FrameLaws
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.SignedHat

/-!
# One tower on each part of a rational homology sphere

A part of a pointed diagram of a rational homology sphere lies over one structure, so its signed
counts of all multiplicities have the homology `ℤ[T, T⁻¹]`, for every system of orientations.

## Main result

* `FloerTheory.TwistedInfinity.holdsForGenericPath_tower`
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.TorsionNonvanishing
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FloerTheory.TwistedInfinity

section Stages

variable {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- One generic path serves all systems of orientations. -/
theorem nonempty_integralHomology_equiv_laurent
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} (hg : 0 < X.genus) :
    X.HoldsForGenericPath fun J => ∀ or : X.Orientations,
      Nonempty (X.integralHomology or J .infinity (X.spinGenerators s) ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) := by
  have hX := RationalGrading.isAdmissibleFor hM X .infinity s
  have hT : HasInfinityTowers (_root_.Manifold.Orientation.ofOther M.orientation) s :=
    InfinityLarge.hasInfinityTowers_of_signedTriangles
      (fun _ hq _ {_} _ _ _ _ _ {_} F => InfinityPrime.hasSignedTriangles F hq)
      (M := { carrier := M.carrier
              orientation := _root_.Manifold.Orientation.ofOther M.orientation }) hM s
  obtain ⟨m, P, P', hP, hP', hm⟩ := exists_match hg hg hX hX
  refine AnalyticDiagram.holdsForGenericPath_mono hP fun J hJ or => ?_
  obtain ⟨J', hJ', ⟨e'⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and hP' (hT X hg (m or)))
  obtain ⟨e⟩ := hm J J' hJ hJ' or
  exact ⟨e.trans e'⟩

/-- The same at every system of orientations for tamed paths. -/
theorem nonempty_tamedCount_equiv_laurent
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    {X : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
    (hd : 0 < X.genus + 1 - 1) :
    X.HoldsForGenericPath fun J => ∀ õ : TamedOrientations (pointed X hd),
      Nonempty (levelHomology (tamedCount õ (0 : Fin 1) J (X.spinGenerators s))
        Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) := by
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular X hd)
    (nonempty_integralHomology_equiv_laurent (s := s) hM (by omega))) fun J ⟨hJ, h0⟩ õ => ?_
  have hT : {J | (AnalyticBridge.data X hd).IsPath J} ⊆
      {J | Orientation.IsTamedPath (torus (range ∘ X.lower)) (torus (range ∘ X.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := AnalyticBridge.data X hd) hJ
  have hanti := AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hd := hd)
    ((RationalGrading.isAdmissibleFor hM X .hat s).2 (show (-1 : ℤ) ≠ 0 by norm_num))
    (AnalyticBridge.hasIndexPairing X (subset_refl (X.spinGenerators s)))
  have e := integralHomology_eq_tamedCount (f := .infinity) (FarFloer.Signs.restrictPaths õ hT) õ
    (fun _ _ _ _ _ _ _ _ _ => rfl) hJ hanti
  exact e ▸ h0 (FarFloer.Signs.restrictPaths õ hT)

/-- The same for stages. -/
theorem nonempty_tamedCount_equiv_laurent_stage
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier) {A : Stage M} (hA : IsSide A.side)
    (Δ : AnalyticData A.diagram) :
    Δ.HoldsForGenericPath fun J => ∀ (os : TamedOrientations A.diagram) i,
      Nonempty (levelHomology (tamedCount os i J (A.spinSet s)) Flavour.infinity.levels ≃ₗ[ℤ[X]]
        ℤ[T;T⁻¹]) := by
  obtain ⟨X, hXA⟩ := exists_isDiagramOverStage A hA
  have hd : 0 < X.genus + 1 - 1 := by have := hXA.genus_pos; omega
  obtain ⟨-, ⟨μ, -, hμ⟩, -⟩ := signedMatched_stageEnds (s := s)
    (RationalGrading.isAdmissibleFor hM X .infinity s) hXA hd
  obtain ⟨G, G', ⟨U, hU, hUd, hG⟩, hG', e⟩ := hμ Δ (AnalyticBridge.data X hd)
  obtain ⟨K, hK, hK0⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_of_data X hd hG')
      (nonempty_tamedCount_equiv_laurent hM hd))
  refine ⟨U, hU, hUd, fun J hJ os i => ?_⟩
  obtain ⟨f⟩ := e J.1 K (hG J hJ) hK i (0 : Fin 1) os
  obtain ⟨f'⟩ := hK0 (μ os)
  exact ⟨f.trans f'⟩

end Stages

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : _root_.Manifold.Orientation (𝓡 3) Y}

/-- **One tower on each part**: on a pointed diagram of a rational homology sphere, at generic
paths, the signed counts on each part have the homology `ℤ[T, T⁻¹]`, for every system of
orientations. -/
theorem holdsForGenericPath_tower (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {P : PointedDiagram} (hk : P.k = 1) (hP : P.IsDiagramOf o) (Δ : AnalyticData P) :
    Δ.HoldsForGenericPath fun J => ∀ (x : P.Generator) (os : TamedOrientations P) i,
      Nonempty (levelHomology (tamedCount os i J (part P x)) Flavour.infinity.levels ≃ₗ[ℤ[X]]
        ℤ[T;T⁻¹]) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  obtain ⟨A, hA, rfl⟩ : ∃ A : Stage M, IsSide A.side ∧ A.diagram = P := by
    obtain ⟨H₁, H₂, ι, hι⟩ := hP
    have hc := hι.complexStructure
    exact ⟨Stage.ofDiagram hk hι, BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff
      hc.isEmbedding hc.injective_mfderiv hc.range_eq, rfl⟩
  have := A.diagram.finite_generator
  refine Δ.holdsForGenericPath_forall fun x => ?_
  obtain ⟨s, hs, -⟩ := Stage.existsUnique_mem_spinSet hA x
  rw [part_eq_spinSet hA hs]
  exact nonempty_tamedCount_equiv_laurent_stage hY hA Δ

end FloerTheory.TwistedInfinity

end

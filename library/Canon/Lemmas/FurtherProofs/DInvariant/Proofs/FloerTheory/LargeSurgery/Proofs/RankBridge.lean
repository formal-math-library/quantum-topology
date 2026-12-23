import Canon.Lemmas.FloerTheory.LargeSurgery.FoldedRank
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.TotalIndex.Proofs.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.VanishingDifferential

/-!
# The number of towers from one diagram

On a diagram of positive genus of a rational homology sphere the generators have a relative
grading by the integers.  So at a generic path the plus complex of all generators computes the
total plus group and the index of `U` on it is the dimension of its folded homology.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.isAdmissible_of_isRationalHomologySphere`: such
  diagrams are admissible.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.holdsForGenericPath_infinity_sq`: the square on
  `CF^∞`.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.holdsForGenericPath_towerCount_eq_folded`: the
  number from the diagram. -/

open scoped Manifold ContDiff Polynomial

open Set Module HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- A diagram of a rational homology sphere has no periodic domain. -/
theorem isAdmissible_of_isRationalHomologySphere
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) :
    D.IsAdmissible := fun φ hφ _ y hy => by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  exact Diag.eq_zero_of_forall_isNull (Diag.isNull_of_isRationalHomologySphere hY)
    D.isDiagram.isPointed (Set.mem_singleton _) hφ y hy

/-- The folded differential squares to zero when that of `CF^∞` does. -/
theorem foldedDifferential_sq {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0) (v : G →₀ R) :
    foldedDifferential c (foldedDifferential c v) = 0 := by
  rw [← fold_lift (M := M) 0 v, ← mapDomain_fst_levelDifferential H,
    ← mapDomain_fst_levelDifferential H, hsq, map_zero]

/-- The differential of `CF^∞` of a graded complex squares to zero when that of `CF⁺` does. -/
theorem infinity_sq_of_plus {R : Type*} [CommRing R] {G : Type*} [Finite G]
    {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0)
    (v : G × Flavour.infinity.levels →₀ R) :
    levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0 := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddAbove
  -- in high degrees the square is seen in the plus complex
  have high : ∀ u : G × Flavour.infinity.levels →₀ R,
      u ∈ Finsupp.supported R R
        {q : G × Flavour.infinity.levels | levelDegree M q ∈ Ici (m + 2)} →
      levelDifferential c Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels u) = 0 := by
    intro u hsupp
    have h₁ := lowersByOne_mem (H.lowersByOne Flavour.infinity.levels) hsupp
    have h₂ := lowersByOne_mem (H.lowersByOne Flavour.infinity.levels)
      (s := Ici (m + 1)) (Finsupp.supported_mono (fun q hq => by
        simp only [mem_ofPred_eq, mem_Ici] at hq ⊢; omega) h₁)
    refine eq_zero_of_projection (M := M) (fun x => hm ⟨x, rfl⟩) (Finsupp.supported_mono
      (fun q hq => by simp only [mem_ofPred_eq, mem_Ici] at hq ⊢; omega) h₂) ?_
    rw [projection_differential H, projection_differential H, hsq]
  have hF : ∀ u : G × Flavour.infinity.levels →₀ R,
      Finsupp.mapDomain Prod.fst (levelDifferential c Flavour.infinity.levels u) =
        foldedDifferential c (Finsupp.mapDomain Prod.fst u) := fun u => by
    first
    | exact mapDomain_fst_levelDifferential H u
    | exact mapDomain_fst_levelDifferential H
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | single p r =>
    -- move the generator so far up that its square is seen in the plus complex
    obtain ⟨k, hk⟩ : ∃ k : ℤ, m + 2 ≤ M p.1 + 2 * ((p.2 : ℤ) + k) :=
      ⟨max 0 (m + 2 - (M p.1 + 2 * (p.2 : ℤ))), by omega⟩
    have hsupp : Finsupp.single
        ((p.1, ⟨(p.2 : ℤ) + k, trivial⟩) : G × Flavour.infinity.levels) r ∈
        Finsupp.supported R R
          {q : G × Flavour.infinity.levels | levelDegree M q ∈ Ici (m + 2)} :=
      Finsupp.single_mem_supported R r (by
        simp only [mem_ofPred_eq, levelDegree, mem_Ici]
        omega)
    have hfold : foldedDifferential c (foldedDifferential c (Finsupp.single p.1 r)) = 0 := by
      have h := hF (levelDifferential c Flavour.infinity.levels (Finsupp.single
        ((p.1, ⟨(p.2 : ℤ) + k, trivial⟩) : G × Flavour.infinity.levels) r))
      rw [high _ hsupp, Finsupp.mapDomain_zero, hF, Finsupp.mapDomain_single] at h
      exact h.symm
    -- the square is homogeneous, so it is determined by its folding
    have g₀ : Finsupp.single p r ∈ Finsupp.supported R R
        {q : G × Flavour.infinity.levels | levelDegree M q ∈ ({levelDegree M p} : Set ℤ)} :=
      Finsupp.single_mem_supported R r (by simp)
    have g₁ := lowersByOne_mem (H.lowersByOne Flavour.infinity.levels) g₀
    have g₂ := lowersByOne_mem (H.lowersByOne Flavour.infinity.levels)
      (s := {levelDegree M p - 1}) (Finsupp.supported_mono (fun q hq => by
        simp only [mem_ofPred_eq, mem_singleton_iff] at hq ⊢; omega) g₁)
    have g₃ : levelDifferential c Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels (Finsupp.single p r)) ∈
        Finsupp.supported R R
          {q : G × Flavour.infinity.levels | levelDegree M q = levelDegree M p - 2} :=
      Finsupp.supported_mono (fun q hq => by
        simp only [mem_ofPred_eq, mem_singleton_iff] at hq ⊢; omega) g₂
    have hinj : InjOn (Prod.fst : G × Flavour.infinity.levels → G)
        {q : G × Flavour.infinity.levels | levelDegree M q = levelDegree M p - 2} := by
      intro q hq q' hq' e
      simp only [mem_ofPred_eq, levelDegree] at hq hq'
      rw [e] at hq
      exact Prod.ext e (Subtype.ext (by omega))
    have he : Finsupp.mapDomain Prod.fst (levelDifferential c Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels (Finsupp.single p r))) = 0 := by
      rw [hF, hF, Finsupp.mapDomain_single]
      exact hfold
    exact Finsupp.mapDomain_injOn _ hinj ((Finsupp.mem_supported R _).1 g₃) (by simp)
      (he.trans Finsupp.mapDomain_zero.symm)

omit [CompactSpace Y] in
/-- **`∂∞ ∂∞ = 0`** at a generic path, on generators that classes of disks do not leave. -/
theorem holdsForGenericPath_infinity_sq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) (G : Set D.Generator)
    (hG : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) → (x ∈ G ↔ y ∈ G)) :
    D.HoldsForGenericPath fun J => ∀ v,
      levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          Flavour.infinity.levels
        (levelDifferential (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          Flavour.infinity.levels v) = 0 := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  obtain ⟨U, hUo, hU, S, hS, hSd, hP⟩ := AnalyticBridge.holdsForGenericPath_of_data D hd
    (hasSquareZeroOn_of_isAdmissible MinusParity.systemInputs rfl
      (RationalGrading.isAdmissible_pointed hY D hd) hG
      (AnalyticBridge.data D hd) (0 : Fin 1))
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  exact infinity_sq_of_plus (isGradedBy_levelCount J.1 (hM G)
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg G)) (hP J hJ)

omit [CompactSpace Y] in
/-- No disk is counted between generators with different labels when joined ones have equal
labels. -/
theorem levelCount_eq_zero_of_label_ne {ι : Type*} {D : AnalyticDiagram o} {lab : D.Generator → ι}
    (hlab : ∀ x y : D.Generator, Nonempty (WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) → lab x = lab y)
    (J : D.StructurePath) {x y : D.Generator} (hne : lab x ≠ lab y) (n : ℤ) :
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (x : D.SymProduct) (y : D.SymProduct) n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J (fun φ _ => hne (hlab x y ⟨φ⟩)) _

/-- **The number of towers is the dimension of the folded homology of all generators.** -/
theorem holdsForGenericPath_towerCount_eq_folded
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (D : AnalyticDiagram o) (hg : 0 < D.genus) :
    D.HoldsForGenericPath fun J =>
      (∀ v, foldedDifferential (fun x y : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
            (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (foldedDifferential (fun x y : (univ : Set D.Generator) =>
          levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
            (x.1 : D.SymProduct) (y.1 : D.SymProduct)) v) = 0) ∧
      towerCount { carrier := Y, orientation := o } +
          finrank (ZMod 2) (LinearMap.range (foldedDifferential
            fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) =
        finrank (ZMod 2) (LinearMap.ker (foldedDifferential
            fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
              (range ∘ D.lower) (range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
              (y.1 : D.SymProduct))) := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have hA := isAdmissible_of_isRationalHomologySphere hY D
  obtain ⟨V, hV⟩ := exists_totalPlus o
  have hgen := holdsForGenericPath_totalPlus plusMoveInputs
    (hasPlusSquareZero MinusParity.systemInputs) (moves_connect_pointed_diagrams_proved o).2.2
    hV D hA
  obtain ⟨U, hUo, hU, S, hS, hSd, hP⟩ := holdsForGenericPath_and D hgen
    (holdsForGenericPath_infinity_sq hY D hg univ fun _ _ _ => iff_of_true trivial trivial)
  refine ⟨U, hUo, hU, S, hS, hSd, fun J hJ => ?_⟩
  obtain ⟨⟨e⟩, hsq⟩ := hP J hJ
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have H := isGradedBy_levelCount J.1 (hM univ)
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg univ)
  refine ⟨foldedDifferential_sq H hsq, ?_⟩
  obtain ⟨E, hE, hP'⟩ := hV
  have hV' : IsTotalPlusHomology o (D.homology J.1 .plus univ) := by
    obtain ⟨U', hU'o, hU', S', hS', hS'd, hP''⟩ := hP'
    exact ⟨E, hE, U', hU'o, hU', S', hS', hS'd, fun J' hJ' =>
      (hP'' J' hJ').map fun f => f.trans e.symm⟩
  rw [towerCount_eq hV', variableIndex]
  set c := fun x y : (univ : Set D.Generator) => levelCount SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint J.1 (x.1 : D.SymProduct) (y.1 : D.SymProduct)
  let : Module (ZMod 2) (levelHomology c Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] (levelHomology c Flavour.plus.levels) :=
    .of_algebraMap_smul fun _ _ => rfl
  exact (hasFiniteIndex_and_index_eq_folded H (foldedDifferential_sq H hsq)).2

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end

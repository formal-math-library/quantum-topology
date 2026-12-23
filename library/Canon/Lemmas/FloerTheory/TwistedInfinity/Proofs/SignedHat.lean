/-
Lemmas only: the signed hat complex is exact on parts of a large period.
-/
import Canon.FloerAnalysis.MovesConnectDiagrams.Proofs
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StageEnds
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.PartClasses
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.SpinDegrees
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Proofs.Unique
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram

/-!
# Signed hat complexes on parts of a large period

A fixed diagram of a manifold has finitely many generators.  A part of another diagram lies over one
structure, which determines the degrees of its generators over themselves.  So if these are not
all zero and large, the fixed diagram has no generator of that structure, and by the invariance of
Floer homology the hat complex of the part is exact over the integers, for every system of
orientations.

## Main results

* `FloerTheory.TwistedInfinity.exists_forall_subsingleton_hat`: the bound of a manifold.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FloerTheory.TorsionNonvanishing
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {M : Canon.ClosedOrientedManifold 3}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- A stage with an admissible diagram admits the flavour hat for every structure. -/
theorem isAdmissibleFor_hat {A : Stage M} (hA : IsSide A.side) (ha : A.diagram.IsAdmissible) :
    A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .hat s := by
  refine ⟨hA, fun h => absurd h (show (-1 : ℤ) ≠ 0 by norm_num), fun _ m => ?_⟩
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  refine SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram ?_ s
  have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
    (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 ha
  rwa [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq,
    show range A.diagram.w = {A.diagram.w m} from Subset.antisymm
      (range_subset_iff.2 fun m' => congrArg A.diagram.w (hs.elim m' m))
      (singleton_subset_iff.2 (mem_range_self _)), image_singleton] at key

variable [ConnectedSpace M.carrier]

/-- Without generators there is no homology. -/
theorem subsingleton_levelHomology {R G : Type*} [CommRing R] [IsEmpty G] (c : G → G → ℤ → R)
    (L : Set ℤ) : Subsingleton (levelHomology c L) := by
  refine ⟨fun v w => ?_⟩
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact congrArg _ (Subtype.ext (Subsingleton.elim (α := G × L →₀ R) v w))

/-- **No generators, no homology**: where one diagram has no generator of a structure, every diagram
has no hat homology over the integers. -/
theorem subsingleton_integralHomology_hat
    {X X' : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
    (hg : 0 < X.genus) (hg' : 0 < X'.genus) (hX : X.IsAdmissibleFor .hat s)
    (hX' : X'.IsAdmissibleFor .hat s) (h : X'.spinGenerators s = ∅) :
    X.HoldsForGenericPath fun J => ∀ or : X.Orientations,
      Subsingleton (X.integralHomology or J .hat (X.spinGenerators s)) := by
  obtain ⟨m, P, P', hP, hP', hm⟩ := exists_match hg hg' hX hX'
  obtain ⟨J', hJ'⟩ := AnalyticBridge.exists_of_holdsForGenericPath hP'
  refine AnalyticDiagram.holdsForGenericPath_mono hP fun J hJ or => ?_
  obtain ⟨f⟩ := hm J J' hJ hJ' or
  have : IsEmpty (X'.spinGenerators s) := by rw [h]; infer_instance
  have : Subsingleton (X'.integralHomology (m or) J' .hat (X'.spinGenerators s)) :=
    subsingleton_levelHomology (G := X'.spinGenerators s) _ _
  exact f.injective.subsingleton

/-- The same at every system of orientations for tamed paths. -/
theorem subsingleton_tamedCount_hat
    {X X' : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
    (hd : 0 < X.genus + 1 - 1) (hd' : 0 < X'.genus + 1 - 1) (hX : X.IsAdmissibleFor .hat s)
    (hX' : X'.IsAdmissibleFor .hat s) (h : X'.spinGenerators s = ∅) :
    X.HoldsForGenericPath fun J => ∀ õ : TamedOrientations (pointed X hd),
      Subsingleton (levelHomology (tamedCount õ (0 : Fin 1) J (X.spinGenerators s))
        Flavour.hat.levels) := by
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (AnalyticBridge.holdsForGenericPath_isRegular X hd)
    (subsingleton_integralHomology_hat (by omega) (by omega) hX hX' h)) fun J ⟨hJ, h0⟩ õ => ?_
  have hT : {J | (AnalyticBridge.data X hd).IsPath J} ⊆
      {J | Orientation.IsTamedPath (torus (range ∘ X.lower)) (torus (range ∘ X.upper)) J} :=
    fun _ hJ => FarFloer.Signs.isTamedPath_of_isPath (A := AnalyticBridge.data X hd) hJ
  have hanti := AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hd := hd)
    (hX.2 (show (-1 : ℤ) ≠ 0 by norm_num))
    (AnalyticBridge.hasIndexPairing X (subset_refl (X.spinGenerators s)))
  have e := integralHomology_eq_tamedCount (f := .hat) (FarFloer.Signs.restrictPaths õ hT) õ
    (fun _ _ _ _ _ _ _ _ _ => rfl) hJ hanti
  exact e ▸ h0 (FarFloer.Signs.restrictPaths õ hT)

/-- **The same for stages**: where one stage has no generator of a structure, the signed hat complex
of every stage is exact on the generators of the structure. -/
theorem subsingleton_tamedCount_hat_stage {A B : Stage M}
    (hA : A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .hat s)
    (hB : B.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) .hat s)
    (h : B.spinSet s = ∅) (Δ : AnalyticData A.diagram) :
    Δ.HoldsForGenericPath fun J => ∀ (os : TamedOrientations A.diagram) i,
      Subsingleton (levelHomology (tamedCount os i J (A.spinSet s)) Flavour.hat.levels) := by
  obtain ⟨X, hXA⟩ := exists_isDiagramOverStage A hA.1
  obtain ⟨X', hXB⟩ := exists_isDiagramOverStage B hB.1
  have hd : 0 < X.genus + 1 - 1 := by have := hXA.genus_pos; omega
  have hd' : 0 < X'.genus + 1 - 1 := by have := hXB.genus_pos; omega
  have hX := (hXA.isAdmissibleFor_iff hA.1).2 hA
  have hX' := (hXB.isAdmissibleFor_iff hB.1).2 hB
  have hempty : X'.spinGenerators s = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨-, -, -, hne⟩ := signedMatched_stageEnds hX' hXB hd'
    obtain ⟨z, hz⟩ := hne ⟨y, hy⟩
    rwa [h] at hz
  obtain ⟨-, ⟨μ, -, hμ⟩, -⟩ := signedMatched_stageEnds (s := s) hX hXA hd
  obtain ⟨G, G', ⟨U, hU, hUd, hG⟩, hG', e⟩ := hμ Δ (AnalyticBridge.data X hd)
  obtain ⟨K, hK, hK0⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_of_data X hd hG')
      (subsingleton_tamedCount_hat hd hd' hX hX' hempty))
  refine ⟨U, hU, hUd, fun J hJ os i => ?_⟩
  obtain ⟨f⟩ := e J.1 K (hG J hJ) hK i (0 : Fin 1) os
  have := hK0 (μ os)
  exact f.injective.subsingleton

/-- The part of a generator of a stage is the set of generators of its structure. -/
theorem part_eq_spinSet {A : Stage M} (hA : IsSide A.side) {x : A.diagram.Generator}
    (hx : x ∈ A.spinSet s) : part A.diagram x = A.spinSet s :=
  Set.ext fun y => (mem_part_iff A.k_eq_one).trans
    ⟨fun h => (Stage.isClassClosed_spinSet hA s x y h).1 hx,
      fun h => nonempty_cls_of_mem_spinSet hA hx h⟩

omit [ConnectedSpace M.carrier] in
/-- **The bound of a manifold**: on every admissible diagram of it with one basepoint, at generic
paths, the signed hat complex is exact, for every system of orientations, on each part with a
non-zero self degree and none within the bound. -/
theorem exists_forall_subsingleton_hat {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : _root_.Manifold.Orientation (𝓡 3) Y) :
    ∃ L : ℤ, ∀ P : PointedDiagram, P.k = 1 → P.IsDiagramOf o → P.IsAdmissible →
      ∀ Δ : AnalyticData P, Δ.HoldsForGenericPath fun J => ∀ x : P.Generator,
        (∃ m, m ≠ 0 ∧ P.HasDegreeDifference x x m) →
        (∀ m, m ≠ 0 → P.HasDegreeDifference x x m → L < |m|) →
        ∀ (os : TamedOrientations P) i,
          Subsingleton (levelHomology (tamedCount os i J (part P x)) Flavour.hat.levels) := by
  classical
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  have hstage {P : PointedDiagram} (hk : P.k = 1) (hP : P.IsDiagramOf o) :
      ∃ A : Stage M, IsSide A.side ∧ A.diagram = P := by
    obtain ⟨H₁, H₂, ι, hι⟩ := hP
    have hc := hι.complexStructure
    exact ⟨Stage.ofDiagram hk hι, BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff
      hc.isEmbedding hc.injective_mfderiv hc.range_eq, rfl⟩
  by_cases hex : ∃ Q : PointedDiagram, Q.k = 1 ∧ Q.IsDiagramOf o ∧ Q.IsAdmissible
  swap
  · exact ⟨0, fun P hk ho ha => absurd ⟨P, hk, ho, ha⟩ hex⟩
  obtain ⟨Q, hQk, hQo, hQa⟩ := hex
  obtain ⟨B, hB, rfl⟩ := hstage hQk hQo
  have := B.diagram.finite_generator
  let c : B.diagram.Generator → ℤ := fun y =>
    if h : ∃ m, m ≠ 0 ∧ B.diagram.HasDegreeDifference y y m then |h.choose| else 0
  obtain ⟨L, hL⟩ := Finite.exists_le c
  refine ⟨L, fun P hk ho ha Δ => ?_⟩
  obtain ⟨A, hA, rfl⟩ := hstage hk ho
  have := A.diagram.finite_generator
  refine Δ.holdsForGenericPath_forall fun x => ?_
  obtain ⟨s, hs, -⟩ := Stage.existsUnique_mem_spinSet hA x
  by_cases h : B.spinSet s = ∅
  · obtain ⟨U, hU, hUd, hG⟩ := subsingleton_tamedCount_hat_stage (isAdmissibleFor_hat hA ha)
      (isAdmissibleFor_hat hB hQa) h Δ
    exact ⟨U, hU, hUd, fun J hJ _ _ => by
      rw [part_eq_spinSet hA hs]
      exact hG J hJ⟩
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h
    obtain ⟨U, hU, hUd, -⟩ := Δ.holdsForGenericPath_isMinusRegular (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top
    refine ⟨U, hU, hUd, fun J _ ⟨m, hm0, hm⟩ hlarge => ?_⟩
    have h' : ∃ m, m ≠ 0 ∧ B.diagram.HasDegreeDifference y y m :=
      ⟨m, hm0, hasDegreeDifference_self_of_mem_spinSet hA hB hs hy hm⟩
    have hlt := hlarge _ h'.choose_spec.1
      (hasDegreeDifference_self_of_mem_spinSet hB hA hy hs h'.choose_spec.2)
    have hle : c y ≤ L := hL y
    simp only [c, dif_pos h'] at hle
    omega

end FloerTheory.TwistedInfinity

end

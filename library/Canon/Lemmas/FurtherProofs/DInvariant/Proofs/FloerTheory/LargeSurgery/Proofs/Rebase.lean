import Canon.Lemmas.FloerAnalysis.Diagram.Basepoint
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.DiagramLevels
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.AnalyticOfData

/-!
# The folded complex and the base point

A class of index one between two generators of a diagram of a rational homology sphere has one
multiplicity at the base point, and a holomorphic one has none negative.  So the folded count
between them is the count of all classes of index one, which does not know the base point.  Two
classes of one tuple for two base points thus have one rank.

Ozsváth–Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, §4.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.finsum_levelCount_eq_diskCount`: the folded
  count.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.classRank_eq_of_basepoints`: the two classes of
  a tuple have one rank. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

/-- Counts with the same sums give one folded differential. -/
theorem foldedDifferential_congr {R G : Type*} [CommRing R] [Finite G] {c c' : G → G → ℤ → R}
    (h : ∀ x y, ∑ᶠ n, c x y n = ∑ᶠ n, c' x y n) : foldedDifferential c = foldedDifferential c' := by
  simp only [foldedDifferential, h]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
/-- **The folded count does not know the base point.** -/
theorem finsum_levelCount_eq_diskCount (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (J : D.StructurePath)
    (hJ : (data D hd).IsPath J) (x y : D.Generator) :
    ∑ᶠ n, levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x : D.SymProduct) (y : D.SymProduct) n =
      diskCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J
        (x : D.SymProduct) (y : D.SymProduct) fun φ => ∀ μ, HasClassMaslovIndex
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) φ μ → μ = 1 := by
  classical
  have hg : 0 < D.genus := by omega
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg univ
  set n₀ : ℤ := (1 - M x + M y) / 2 with hn₀
  have hn : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) (y : D.SymProduct)), HasClassMaslovIndex SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ n, HasClassMultiplicity
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n →
          n = n₀ := by
    intro φ hμ n hn
    have := sub_eq_of_isRelativeGrading (hM univ) h0 ⟨x, trivial⟩ ⟨y, trivial⟩ φ hμ hn
    dsimp only at this
    omega
  have hoff := RationalGrading.basepoint_mem_offCurves D
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hoff
  rw [finsum_eq_single _ n₀ fun n hne => ?_]
  · rw [levelCount]
    split_ifs with hneg
    · refine (finsum_eq_zero_of_forall_eq_zero fun φ => ?_).symm
      split_ifs with h
      · rcases (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct) φ).eq_empty_or_nonempty
          with e | ⟨-, u, hu, -⟩
        · exact (congrArg (fun s : Set _ => (s.ncard : ZMod 2)) e).trans (by simp)
        · obtain ⟨n, hφ, -⟩ := CLS.existsUnique_hasClassMultiplicity hpa hpb φ
          have := hn φ h.1 n hφ
          have := GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ hu hoff hφ
          omega
      · rfl
    · refine finsum_congr fun φ => ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd ⟨h₁.1, h₁.2.1⟩ h₂
      · refine absurd ⟨h₂.1, h₂.2, fun k => ?_⟩ h₁
        obtain ⟨n, hφ, huniq⟩ := CLS.existsUnique_hasClassMultiplicity hpa hpb φ
        obtain rfl := hn φ h₂.1 n hφ
        exact ⟨fun hk => huniq k hk, fun hk => hk ▸ hφ⟩
      · rfl
  · rw [levelCount]
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
        if_neg fun h => hne (hn φ h.1 n ((h.2.2 n).2 rfl))

/-- **The two classes of a tuple for two base points have one rank.** -/
theorem classRank_eq_of_basepoints (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {R : Manifold.VectorFieldClass (𝓡 3) Y → ℤ}
    (hR : ∀ (s : Manifold.VectorFieldClass (𝓡 3) Y) (E : AnalyticDiagram o), 0 < E.genus →
      E.HoldsForGenericPath fun J =>
        R s + finrank (ZMod 2) (LinearMap.range (foldedDifferential
            fun x y : E.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ E.lower) (range ∘ E.upper) E.basepoint J (x.1 : E.SymProduct)
              (y.1 : E.SymProduct))) =
          finrank (ZMod 2) (LinearMap.ker (foldedDifferential
            fun x y : E.spinGenerators s => levelCount SymmetricProductSpace.mk
              (range ∘ E.lower) (range ∘ E.upper) E.basepoint J (x.1 : E.SymProduct)
              (y.1 : E.SymProduct))))
    {z z' : D.Surface} (hz : ∀ i, z ∉ range (D.lower i) ∧ z ∉ range (D.upper i))
    (hz' : ∀ i, z' ∉ range (D.lower i) ∧ z' ∉ range (D.upper i))
    (p : Fin (D.genus + 1 - 1) → D.Surface)
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {s s' : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion z) (D.inclusion ∘ p) s)
    (hs' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion z') (D.inclusion ∘ p) s') :
    R s = R s' := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have : CompactSpace D.Surface := INV.compactSpace_surface D.isDiagram
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  obtain ⟨B, V, η, hWB, hmeet, hV, hJ⟩ := Diag.exists_analyticData ha hb hab
    ((finite_singleton z').insert z) (disjoint_left.2 fun q hq hm => by
      obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm <;> rcases hq with rfl | rfl
      exacts [(hz k).1 hk, (hz' k).1 hk, (hz k).2 hk, (hz' k).2 hk])
  let E : AnalyticDiagram o := KnotFloer.SurgeryFormula.analyticDiagramOfData
    (FloerAnalysis.isComplexHeegaardDiagram_basepoint D.isDiagram hz) D.sphere_eq_const hJ hmeet
    (hWB (Or.inl rfl)) hV
  let E' : AnalyticDiagram o := KnotFloer.SurgeryFormula.analyticDiagramOfData
    (FloerAnalysis.isComplexHeegaardDiagram_basepoint D.isDiagram hz') D.sphere_eq_const hJ hmeet
    (hWB (Or.inr rfl)) hV
  have hd : 0 < E.genus + 1 - 1 := show 0 < D.genus + 1 - 1 by omega
  have : Finite E.Generator := AnalyticBridge.finite_generator E
  -- one path for both base points
  have hpath : E.HoldsForGenericPath fun J => (data E hd).IsPath J :=
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    AnalyticBridge.holdsForGenericPath_of_data E hd (by
      obtain ⟨G, hG, hGd, hGJ⟩ := (data E hd).holdsForGenericPath_isMinusRegular (p := 3)
        (by norm_num) ENNReal.ofNat_ne_top
      exact ⟨G, hG, hGd, fun J hJ => (hGJ J hJ).1⟩)
  obtain ⟨J, hr, hr', hJp⟩ := exists_path E
    (holdsForGenericPath_and E (hR s E hg) (holdsForGenericPath_and E (hR s' E' hg) hpath))
  -- one set of generators
  have hset : E.spinGenerators s = (E'.spinGenerators s' : Set E.Generator) := Set.ext fun y =>
    (SpinClass.mem_spinGenerators_iff_joined E (x := ⟨_, hp⟩) ⟨p, rfl, hs⟩).trans
      (SpinClass.mem_spinGenerators_iff_joined E' (x := ⟨_, hp⟩) ⟨p, rfl, hs'⟩).symm
  have hc : ∀ x y : E.Generator,
      (∑ᶠ n, levelCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) E'.basepoint J
          (x : E.SymProduct) (y : E.SymProduct) n) =
        ∑ᶠ n, levelCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) E.basepoint J
          (x : E.SymProduct) (y : E.SymProduct) n := fun x y =>
    (finsum_levelCount_eq_diskCount hY E' hd J hJp x y).trans
      (finsum_levelCount_eq_diskCount hY E hd J hJp x y).symm
  have key : ∀ T : Set E.Generator, ∀ r : ℤ, T = E.spinGenerators s →
      r + finrank (ZMod 2) (LinearMap.range (foldedDifferential
          fun x y : T => levelCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
            E'.basepoint J (x.1 : E.SymProduct) (y.1 : E.SymProduct))) =
        finrank (ZMod 2) (LinearMap.ker (foldedDifferential
          fun x y : T => levelCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper)
            E'.basepoint J (x.1 : E.SymProduct) (y.1 : E.SymProduct))) → r = R s := by
    rintro T r rfl h
    rw [foldedDifferential_congr fun x y : E.spinGenerators s => hc x.1 y.1] at h
    omega
  exact (key _ _ hset.symm hr').symm

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery

end

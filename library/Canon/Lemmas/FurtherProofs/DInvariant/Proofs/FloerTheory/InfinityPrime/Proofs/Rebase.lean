import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.LargeSurgery.Proofs.Rebase

/-!
# The signed folded complex and the base point

A class of index one between two generators of a diagram of a rational homology sphere has one
multiplicity at the base point, and a holomorphic one has none negative.  So the signed folded
count between them is the signed count of all classes of index one, which does not know the base
point, and one system of orientations serves both base points.  Two classes of one tuple for two
base points thus have one dimension modulo each prime.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.finsum_integralCoefficients_eq`: the signed
  folded count.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.classDimension_eq_of_basepoints`: the two
  classes of a tuple agree.
-/

open scoped Manifold ContDiff ENNReal

open Set Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower

open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] in
open Classical in
/-- **The signed folded count does not know the base point**, read in any ring. -/
theorem finsum_integralCoefficients_eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1) (or : D.Orientations) (J : D.StructurePath)
    (hJ : (data D hd).IsPath J) (R : Type*) [CommRing R] {G : Set D.Generator} (x y : G) :
    ∑ᶠ n, (integralCoefficients or J G x y n : R) =
      ((∑ᶠ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x.1 : D.SymProduct) (y.1 : D.SymProduct),
        if ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
            φ μ ↔ μ = 1 then
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) (x.1 : D.SymProduct) (y.1 : D.SymProduct) φ,
            CoherentOrientation.diskSign or J φ O
        else 0 : ℤ) : R) := by
  have hg : 0 < D.genus := by omega
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hY D hg
  have h0 := RationalGrading.gradingIndeterminacy_eq_zero hY D hg univ
  set n₀ : ℤ := (1 - M x.1 + M y.1) / 2 with hn₀
  have hn : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x.1 : D.SymProduct) (y.1 : D.SymProduct)), HasClassMaslovIndex SymmetricProductSpace.mk
        (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ n, HasClassMultiplicity
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n →
            n = n₀ := by
    intro φ hμ n hn
    have := sub_eq_of_isRelativeGrading (hM univ) h0 ⟨x.1, trivial⟩ ⟨y.1, trivial⟩ φ hμ hn
    dsimp only at this
    omega
  have hoff := RationalGrading.basepoint_mem_offCurves D
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hoff
  have hcount : ∀ φ, AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n₀ ↔
      ∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
        (x := (x.1 : D.SymProduct)) (y := (y.1 : D.SymProduct)) φ μ ↔ μ = 1 := fun φ =>
    ⟨fun h => h.1, fun h => ⟨h, fun k => by
      obtain ⟨n, hφ, huniq⟩ := CLS.existsUnique_hasClassMultiplicity hpa hpb φ
      obtain rfl := hn φ ((h 1).2 rfl) n hφ
      exact ⟨fun hk => huniq k hk, fun hk => hk ▸ hφ⟩⟩⟩
  rw [finsum_eq_single _ n₀ fun n hne => ?_]
  · refine congrArg _ ?_
    simp only [integralCoefficients, integralCoefficients.model,
      AnalyticDiagram.integralHomology.count]
    split_ifs with hneg
    · refine (finsum_eq_zero_of_forall_eq_zero fun φ => ?_).symm
      split_ifs with h
      · refine finsum_mem_of_eqOn_zero fun O hO => ?_
        obtain ⟨u, hu, -⟩ := id hO
        obtain ⟨n, hφ, -⟩ := CLS.existsUnique_hasClassMultiplicity hpa hpb φ
        have := hn φ ((h 1).2 rfl) n hφ
        have := GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ hu hoff hφ
        omega
      · rfl
    · exact finsum_congr fun φ => if_congr (hcount φ) rfl rfl
  · refine (congrArg _ ?_).trans Int.cast_zero
    simp only [integralCoefficients, integralCoefficients.model,
      AnalyticDiagram.integralHomology.count]
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
        if_neg fun h => hne (hn φ ((h.1 1).2 rfl) n ((h.2 n).2 rfl))

/-- **The two classes of a tuple for two base points have one dimension** modulo each prime. -/
theorem classDimension_eq_of_basepoints (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {R : Manifold.VectorFieldClass (𝓡 3) Y → ℕ → ℤ}
    (hR : ∀ (s : Manifold.VectorFieldClass (𝓡 3) Y) (E : AnalyticDiagram o), 0 < E.genus →
      ∀ or : E.Orientations, E.HoldsForGenericPath fun J => ∀ q : ℕ, q.Prime →
        (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
            (integralCoefficients or J (E.spinGenerators s) x y k : ZMod q))) : ℤ) =
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
            (integralCoefficients or J (E.spinGenerators s) x y k : ZMod q))) + R s q)
    {z z' : D.Surface} (hz : ∀ i, z ∉ range (D.lower i) ∧ z ∉ range (D.upper i))
    (hz' : ∀ i, z' ∉ range (D.lower i) ∧ z' ∉ range (D.upper i))
    (p : Fin (D.genus + 1 - 1) → D.Surface)
    (hp : SymmetricProductSpace.mk p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper))
    {s s' : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion z) (D.inclusion ∘ p) s)
    (hs' : IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion z') (D.inclusion ∘ p) s')
    {q : ℕ} (hq : q.Prime) : R s q = R s' q := by
  have : Fact q.Prime := ⟨hq⟩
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
  obtain ⟨or⟩ := E.nonempty_orientations
  -- one path for both base points
  have hpath : E.HoldsForGenericPath fun J => (data E hd).IsPath J :=
    haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    AnalyticBridge.holdsForGenericPath_of_data E hd (by
      obtain ⟨G, hG, hGd, hGJ⟩ := (data E hd).holdsForGenericPath_isMinusRegular (p := 3)
        (by norm_num) ENNReal.ofNat_ne_top
      exact ⟨G, hG, hGd, fun J hJ => (hGJ J hJ).1⟩)
  obtain ⟨J, hr, hr', hJp⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (hR s E hg or)
      (AnalyticDiagram.holdsForGenericPath_and (hR s' E' hg or) hpath))
  -- one set of generators
  have hset : E.spinGenerators s = (E'.spinGenerators s' : Set E.Generator) := Set.ext fun y =>
    (SpinClass.mem_spinGenerators_iff_joined E (x := ⟨_, hp⟩) ⟨p, rfl, hs⟩).trans
      (SpinClass.mem_spinGenerators_iff_joined E' (x := ⟨_, hp⟩) ⟨p, rfl, hs'⟩).symm
  have key : ∀ T : Set E.Generator, ∀ r : ℤ, T = E.spinGenerators s →
      (finrank (ZMod q) (LinearMap.ker (foldedDifferential fun x y k =>
          (integralCoefficients (D := E') or J T x y k : ZMod q))) : ℤ) =
        finrank (ZMod q) (LinearMap.range (foldedDifferential fun x y k =>
          (integralCoefficients (D := E') or J T x y k : ZMod q))) + r → r = R s q := by
    rintro T r rfl h
    have hc : ∀ x y : E.spinGenerators s,
        (∑ᶠ n, (integralCoefficients (D := E') or J (E.spinGenerators s) x y n : ZMod q)) =
          ∑ᶠ n, (integralCoefficients (D := E) or J (E.spinGenerators s) x y n : ZMod q) :=
      fun x y => (finsum_integralCoefficients_eq hY E' hd or J hJp (ZMod q) x y).trans
        (finsum_integralCoefficients_eq hY E hd or J hJp (ZMod q) x y).symm
    erw [LargeSurgery.foldedDifferential_congr hc] at h
    exact add_left_cancel (h.symm.trans (hr q hq))
  exact (key _ _ hset.symm (hr' q hq)).symm

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end

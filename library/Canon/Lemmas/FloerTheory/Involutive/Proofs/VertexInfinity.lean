/-
The infinity complex at every vertex over a rational homology sphere.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.VertexComplex
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.Family
import Canon.Lemmas.FloerTheory.Naturality.Proofs.ContinuationMap
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinPlusInvariance
import Canon.Lemmas.HeegaardFloer.Proofs.InvolutiveSandwichVertex

/-!
# One tower at every vertex

On a rational homology sphere the diagram of a vertex is admissible for every flavour and its
path is regular, so `∂ ∂ = 0` on `CF^∞`.  Continuation maps between regular paths are bijective,
so if `HF^∞` is one tower at generic paths of positive genus it is one at every vertex.  A diagram
of genus zero has one generator and no differential, so it has one tower as well.

## Main results

* `FloerTheory.Involutive.infinityDifferential_sq`: the square at a generic path.
* `FloerTheory.Involutive.hasInfinityTower_of_mem`: one tower at every generic path.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels Polynomial

noncomputable section

namespace FloerTheory.Involutive

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {J : D.StructurePath}
  {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **At a generic path over a rational homology sphere `∂ ∂ = 0` on `CF^∞`.** -/
theorem infinityDifferential_sq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) (v : D.spinGenerators s × Flavour.infinity.levels →₀ ZMod 2) :
    levelMap (AnalyticBridge.count D J (D.spinGenerators s)) Flavour.infinity.levels
      (levelMap (AnalyticBridge.count D J (D.spinGenerators s)) Flavour.infinity.levels v) = 0 := by
  have hadm := RationalGrading.isAdmissibleFor hY D Flavour.infinity s
  have := AnalyticBridge.finite_generator D
  by_cases hd : 0 < D.genus + 1 - 1
  · exact AnalyticBridge.levelMap_sq_eq_zero (GenericPaths.levelInputs_of_mem hd hadm hJ) _
      (GenericPaths.isSummable_count hadm hJ) v
  · refine Finsupp.ext fun p => ?_
    rw [levelMap_apply (GenericPaths.isSummable_count hadm hJ)]
    simp [GenericPaths.count_eq_zero_of_genus_eq_zero hd]

/-- A diagram of genus zero of a rational homology sphere has one tower. -/
theorem nonempty_equiv_laurent_of_genus_eq_zero [ConnectedSpace Y]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hD : D.genus = 0) :
    Nonempty (levelHomology (AnalyticBridge.count D J (D.spinGenerators s))
      Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) := by
  classical
  obtain ⟨E, hE1, hEsub⟩ := exists_genus_one_of_genus_zero (D := D) hD
  obtain ⟨h0, ⟨hU⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero hD (D.spinGenerators s)
  let x₀ : D.Generator := hU.default
  obtain ⟨y, hy⟩ := SpinClass.spinGenerators_nonempty E hY (by omega) s
  have hx₀ : x₀ ∈ D.spinGenerators s := by
    obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x₀
    obtain ⟨y', hy'⟩ := SpinClass.spinGenerators_nonempty E hY (by omega) t
    rw [@Subsingleton.elim E.Generator _ y' y] at hy'
    rwa [(SpinClass.existsUnique_mem_spinGenerators E y).unique hy hy']
  let _ : Unique (D.spinGenerators s) :=
    { default := ⟨x₀, hx₀⟩
      uniq := fun x => Subtype.ext (hU.uniq x.1) }
  have hc : ∀ x z n, AnalyticBridge.count D J (D.spinGenerators s) x z n = 0 := fun x z n =>
    GenericPaths.count_eq_zero_of_genus_eq_zero (by omega) _ x z n
  have H : GradedTower.IsGradedBy (AnalyticBridge.count D J (D.spinGenerators s)) fun _ => 0 :=
    ⟨fun x z n _ => hc x z n, fun x z n hn => absurd (hc x z n) hn⟩
  have hf : GradedTower.foldedDifferential (AnalyticBridge.count D J (D.spinGenerators s)) = 0 :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun z => by
      rw [GradedTower.foldedDifferential_single_apply]
      simp [hc]
  refine GradedTower.nonempty_infinity_equiv_laurent H (p := 0)
    (v := Finsupp.single default 1) (Finsupp.single_mem_supported _ _ (by simp)) (by simp [hf])
    (fun r hr => ?_) fun w _ => ⟨w default, ?_⟩
  · rw [hf, LinearMap.range_zero, Submodule.mem_bot, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_zero] at hr
    exact hr
  · rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.unique_single w, sub_self]
    exact zero_mem _

/-- **One tower at every generic path**, granted one at generic paths of positive genus. -/
theorem hasInfinityTower_of_mem [ConnectedSpace Y] (hinf : MirrorDegree.HaveInfinityTowers)
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) : MirrorDegree.HasInfinityTower D s J := by
  refine ⟨fun v => infinityDifferential_sq hY hJ v, ?_⟩
  rcases Nat.eq_zero_or_pos D.genus with h0 | hg
  · exact nonempty_equiv_laurent_of_genus_eq_zero hY h0
  have hd : 0 < D.genus + 1 - 1 := by omega
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨J', ⟨hp', hr'⟩, hT⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticDiagram.holdsForGenericPath_and (AnalyticBridge.holdsForGenericPath_isRegular D hd)
      (hinf D s hY hg))
  obtain ⟨hp, hr⟩ := GenericPaths.isRegular_of_mem hd hJ
  obtain ⟨m, -, hm⟩ := ContinuationEdge.exists_bijective_isContinuationMap D hd
    (RationalGrading.isAdmissibleFor hY D Flavour.infinity s) hp hr hp' hr'
  obtain ⟨e⟩ := hT.2
  exact ⟨(LinearEquiv.ofBijective m hm).trans e⟩

end FloerTheory.Involutive

end

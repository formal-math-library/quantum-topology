/-
Lemmas of `VertexComplex`, with lighter imports.
-/
import Canon.FloerAnalysis.Naturality.ChainSystem
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.LightFloer.HeegaardFloer.Invariance.SelfMatching
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses

/-!
# The Floer complex at a vertex

The lemmas of `FloerTheory.GenericPaths.Proofs.VertexComplex` that the proofs of the Floer groups use.

## Main results

* `FloerTheory.GenericPaths.chainDifferential_mul_self'`
* `FloerTheory.GenericPaths.chainU_mul_chainDifferential'`
* `FloerTheory.GenericPaths.commute_chainU_chainDifferential'`
* `FloerTheory.GenericPaths.count_eq_zero_of_genus_eq_zero'`
* `FloerTheory.GenericPaths.hasDomainAntichain_of_isAdmissibleFor'`
* `FloerTheory.GenericPaths.isSummable_count'`
* `FloerTheory.GenericPaths.levelInputs_of_mem'`
-/

open scoped Manifold ContDiff ENNReal

open Set Metric HeegaardFloer

open FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.GenericPaths

section Diagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o} {J : D.StructurePath}
  {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [CompactSpace M] in
/-- In genus zero no disc has index one, so all counts vanish. -/
theorem count_eq_zero_of_genus_eq_zero' (h0 : ¬ 0 < D.genus + 1 - 1) (G : Set D.Generator)
    (x y : G) (n : ℤ) : AnalyticBridge.count D J G x y n = 0 := by
  obtain ⟨ha, hb, hab⟩ := AnalyticBridge.isCurveFamily_and_crosses (D := D)
  have hsub : Subsingleton D.SymProduct := by
    have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
    exact SymmetricProductSpace.isQuotientMap_mk.surjective.subsingleton
  change levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
    x.1.1 y.1.1 n = 0
  unfold levelCount
  split_ifs with hn
  · rfl
  unfold diskCount
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs with h
  · suffices he : unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J
        (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1 φ = ∅ by
      exact (congrArg (fun S => ((Set.ncard S : ℕ) : ZMod 2)) he).trans (by simp)
    refine eq_empty_of_forall_notMem fun O hO => ?_
    obtain ⟨u, ⟨-, hw, hφ, -⟩, -⟩ := hO
    obtain ⟨c, c', hne⟩ :=
      GLUA.exists_ne_of_isMaslovIndex ha hb hab x.1.2 h.1 one_ne_zero hw hφ
    exact hne (Subsingleton.elim _ _)
  · rfl

variable (hd : 0 < D.genus + 1 - 1)

include hd in
/-- The generators of a `Spin^c` structure of an admissible diagram have a domain antichain. -/
theorem hasDomainAntichain_of_isAdmissibleFor' (hadm : D.IsAdmissibleFor f s) :
    HasDomainAntichain (AnalyticBridge.pointed D hd) (D.spinGenerators s) := by
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  by_cases h : (-1 : ℤ) ∈ f.levels
  · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
      (hadm.1 h) hμ).hasDomainAntichain
  · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 h) hμ

include hd in
/-- **The inputs of the flavours at a generic path** of an admissible diagram. -/
theorem levelInputs_of_mem' (hadm : D.IsAdmissibleFor f s)
    (hJ : J ∈ FloerAnalysis.GenericPaths D) :
    DiscLevels.Inputs D.lower D.upper D.basepoint J (D.spinGenerators s) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hp, hr⟩ := isRegular_of_mem hd hJ
  obtain ⟨l, w, hw⟩ := (AnalyticBridge.data D hd).exists_range_eq_marked
  exact (AnalyticBridge.data D hd).levelInputs (by norm_num) ENNReal.ofNat_ne_top hp hr rfl
    (0 : Fin 1) hw (hasDomainAntichain_of_isAdmissibleFor' hd hadm)
    (fun x y hx hc => (SpinClass.mem_spinGenerators_iff_joined' D hx).2 hc)
    fun x _ => MinusParity.parity_eq_zero MinusParity.systemInputs _ rfl
      (AnalyticBridge.data D hd) hp hr x

/-- **Finite sums**: at a generic path the sums of the differential are finite on the levels of a
flavour for which the diagram is admissible. -/
theorem isSummable_count' (hadm : D.IsAdmissibleFor f s) (hJ : J ∈ FloerAnalysis.GenericPaths D) :
    IsSummable (AnalyticBridge.count D J (D.spinGenerators s)) f.levels := by
  by_cases h : (-1 : ℤ) ∈ f.levels
  · by_cases hd : 0 < D.genus + 1 - 1
    · exact (AnalyticBridge.hasFiniteSupport_count (isRegular_of_mem hd hJ) (hadm.1 h)
        (AnalyticBridge.hasIndexPairing D (subset_refl _))).isSummable _
    · exact isSummable_of_finite
        (fun x y => by simp [count_eq_zero_of_genus_eq_zero' hd]) _
  · exact isSummable_of_bddBelow (fun x y n hn => DiscLevels.count_of_neg x.1 y.1 hn)
      (HeegaardFloer.bddBelow_levels_of_neg_one_notMem' h)

end Diagram

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  (n : FloerVertex X f s)

/-- **The square of the differential at a vertex is zero.** -/
theorem chainDifferential_mul_self' : n.chainDifferential * n.chainDifferential = 0 := by
  refine LinearMap.ext fun v => ?_
  change levelMap (AnalyticBridge.count n.diagram n.path (n.diagram.spinGenerators s)) f.levels
    (levelMap (AnalyticBridge.count n.diagram n.path (n.diagram.spinGenerators s)) f.levels v) = 0
  by_cases hd : 0 < n.diagram.genus + 1 - 1
  · exact AnalyticBridge.levelMap_sq_eq_zero
      (levelInputs_of_mem' hd n.isAdmissible n.mem_generic) f
      (isSummable_count' n.isAdmissible n.mem_generic) v
  · have := AnalyticBridge.finite_generator n.diagram
    refine Finsupp.ext fun p => ?_
    rw [levelMap_apply (isSummable_count' n.isAdmissible n.mem_generic)]
    simp [count_eq_zero_of_genus_eq_zero' hd]

/-- **The variable commutes with the differential at a vertex.** -/
theorem commute_chainU_chainDifferential' : Commute n.chainU n.chainDifferential := by
  have := AnalyticBridge.finite_generator n.diagram
  have hs := isSummable_count' n.isAdmissible n.mem_generic
  have hneg : ∀ x y k, k < 0 →
      AnalyticBridge.count n.diagram n.path (n.diagram.spinGenerators s) x y k = 0 :=
    fun x y _ hk => DiscLevels.count_of_neg x.1 y.1 hk
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels
      (levelMap (AnalyticBridge.count n.diagram n.path (n.diagram.spinGenerators s)) f.levels v) =
    levelMap (AnalyticBridge.count n.diagram n.path (n.diagram.spinGenerators s)) f.levels
      (lowerLevel (ZMod 2) (n.diagram.spinGenerators s) f.levels v)
  first
    | exact lowerLevel_levelMap f hs hneg v
    | simp only [lowerLevel_eq]
      refine levelShift_levelDifferential hs hs hneg (-1) (fun i hi k hk => ?_) v
      rcases f.levels_eq with h | h | h | h <;> rw [h] at hi hk ⊢ <;>
        simp only [Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_univ] at hi hk ⊢ <;>
        first
          | exact Or.inl trivial
          | omega

/-- The variable commutes with the differential at a vertex, as products of endomorphisms. -/
theorem chainU_mul_chainDifferential' :
    n.chainU * n.chainDifferential = n.chainDifferential * n.chainU :=
  commute_chainU_chainDifferential' n

end FloerTheory.GenericPaths

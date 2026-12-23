/-
Every diagram with analytic data has generic paths.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.ContractibleNeighbourhood
import Canon.Lemmas.FloerTheory.GenericPaths.SphereSequence
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Transversality
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths

/-!
# The existence of generic paths

No sphere of the complex structure passes through a generator, and such spheres cannot appear
arbitrarily near it, so the complex structure has a contractible neighbourhood free of them.  A
transversal path inside it is generic.

## Main results

* `FloerTheory.GenericPaths.exists_isOpen_isSphereFree`: the structures free of spheres.
* `FloerTheory.GenericPaths.exists_isNeighbourhoodFor`: the neighbourhood of Ozsváth and Szabó.
* `FloerTheory.GenericPaths.nonempty_genericPaths`: generic paths exist.
-/

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.GenericPaths

open FloerAnalysis HeegaardFloer

/-- In the empty product there is no sphere of the positive class. -/
theorem not_isUnitSphere_of_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) {z : S}
    {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {u v : C(ℂ, SymmetricProductSpace S d)} :
    ¬ FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk z F u v := by
  rintro ⟨-, -, U, V, -, -, -, -, Z, ε, hZ, hε, hone⟩
  subst hd
  obtain rfl : Z = ∅ := Finset.eq_empty_of_forall_notMem fun ζ hζ => by
    obtain ⟨p, -, k, -⟩ := (hZ ζ (mem_closedBall_zero_iff.2 (hε ζ hζ).1.le)).2 hζ
    exact k.elim0
  simp at hone

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **No spheres near the complex structure.** -/
theorem exists_isOpen_isSphereFree :
    ∃ W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct), IsOpen W ∧
      complexStructure D.SymProduct ∈ W ∧
      FloerAnalysis.GenericPaths.IsSphereFree SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint
        ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} ∩ W) := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact ⟨univ, isOpen_univ, mem_univ _,
      fun F _ u v huv => absurd huv (not_isUnitSphere_of_eq_zero (S := D.Surface) hd)⟩
  obtain ⟨F₀, hdata, -⟩ := D.exists_isNearlySymmetric
  have : CompactSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.compactSpace
  have : ConnectedSpace D.Surface := (AnalyticBridge.pointed D hd).isOfType.connectedSpace
  set 𝒮 := {F : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric fun _ => F}
  set T : Set D.SymProduct := torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)
  set B : Set 𝒮 := {F | ∃ u v, FloerAnalysis.GenericPaths.IsUnitSphere SymmetricProductSpace.mk
    D.basepoint F.1 u v ∧ u 0 ∈ T}
  have hA : complexStructure D.SymProduct ∈ 𝒮 :=
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hdata.2.2.2.1 D.metric
  refine ⟨(closure (Subtype.val '' B))ᶜ, isClosed_closure.isOpen_compl, fun hmem => ?_, ?_⟩
  swap
  · rintro F ⟨hF, hFW⟩ u v huv h0
    exact hFW (subset_closure ⟨⟨F, hF.2⟩, ⟨u, v, huv, h0⟩, rfl⟩)
  have : FirstCountableTopology
      {P : PathSpace.Family (Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric P} :=
    firstCountableTopology_isNearlySymmetricPathFor
  have hind : Topology.IsInducing (fun F : 𝒮 => (⟨fun _ => F.1, F.2⟩ :
      {P : PathSpace.Family (Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric P})) :=
    ((⟨rfl⟩ : Topology.IsInducing
      (X := EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)
      (Y := PathSpace.Family (Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) fun F _ => F).comp
        Topology.IsInducing.subtypeVal).codRestrict fun F : 𝒮 => F.2
  have := hind.firstCountableTopology
  obtain ⟨G, hG, hlim⟩ := mem_closure_iff_seq_limit.1
    ((closure_subtype (x := (⟨_, hA⟩ : 𝒮)) (s := B)).2 hmem)
  choose u v huv hu0 using hG
  -- one generator infinitely often
  have hfin : Finite T := AnalyticBridge.finite_generator D
  obtain ⟨x₀, hx₀⟩ : ∃ x : T, ∃ᶠ n in atTop, u n 0 = x.1 := by
    by_contra hne
    simp only [not_exists, not_frequently] at hne
    obtain ⟨n, hn⟩ := (eventually_all.2 hne).exists
    exact hn ⟨_, hu0 n⟩ rfl
  obtain ⟨φ, hφ, hφx⟩ := extraction_of_frequently_atTop hx₀
  refine not_forall_exists_isUnitSphere hdata.2.2.1 hdata.2.2.2.1 hdata.2.2.2.2.2.2
    (J := fun n => (G (φ n)).1) (fun n => (G (φ n)).2) hA
    (((continuous_subtype_val.tendsto _).comp hlim).comp hφ.tendsto_atTop)
    (x₀ := x₀.1) (nodup_points_of_notMem hdata.2.2.2.1 fun hV =>
      disjoint_left.1 hdata.2.2.2.2.2.1 hV (Or.inl x₀.2.1))
    (fun f f' hf hf' hff' h0 ζ => (D.sphere_eq_const f f' hf hf' hff' (h0 ▸ x₀.2) ζ).trans h0)
    fun n => ⟨u (φ n), v (φ n), huv (φ n), hφx n⟩

/-- **The neighbourhood.**  Every diagram with analytic data has a contractible neighbourhood of
the complex structure free of spheres through generators. -/
theorem exists_isNeighbourhoodFor :
    ∃ U, FloerAnalysis.GenericPaths.IsNeighbourhoodFor D U := by
  obtain ⟨W, hW, hW0, hfree⟩ := exists_isOpen_isSphereFree D
  obtain ⟨U, hUW, hU, hcU, hcontr⟩ := exists_contractibleNeighbourhood D hW hW0
  refine ⟨U, hU, hcU, hcontr, fun F hF => hfree F ⟨?_, hUW hF⟩⟩
  obtain ⟨W', -, rfl⟩ := hU
  exact hF.1

/-- **Generic paths exist.** -/
theorem nonempty_genericPaths : (FloerAnalysis.GenericPaths D).Nonempty := by
  obtain ⟨U, hU⟩ := exists_isNeighbourhoodFor D
  obtain ⟨W', hW', rfl⟩ := hU.1
  obtain ⟨J, hJ, hJW, hJT⟩ := exists_isTransverse_mem D hW' hU.2.1.2
  refine ⟨J, hJ, ⟨_, hU, fun r hr => ⟨?_, hJW r hr⟩⟩, hJT⟩
  have hmem := (HoldsForGenericPath.nearlySymmetricPaths_eq_setOf D.exists_isNearlySymmetric).ge hJ
  exact hmem.2 r hr

end FloerTheory.GenericPaths

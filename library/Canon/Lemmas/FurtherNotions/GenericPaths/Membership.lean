/-
A generic path of nearly symmetric structures of a diagram is one of its generic paths.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.ContractibleNeighbourhood
import Canon.Lemmas.FloerTheory.GenericPaths.SphereSequence
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.HeegaardFloer.Invariance.GenericPaths
import Canon.Lemmas.HeegaardFloer.PointTransverse
import Canon.Lemmas.FurtherNotions.GenericPaths.Transverse

/-!
# Generic paths are generic

No sphere of the complex structure passes through a generator, and such spheres cannot appear
arbitrarily near it, so the complex structure has a contractible neighbourhood free of them.  The
paths in this neighbourhood whose moduli spaces are cut out transversally are generic, so the paths
of `FloerAnalysis.GenericPaths` are generic in the sense of a dense countable intersection of open
sets.

## Main results

* `FurtherNotions.GenericPaths.exists_isNeighbourhoodFor`: the neighbourhood.
* `FurtherNotions.GenericPaths.holdsForGenericPath_mem`: a path that is generic in the sense of Baire
  is a generic path of the diagram.
-/

open Set Function Filter Metric FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.GenericPaths

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- **No spheres near the complex structure** pass through a generator. -/
theorem exists_isOpen_isSphereFree :
    ∃ W : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct), IsOpen W ∧
      complexStructure D.SymProduct ∈ W ∧
      FloerAnalysis.GenericPaths.IsSphereFree SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint
        ({F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
          D.metric F} ∩ W) := by
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · -- the multiplicity of a sphere is not one without entries
    refine ⟨univ, isOpen_univ, mem_univ _, fun F _ u v huv => ?_⟩
    obtain ⟨-, -, U, V, -, -, -, -, Z, ε, hZ, hε, hone⟩ := huv
    obtain rfl : Z = ∅ := Finset.eq_empty_of_forall_notMem fun ζ hζ => by
      obtain ⟨p, -, k, -⟩ := (hZ ζ (mem_closedBall_zero_iff.2 (hε ζ hζ).1.le)).2 hζ
      exact (Fin.cast hd k).elim0
    simp at hone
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
  -- one generator occurs infinitely often
  have hfin : Finite T := AnalyticBridge.finite_generator D
  obtain ⟨x₀, hx₀⟩ : ∃ x : T, ∃ᶠ n in atTop, u n 0 = x.1 := by
    by_contra hne
    simp only [not_exists, not_frequently] at hne
    obtain ⟨n, hn⟩ := (eventually_all.2 hne).exists
    exact hn ⟨_, hu0 n⟩ rfl
  obtain ⟨φ, hφ, hφx⟩ := extraction_of_frequently_atTop hx₀
  refine FloerTheory.GenericPaths.not_forall_exists_isUnitSphere hdata.2.2.1 hdata.2.2.2.1
    hdata.2.2.2.2.2.2 (J := fun n => (G (φ n)).1) (fun n => (G (φ n)).2) hA
    (((continuous_subtype_val.tendsto _).comp hlim).comp hφ.tendsto_atTop)
    (x₀ := x₀.1) (nodup_points_of_notMem hdata.2.2.2.1 fun hV =>
      disjoint_left.1 hdata.2.2.2.2.2.1 hV (Or.inl x₀.2.1))
    (fun f f' hf hf' hff' h0 ζ => (D.sphere_eq_const f f' hf hf' hff' (h0 ▸ x₀.2) ζ).trans h0)
    fun n => ⟨u (φ n), v (φ n), huv (φ n), hφx n⟩

/-- **The neighbourhood.**  The complex structure of a diagram with analytic data has a contractible
neighbourhood free of spheres through generators. -/
theorem exists_isNeighbourhoodFor : ∃ U, FloerAnalysis.GenericPaths.IsNeighbourhoodFor D U := by
  obtain ⟨W, hW, hW0, hfree⟩ := exists_isOpen_isSphereFree D
  obtain ⟨U, hUW, hU, hcU, hcontr⟩ :=
    FloerTheory.GenericPaths.exists_contractibleNeighbourhood D hW hW0
  refine ⟨U, hU, hcU, hcontr, fun F hF => hfree F ⟨?_, hUW hF⟩⟩
  obtain ⟨W', -, rfl⟩ := hU
  exact hF.1

/-- **A generic path is a generic path of the diagram.** -/
theorem holdsForGenericPath_mem :
    D.HoldsForGenericPath fun J => J ∈ FloerAnalysis.GenericPaths D := by
  obtain ⟨_, hU⟩ := exists_isNeighbourhoodFor D
  obtain ⟨W, hW, rfl⟩ := id hU.1
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∃ U, FloerAnalysis.GenericPaths.IsNeighbourhoodFor D U ∧ ∀ r ∈ Icc (0 : ℝ) 1, J r ∈ U :=
    ⟨W, hW, hU.2.1.2, univ, IsGδ.univ, dense_univ, fun J _ => ⟨J.2.1, _, hU, J.2.2⟩⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton D.SymProduct := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)
    exact AnalyticDiagram.holdsForGenericPath_mono hP fun J hJ => ⟨hJ.1, hJ.2, fun _ _ φ =>
      PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ hd _ φ⟩
  · exact AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_and_data hd hP
        (holdsForGenericPath_isTransverse (AnalyticBridge.data D hd))) fun J hJ =>
          ⟨hJ.1.1, hJ.1.2, hJ.2⟩

end FurtherNotions.GenericPaths

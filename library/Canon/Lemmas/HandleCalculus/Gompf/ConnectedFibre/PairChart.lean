/-
Two points of a connected manifold lie in one chart.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Avoid
import Canon.Lemmas.FloerAnalysis.ISO.PathDrag
import Canon.Lemmas.Manifold.ModelTopology

/-!
# A chart about two points

In a connected manifold without boundary, of dimension at least three, two points lie in the range
of one chart defined on the whole vector space: the second point is dragged into a chart about the
first one.

## Main result

* `HandleCalculus.Gompf.exists_chart_pair`
-/

open Set Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ConnectedSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Two points of a connected manifold lie in one chart defined on the whole vector space. -/
theorem exists_chart_pair (hE : 2 < finrank ℝ E) (L : V ≃L[ℝ] E) {p r : M} (hpr : p ≠ r) :
    ∃ e : V → M, IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ e ∧ Injective e ∧ p ∈ range e ∧ r ∈ range e := by
  have : FiniteDimensional ℝ V := L.symm.toLinearEquiv.finiteDimensional
  have : Nontrivial V := nontrivial_of_finrank_pos (R := ℝ) (by
    rw [L.toLinearEquiv.finrank_eq]
    lia)
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨c, hpc, hc0, -, hct, hcs, hci, -⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint (I := I) L (x := p)
      BoundarylessManifold.isInteriorPoint Filter.univ_mem
  have hmem : ∀ z : V, z ∈ c.target := fun z => hct.symm ▸ mem_univ z
  have hc : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ c.symm := fun z =>
    ⟨⟨c.symm.toPartialEquiv, c.open_target, c.open_source, hci.contMDiffOn, hcs⟩, hmem z,
      fun _ _ => rfl⟩
  have hci' : Injective c.symm := fun x y h => c.symm.injOn (hmem x) (hmem y) h
  have hcp : c.symm 0 = p := by rw [← hc0, c.left_inv hpc]
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hup : c.symm u ≠ p := fun h => hu (hci' (h.trans hcp.symm))
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_univ (X := M))
  obtain ⟨γ⟩ := PathConnectedSpace.joined (⟨c.symm u, mem_univ _⟩ : (univ : Set M))
    ⟨r, mem_univ _⟩
  obtain ⟨γ', hγ', -⟩ := DiscEmbedding.exists_homotopic_compl_finite (J := I) hE
    (isOpen_univ (X := M)) isPathConnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton p)
    (a := ⟨c.symm u, mem_univ _⟩) (b := ⟨r, mem_univ _⟩) hup (fun h => hpr h.symm) γ
  obtain ⟨F⟩ := FloerAnalysis.Isotopy.exists_drag (I := I)
    (isOpen_compl_singleton (x := p)) (γ'.map continuous_subtype_val) fun t => hγ' t
  exact ⟨F.map 1 ∘ c.symm, fun z => IsLocalDiffeomorphAt.comp I M (hc z)
    ((F.map 1).isLocalDiffeomorph _), (F.map 1).injective.comp hci',
    ⟨0, by rw [comp_apply, hcp, F.map_of_notMem 1 p (by simp)]⟩, u, F.map_one⟩

end HandleCalculus.Gompf

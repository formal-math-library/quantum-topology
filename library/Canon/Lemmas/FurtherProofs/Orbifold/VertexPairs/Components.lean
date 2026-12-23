/-
The components of closed three-orbifolds which contain part of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CarriedTerm

/-!
# Components which contain part of a slice

Let a closed three-orbifold with a bundle contain part of a slice.  Its components are slices then,
and the one with this part has the metric, the bundle and the perturbation of the given slice there.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.exists_components`: the components.
-/

open scoped Manifold Quaternion
open Function Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N P : SliceDatum J} {K : Set N.Slice}

namespace SliceDatum

/-- The components of the slice `P` with other perturbations.  On the component which contains part
of the slice `N` it is that of `N`, on the others there is none. -/
private theorem exists_isCarried {j : OpenPartialHomeomorph N.Slice P.Slice}
    (h : N.bundle.IsIdentification P.bundle.toMetricBundle j) (hj : IsConnected j.source)
    (hK : IsClosed K) (hKj : K ⊆ j.source) (hN : DependsOn N.term.majorant.toFun K) :
    ∃ (κ : Type) (_ : Finite κ) (N' : κ → SliceDatum J)
      (p : ∀ k, OpenPartialHomeomorph (N' k).Slice P.Slice) (k₀ : κ)
      (i : OpenPartialHomeomorph N.Slice (N' k₀).Slice),
      (∀ k, ConnectedSpace (N' k).Slice) ∧ (∀ k, (p k).source = univ) ∧
      Pairwise (onFun Disjoint fun k => (p k).target) ∧ ⋃ k, (p k).target = univ ∧
      (∀ k, (N' k).bundle.IsIdentification P.bundle.toMetricBundle (p k)) ∧
      i.source = j.source ∧ N.bundle.IsIdentification (N' k₀).bundle.toMetricBundle i ∧
      (∀ y ∈ j.source, p k₀ (i y) = j y) ∧ N.term.IsCarried (N' k₀).term i K ∧
      (N.term.IsSmoothTerm → (N' k₀).term.IsSmoothTerm) ∧ ∀ k, k ≠ k₀ → (N' k).term = 0 := by
  classical
  have hP (k : ConnectedComponents P.Slice) : (P.inclusion k).target = P.componentPart k :=
    (P.componentPart k).openPartialHomeomorphSubtypeCoe_target inferInstance
  obtain ⟨y₀, hy₀⟩ := hj.nonempty
  let k₀ : ConnectedComponents P.Slice := ConnectedComponents.mk (j y₀)
  have hk₀ {y} (hy : y ∈ j.source) : j y ∈ (P.inclusion k₀).target := by
    rw [hP]
    exact ConnectedComponents.coe_eq_coe'.2 ((hj.isPreconnected.image j
      j.continuousOn).subset_connectedComponent (mem_image_of_mem j hy₀) (mem_image_of_mem j hy))
  let i : OpenPartialHomeomorph N.Slice (P.component k₀).Slice := j.trans (P.inclusion k₀).symm
  have his : i.source = j.source := inter_eq_left.2 fun y hy => hk₀ hy
  have hi := h.trans (P.isClopenPart_component k₀).isIdentification.symm
  obtain ⟨S, hS, hS'⟩ := N.term.exists_isCarried hi hK (hKj.trans his.ge) hN
  let t : ∀ k, SliceTerm (P.component k).bundle := update (fun k => 0) k₀ S
  let N' (k : ConnectedComponents P.Slice) : SliceDatum J := { P.component k with term := t k }
  have ht : t k₀ = S := dif_pos rfl
  refine ⟨ConnectedComponents P.Slice, inferInstance, N', P.inclusion, k₀, i,
    fun k => inferInstanceAs (ConnectedSpace (P.component k).Slice),
    fun k => (P.isClopenPart_component k).source_eq, fun k l hkl => ?_, ?_,
    fun k => (P.isClopenPart_component k).isIdentification, his, hi,
    fun y hy => (P.inclusion k₀).right_inv (hk₀ hy), ?_, ?_, fun k hk => dif_neg hk⟩
  · show Disjoint (P.inclusion k).target (P.inclusion l).target
    rw [hP, hP]
    exact disjoint_left.2 fun x hx hx' => hkl (hx.symm.trans hx')
  · refine eq_univ_of_forall fun x => mem_iUnion.2 ⟨ConnectedComponents.mk x, ?_⟩
    rw [hP]
    rfl
  · show N.term.IsCarried (t k₀) i K
    rwa [ht]
  · show N.term.IsSmoothTerm → (t k₀).IsSmoothTerm
    rwa [ht]

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace J X] [CompactSpace X] [T2Space X]
  [IsNearlyDouble J X] {T : MetricFrame J X 3} {F : QuaternionBundle T}

/-- **The components of a closed orbifold as slices.**  One of them contains the part `O` of the
slice `N`, with its metric, its bundle and its perturbation. -/
theorem exists_components {j : OpenPartialHomeomorph N.Slice X}
    (hj : N.bundle.AgreesAlong F.toMetricBundle j) {C O : Set N.Slice} (hC : IsClosed C)
    (hCj : C ⊆ j.source) (hO : IsOpen O) (hOC : O ⊆ C) (hOc : IsConnected O) (hK : IsClosed K)
    (hKO : K ⊆ O) (hN : DependsOn N.term.majorant.toFun K) :
    ∃ (κ : Type) (_ : Finite κ) (N' : κ → SliceDatum J)
      (p : ∀ k, OpenPartialHomeomorph (N' k).Slice X) (k₀ : κ)
      (i : OpenPartialHomeomorph N.Slice (N' k₀).Slice),
      (∀ k, ConnectedSpace (N' k).Slice) ∧ (∀ k, (p k).source = univ) ∧
      Pairwise (onFun Disjoint fun k => (p k).target) ∧ ⋃ k, (p k).target = univ ∧
      (∀ k, (N' k).bundle.AgreesAlong F.toMetricBundle (p k)) ∧
      i.source = O ∧ N.bundle.IsIdentification (N' k₀).bundle.toMetricBundle i ∧
      (∀ y ∈ O, p k₀ (i y) = j y) ∧ N.term.IsCarried (N' k₀).term i K ∧
      (N.term.IsSmoothTerm → (N' k₀).term.IsSmoothTerm) ∧ ∀ k, k ≠ k₀ → (N' k).term = 0 := by
  obtain ⟨T₁, F₁, s, hs, -, -, ⟨hT₁, hF₁⟩, hCs, -, h1, -⟩ := F.exists_isIdentification
    hj.isPositive hj.isCovered (C := j '' C)
    (hC.isCompact.image_of_continuousOn (j.continuousOn.mono hCj)).isClosed
    (image_subset_iff.2 fun y hy => j.map_source (hCj hy))
  have hOs {y} (hy : y ∈ O) : y ∈ j.source ∧ y ∈ s := by
    have h2 := (hCs (mem_image_of_mem j (hOC hy))).2
    exact ⟨hCj (hOC hy), by rwa [mem_preimage, j.left_inv (hCj (hOC hy))] at h2⟩
  have hjO : (j.restrOpen O hO).source = O := inter_eq_right.2 fun y hy => (hOs hy).1
  have h2 : N.bundle.IsIdentification F₁.toMetricBundle (j.restrOpen O hO) :=
    (h1.restrOpen hO).of_eqOnSource ⟨ext fun y => ⟨fun hy => ⟨⟨hy.1, (hOs hy.2).2⟩, hy.2⟩,
      fun hy => ⟨hy.1.1, hy.2⟩⟩, fun _ _ => rfl⟩
  obtain ⟨κ, hκ, N', p, k₀, i, h3, h4, h5, h6, h7, h8, h9⟩ := exists_isCarried
    (P := ⟨X, T₁, F₁, 0⟩) h2 (by rwa [hjO]) hK (by rwa [hjO]) hN
  have h10 : F.AgreesAlong F₁.toMetricBundle (.refl X) := ⟨hT₁.symm, hF₁⟩
  refine ⟨κ, hκ, N', p, k₀, i, h3, h4, h5, h6, fun k => ?_, h8.trans hjO, ?_⟩
  · have h11 := (h7 k).agreesAlong.trans h10.symm
    rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h11
  · rwa [hjO] at h9

end SliceDatum

end FurtherProofs.Orbifold

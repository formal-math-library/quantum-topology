import Canon.Lemmas.Clasper.AtlasTransport
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.TurnOver
import Canon.Published2.GraphClasper.Image

/-!
# Graph claspers of one shape

Two graph claspers with atlases of the same incidences and twists have neighbourhoods that are
diffeomorphic, with the claspers inside.  At an edge that ends at a leaf or a disk-leaf the twist
does not matter, since the chart of that constituent can be turned over.

## Main results

* `Published2.GraphClasper.exists_image_eq`: one of the claspers is the image of the other.
* `Published2.GraphClasper.exists_isAtlas_untwisted`: an atlas without twists.
-/

open Clasper Set
open scoped Manifold ContDiff

namespace Published2.GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {γ : Set M} {γ' : Set M'}

/-- **Claspers of one shape.**  Let `G` be a graph clasper and let other leaves, disk-leaves, nodes
and edges in a manifold `M'` have an atlas `χ'` with the incidences and twists of an atlas `χ` of
`G`, such that the two atlases meet the sets `γ` and `γ'` in the same points.  Then some map embeds
a neighbourhood of `G` and carries the pieces of `G` to these pieces. -/
theorem exists_image_eq [Nonempty M'] (G : Clasper.GraphClasper o γ)
    {leaf : Fin G.numLeaves → Set M'} {diskLeaf : Fin G.numDiskLeaves → Set M'}
    {node : Fin G.numNodes → Set M'} {edge : Fin G.numEdges → Set M'}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    {χ' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M'}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (h' : IsAtlas o' γ' leaf diskLeaf node edge ends twist χ')
    (hγ : ∀ c, ∀ p ∈ chartDomain c, χ' c p ∈ γ' ↔ χ c p ∈ γ) :
    ∃ φ : M → M', (∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ I'.interior M' ∧ o.PreservesAt o' φ x ∧ (φ x ∈ γ' ↔ x ∈ γ)) ∧
      (fun l => φ '' G.leaf l) = leaf ∧ (fun d => φ '' G.diskLeaf d) = diskLeaf ∧
      (fun v => φ '' G.node v) = node ∧ (fun e => φ '' G.edge e) = edge := by
  obtain ⟨φ, hφ, hinj, hs, hor⟩ := h.exists_comparison_of_corners h'
  have himg : ∀ c, ∀ A ⊆ chartDomain c, φ '' (χ c '' A) = χ' c '' A := fun c A hA => by
    rw [image_image]
    exact image_congr fun p hp => hφ c p (hA hp)
  have hsub : G.carrier ⊆ ⋃ c, χ c '' chartDomain c := by
    refine h.iUnion_image_stdStar.ge.trans (iUnion_mono fun c => image_mono ?_)
    exact stdStar_subset_chartDomain c
  refine ⟨φ, ⟨_, h.isOpen_iUnion_image, hsub, fun x hx => (hs x hx).contMDiffWithinAt, hinj,
    fun x hx => ?_⟩, funext fun l => ?_, funext fun d => ?_, funext fun v => ?_, funext fun e => ?_⟩
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [hφ c p hp]
    exact ⟨(h'.2.1 c p hp).1, hor _ hx, hγ c p hp⟩
  · rw [h.2.2.1 l, h'.2.2.1 l]
    exact himg _ _ (stdPiece_subset_chartDomain (.inl l))
  · rw [h.2.2.2.1 d, h'.2.2.2.1 d]
    exact himg _ _ (stdPiece_subset_chartDomain (.inr (.inl d)))
  · rw [h.2.2.2.2.1 v, h'.2.2.2.2.1 v]
    exact himg _ _ (stdPiece_subset_chartDomain (.inr (.inr v)))
  · have he : (ends (ends.symm (e, false))).1 = e := by rw [Equiv.apply_symm_apply]
    rw [← he, h.2.2.2.2.2.1, h'.2.2.2.2.2.1]
    exact himg _ _ (slotRot_image_stdBand_subset_chartDomain _)

variable {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

omit [CompleteSpace E] in
/-- **Untwisted atlases.**  If the second end of every edge lies at a leaf or a disk-leaf, then the
clasper has an atlas of the same incidences without twists: the charts of these constituents are
turned over where necessary. -/
theorem exists_isAtlas_untwisted (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hends : ∀ v, (ends (.inr (.inr v))).2 = false) :
    ∃ S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool, IsAtlas o γ leaf diskLeaf node edge ends (fun _ => false)
      fun c => χ c ∘ turn (S c) := by
  let S : Fin nl ⊕ Fin nd ⊕ Fin nn → Bool := Sum.elim
    (fun l => (ends (.inl l)).2 && twist (ends (.inl l)).1)
    (Sum.elim (fun d => (ends (.inr (.inl d))).2 && twist (ends (.inr (.inl d))).1) fun _ => false)
  have hS : ∀ x, S (endConstituent x) = ((ends x).2 && twist (ends x).1) := by
    rintro (l | d | v)
    · rfl
    · rfl
    · rw [hends v]
      rfl
  have h1 : (turnPlace S).trans ends = ends := by
    refine Equiv.ext fun x => congrArg ends ?_
    rcases x with l | d | ⟨v, k⟩ <;> rfl
  have h2 : turnTwist ends twist S = fun _ => false := funext fun e => by
    simp [turnTwist, hS]
  have h3 := h.turn S
  rw [h1, h2] at h3
  exact ⟨S, h3⟩

end Published2.GraphClasper

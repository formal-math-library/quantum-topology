/-
Systems of curves moved inside the cells of a banded graph.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.CellWalk

/-!
# Systems of curves moved inside their cells

A system of curves through the cells of a banded graph which is moved without leaving its cells,
and rests in the ends of strands, joins the same ends of strands in every cell.

## Main results

* `FurtherTheorems.GraphLikeBasis.isPaired_of_moved`.
-/

open scoped Manifold ContDiff Topology
open Set Skein FurtherTheory.ColouredRelUnique

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A map is continuous on the image of a compact set when its composition is on the set. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) {g : Y → Z} (h : ContinuousOn (g ∘ f) K) :
    ContinuousOn g (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hut⟩ := continuousOn_iff_isClosed.1 h t ht
  refine ⟨f '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  rw [inter_eq_left.2 (image_mono inter_subset_right), ← hut]
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨x, ⟨hy, hx⟩, rfl⟩
  · rintro ⟨x, ⟨hy, hx⟩, rfl⟩
    exact ⟨hy, x, hx, rfl⟩

variable {F X : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [TopologicalSpace X] {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ} {K : Set X}
  {f f' : X → F} {C' : Set F}

/-- The system of curves `f '' K` is **moved inside its cells** to `f' '' K`. -/
structure IsMovedInCells (G : StripGraph F nV nE) (colour : Fin nE → ℕ) (K : Set X)
    (f f' : X → F) : Prop where
  /-- The parameters are compact. -/
  isCompact : IsCompact K
  /-- The first system is continuous. -/
  continuousOn : ContinuousOn f K
  /-- The second system is continuous. -/
  continuousOn' : ContinuousOn f' K
  /-- The same points are joined. -/
  eq_iff : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ f' x = f' y
  /-- No point leaves its cells. -/
  mem_iff : ∀ x ∈ K, ∀ c, f' x ∈ closedCell G c ↔ f x ∈ closedCell G c
  /-- The ends of strands rest. -/
  rest : ∀ x ∈ K, f x ∈ marks G colour ∨ f' x ∈ marks G colour → f' x = f x

omit [T2Space F] in
/-- The order of the two systems does not matter. -/
theorem IsMovedInCells.symm (h : IsMovedInCells G colour K f f') :
    IsMovedInCells G colour K f' f :=
  ⟨h.isCompact, h.continuousOn', h.continuousOn, fun x hx y hy => (h.eq_iff x hx y hy).symm,
    fun x hx c => (h.mem_iff x hx c).symm, fun x hx hm => (h.rest x hx hm.symm).symm⟩

/-- A moved component contains the ends of strands of the given one. -/
theorem IsMovedInCells.component_subset (h : IsMovedInCells G colour K f f') {x : X} (hx : x ∈ K)
    {c : Fin nV ⊕ Fin nE} (hxc : f x ∈ closedCell G c) :
    connectedComponentIn (f '' K ∩ closedCell G c) (f x) ∩ cellMarks G colour c ⊆
      connectedComponentIn (f' '' K ∩ closedCell G c) (f' x) ∩ cellMarks G colour c := by
  classical
  let μ : F → F := fun z => if hz : z ∈ f '' K then f' hz.choose else z
  have hμ : ∀ y ∈ K, μ (f y) = f' y := fun y hy => by
    have hz : f y ∈ f '' K := mem_image_of_mem f hy
    simp only [μ, dif_pos hz]
    exact (h.eq_iff _ hz.choose_spec.1 y hy).1 hz.choose_spec.2
  have hμc : ContinuousOn μ (f '' K) :=
    continuousOn_image_of_comp h.isCompact h.continuousOn (h.continuousOn'.congr hμ)
  rintro z ⟨hz, hzm⟩
  refine ⟨?_, hzm⟩
  have hsub := connectedComponentIn_subset (f '' K ∩ closedCell G c) (f x)
  have hT : μ '' connectedComponentIn (f '' K ∩ closedCell G c) (f x) ⊆
      connectedComponentIn (f' '' K ∩ closedCell G c) (f' x) := by
    refine (isPreconnected_connectedComponentIn.image μ (hμc.mono fun y hy =>
      (hsub hy).1)).subset_connectedComponentIn
      ⟨f x, mem_connectedComponentIn ⟨mem_image_of_mem f hx, hxc⟩, hμ x hx⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨⟨w, hw, rfl⟩, hyc⟩ := hsub hy
    rw [hμ w hw]
    exact ⟨mem_image_of_mem f' hw, (h.mem_iff w hw c).2 hyc⟩
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := hsub hz
  have h1 := hT (mem_image_of_mem μ hz)
  rwa [hμ w hw, h.rest w hw (.inl (cellMarks_subset c hzm))] at h1

/-- A moved component has the ends of strands of the given one. -/
theorem IsMovedInCells.component_eq (h : IsMovedInCells G colour K f f') {x : X} (hx : x ∈ K)
    {c : Fin nV ⊕ Fin nE} (hxc : f x ∈ closedCell G c) :
    connectedComponentIn (f' '' K ∩ closedCell G c) (f' x) ∩ cellMarks G colour c =
      connectedComponentIn (f '' K ∩ closedCell G c) (f x) ∩ cellMarks G colour c :=
  (h.symm.component_subset hx ((h.mem_iff x hx c).2 hxc)).antisymm (h.component_subset hx hxc)

/-- A moved system of curves runs through the cells. -/
theorem IsMovedInCells.isCellSystem (h : IsMovedInCells G colour K f f')
    (hC : IsCellSystem G colour (f '' K)) : IsCellSystem G colour (f' '' K) := by
  refine ⟨fun e b => Subset.antisymm ?_ ?_, fun c hc => ?_⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, s, hs, hsy⟩
    have hq : ∀ b : Bool, ((if b then 1 else 0 : ℝ), s) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      fun b => ⟨by cases b <;> simp, hs⟩
    have h1 : f' y ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) := ⟨_, hq b, hsy⟩
    have h2 : f' y ∈ G.disc (G.ends e b) := by
      have : f' y ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc (G.ends e b) := by
        rw [G.strip_inter_disc]
        exact ⟨b, rfl, s, hs, hsy⟩
      exact this.2
    have h3 : f y ∈ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc (G.ends e b) :=
      ⟨(h.mem_iff y hy (.inr e)).1 h1, (h.mem_iff y hy (.inl _)).1 h2⟩
    rw [G.strip_inter_disc] at h3
    obtain ⟨b', -, s', hs', he⟩ := h3
    obtain ⟨k, hk⟩ : f y ∈ range (G.endPoint colour e b') :=
      (hC.gate e b') ▸ ⟨mem_image_of_mem f hy, s', hs', he⟩
    have h4 : f' y = f y := h.rest y hy (.inl ⟨e, b', k, hk.symm⟩)
    have h5 : f y ∈ f '' K ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 :=
      ⟨mem_image_of_mem f hy, s, hs, hsy.trans h4⟩
    rw [hC.gate] at h5
    rwa [h4]
  · rintro _ ⟨k, rfl⟩
    have h1 : G.endPoint colour e b k ∈
        f '' K ∩ (fun s => G.strip e (if b then 1 else 0, s)) '' Icc (-1) 1 := by
      rw [hC.gate]
      exact mem_range_self k
    obtain ⟨⟨y, hy, hye⟩, h2⟩ := h1
    exact ⟨⟨y, hy, (h.rest y hy (.inl ⟨e, b, k, hye⟩)).trans hye⟩, h2⟩
  · rintro _ ⟨⟨y, hy, rfl⟩, hyc⟩
    have hyc' := (h.mem_iff y hy c).1 hyc
    rw [h.component_eq hy hyc']
    exact hC.pair c hc _ ⟨mem_image_of_mem f hy, hyc'⟩

/-- **A system of curves moved inside its cells joins the same ends.** -/
theorem isPaired_of_moved (h : IsMovedInCells G colour K f f')
    (hC : IsPaired G colour (f '' K) C') : IsPaired G colour (f' '' K) C' := by
  refine ⟨h.isCellSystem hC.left, hC.right, fun c hc p hp => ?_⟩
  rw [← hC.same c hc p hp]
  obtain ⟨e, b, k, hk⟩ := cellMarks_subset c hp
  obtain ⟨y, hy, rfl⟩ : p ∈ f '' K := hk ▸ hC.left.endPoint_mem e b k
  have h1 := h.rest y hy (.inl ⟨e, b, k, hk⟩)
  have hyc : f y ∈ closedCell G c := by
    rcases c with v | e'
    · obtain ⟨h', hh', k', he⟩ := hp
      rw [← he]
      have h2 : G.endPoint colour h'.1 h'.2 k' ∈
          G.strip h'.1 '' (Icc 0 1 ×ˢ Icc (-1) 1) ∩ G.disc v := by
        rw [G.strip_inter_disc]
        exact ⟨h'.2, (Finset.mem_filter.1 hh').2, _,
          Ioo_subset_Icc_self (cableCentre_mem_Ioo k'), rfl⟩
      exact h2.2
    · obtain ⟨i | i, hi⟩ := hp <;> rw [← hi]
      · exact G.endPoint_mem_strip colour e' false i
      · exact G.endPoint_mem_strip colour e' true i
  have h2 := h.component_eq hy hyc
  rwa [h1] at h2

end FurtherTheorems.GraphLikeBasis

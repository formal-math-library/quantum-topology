/-
Parts of a graph clasper made of whole components: those of the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Restrict
import Canon.Published2.GraphClasper.Components

/-!
# Components of graph claspers

The proofs and the official files each form a graph clasper from some components of a graph clasper.
The proofs choose a set of constituents that contains with each constituent those joined to it; the
official files choose a subset of the manifold and keep the components that lie in it.  A graph
clasper of the proofs is given by charts, an official one by a surface with an atlas of star charts,
and an atlas turns an official clasper into one of the proofs.  This file shows that the two parts
correspond when the subset is the union of the chosen constituents and the edges at them.

## Main result

* `Published2.Links.GraphClasper.exists_restrict_toOtherClasper`
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

open Clasper (IsAtlas kindOf constituentEquiv endConstituent endPlace endSlot stdStar)
open Clasper.ModelBridge (forthModel)

/-- Two injective maps with the same range differ by a bijection. -/
theorem exists_equiv_of_range_eq {α β δ : Type*} {f : α → δ} {g : β → δ} (hf : Injective f)
    (hg : Injective g) (h : range f = range g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a :=
  ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm),
    fun _ => congrArg Subtype.val ((Equiv.ofInjective g hg).apply_symm_apply _)⟩

section Atlas

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
  {K : Set (Fin nl ⊕ Fin nd ⊕ Fin nn)}

/-- The star of a constituent consists of the constituent and the edges at it.  The stars of a set
`K` of constituents that contains with each constituent those joined to it contain the component
of a point of a star exactly if this star is one of them. -/
theorem connectedComponentIn_subset_iff
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hK : ∀ x y, (ends x).1 = (ends y).1 → (endConstituent x ∈ K ↔ endConstituent y ∈ K))
    {c : Fin nl ⊕ Fin nd ⊕ Fin nn} {z : M} (hz : z ∈ χ c '' stdStar c) :
    connectedComponentIn (⋃ c, χ c '' stdStar c) z ⊆ ⋃ c ∈ K, χ c '' stdStar c ↔ c ∈ K := by
  have hclosed : ∀ K : Set (Fin nl ⊕ Fin nd ⊕ Fin nn), IsClosed (⋃ c ∈ K, χ c '' stdStar c) :=
    fun K => (Set.toFinite K).isClosed_biUnion fun c _ =>
      ((Clasper.isCompact_stdStar c).image_of_continuousOn
        ((h.1 c).continuousOn.mono (Clasper.stdStar_subset_chartDomain c))).isClosed
  have hdisj : Disjoint (⋃ c ∈ K, χ c '' stdStar c) (⋃ c ∈ Kᶜ, χ c '' stdStar c) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨c, hc, p, hp, rfl⟩ := mem_iUnion₂.1 hy
    obtain ⟨c', hc', p', hp', e⟩ := mem_iUnion₂.1 hy'
    rcases (h.2.2.2.2.2.2.1 c' c p' p (Clasper.stdStar_subset_chartDomain c' hp')
      (Clasper.stdStar_subset_chartDomain c hp)).1 e with ⟨rfl, -⟩ | ⟨x, y, -, hxy, rfl, rfl, -⟩
    · exact hc' hc
    · exact hc' ((hK x y hxy).2 hc)
  have hmem : z ∈ connectedComponentIn (⋃ c, χ c '' stdStar c) z :=
    mem_connectedComponentIn (mem_iUnion.2 ⟨c, hz⟩)
  constructor
  · intro hsub
    by_contra hc
    exact disjoint_left.1 hdisj (hsub hmem) (mem_iUnion₂.2 ⟨c, hc, hz⟩)
  · intro hc
    have hcov : connectedComponentIn (⋃ c, χ c '' stdStar c) z ⊆
        (⋃ c ∈ K, χ c '' stdStar c) ∪ ⋃ c ∈ Kᶜ, χ c '' stdStar c := by
      refine (connectedComponentIn_subset _ _).trans fun y hy => ?_
      obtain ⟨c, hy⟩ := mem_iUnion.1 hy
      by_cases hcK : c ∈ K
      · exact Or.inl (mem_iUnion₂.2 ⟨c, hcK, hy⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨c, hcK, hy⟩)
    exact (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hclosed K) (hclosed Kᶜ) hcov (by rw [hdisj.inter_eq, inter_empty])).resolve_right fun h' =>
        disjoint_left.1 hdisj (mem_iUnion₂.2 ⟨c, hc, hz⟩) (h' hmem)

end Atlas

section Index

variable {a b c a' b' c' : ℕ} (i : Fin a' ↪ Fin a) (j : Fin b' ↪ Fin b) (k : Fin c' ↪ Fin c)

/-- A chosen constituent keeps its kind. -/
theorem kindOf_map (v : Fin a' ⊕ Fin b' ⊕ Fin c') :
    kindOf (Sum.map i (Sum.map j k) v) = kindOf v := by
  rcases v with v | v | v <;> rfl

/-- The place of an end of a chosen constituent. -/
theorem map_endPlace (v : Fin a' ⊕ Fin b' ⊕ Fin c') (m : Fin (kindOf v).numEnds)
    (m' : Fin (kindOf (Sum.map i (Sum.map j k) v)).numEnds) (h : (m : ℕ) = m') :
    Sum.map i (Sum.map j (Prod.map k id)) (endPlace v m) =
      endPlace (Sum.map i (Sum.map j k) v) m' := by
  rcases v with v | v | v
  · rfl
  · rfl
  · obtain rfl : m = m' := Fin.ext h
    rfl

/-- The constituent at a place of the chosen constituents. -/
theorem endConstituent_map (x : Fin a' ⊕ Fin b' ⊕ Fin c' × Fin 3) :
    endConstituent (Sum.map i (Sum.map j (Prod.map k id)) x) =
      Sum.map i (Sum.map j k) (endConstituent x) := by
  rcases x with x | x | x <;> rfl

/-- The slot of a place of the chosen constituents. -/
theorem endSlot_map (x : Fin a' ⊕ Fin b' ⊕ Fin c' × Fin 3) :
    endSlot (Sum.map i (Sum.map j (Prod.map k id)) x) = endSlot x := by
  rcases x with x | x | x <;> rfl

end Index

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}

/-- **The parts of graph claspers agree.**  Let `G` be an official graph clasper with an atlas `h`,
let `P` be the clasper of the proofs given by this atlas, and let `A` be a set of constituents that
contains with each constituent those joined to it.  Let `U` be the union of these constituents and
of the edges at them.  Then the star charts at `A` are an atlas of the official clasper `G'` of the
components of `G` in `U`, and the clasper of the proofs given by this atlas is the part of `P` on
`A`, up to the bijections `σ` of the constituents and `τ` of the edges: the kinds, the charts and
the ends of the edges are the same. -/
theorem exists_restrict_toOtherClasper {G : Clasper.GraphClasper o γ}
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
      Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    {A : Set (Fin (h.toOtherClasper forthModel).numConstituents)}
    (hA : (h.toOtherClasper forthModel).IsUnionOfComponents A) :
    let P := (h.toOtherClasper forthModel).restrict hA
    let U := ⋃ v ∈ A, χ (constituentEquiv _ _ _ v) '' stdStar (constituentEquiv _ _ _ v)
    let G' := Published2.GraphClasper.componentsIn G U
    ∃ ends' twist' χ', ∃ (h' : IsAtlas o γ G'.leaf G'.diskLeaf G'.node G'.edge ends' twist' χ')
      (σ : Fin P.numConstituents ≃ Fin (h'.toOtherClasper forthModel).numConstituents)
      (τ : Fin P.numEdges ≃ Fin (h'.toOtherClasper forthModel).numEdges),
      let P' := h'.toOtherClasper forthModel
      (∀ v, P'.kind (σ v) = P.kind v ∧ P'.constituentChart (σ v) = P.constituentChart v) ∧
      (∀ e, P'.edgeChart (τ e) = P.edgeChart e) ∧
      ∀ v (i : Fin (P.kind v).numEnds) (j : Fin (P'.kind (σ v)).numEnds),
        (i : ℕ) = j → P'.endEquiv ⟨σ v, j⟩ = Prod.map τ id (P.endEquiv ⟨v, i⟩) := by
  intro P U G'
  -- the constituents in `A`
  let K : Set (Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
    {c | (constituentEquiv _ _ _).symm c ∈ A}
  have hKA : ∀ v, constituentEquiv _ _ _ v ∈ K ↔ v ∈ A := fun v => by
    rw [mem_ofPred, Equiv.symm_apply_apply]
  have hK : ∀ x y, (ends x).1 = (ends y).1 → (endConstituent x ∈ K ↔ endConstituent y ∈ K) :=
    fun x y hxy => hA _ _ ((h.adjacent_toOtherClasper_iff forthModel _ _).2
      ⟨x, y, (Equiv.apply_symm_apply _ _).symm, (Equiv.apply_symm_apply _ _).symm, hxy⟩)
  have hU : U = ⋃ c ∈ K, χ c '' stdStar c := by
    refine subset_antisymm (iUnion₂_subset fun v hv => ?_) (iUnion₂_subset fun c hc => ?_)
    · exact subset_biUnion_of_mem (u := fun c => χ c '' stdStar c) ((hKA v).2 hv)
    · exact fun z hz => mem_iUnion₂.2 ⟨_, hc, by rwa [Equiv.apply_symm_apply]⟩
  -- the pieces whose component lies in `U`
  have key : ∀ c {B : Set M}, B.Nonempty → B ⊆ χ c '' stdStar c →
      ((∀ x ∈ B, connectedComponentIn G.carrier x ⊆ U) ↔ c ∈ K) := by
    intro c B hB hBc
    rw [hU, show G.carrier = ⋃ c, χ c '' stdStar c from h.iUnion_image_stdStar.symm]
    exact ⟨fun hx => (connectedComponentIn_subset_iff h hK (hBc hB.some_mem)).1 (hx _ hB.some_mem),
      fun hc x hx => (connectedComponentIn_subset_iff h hK (hBc hx)).2 hc⟩
  have hpiece : ∀ c, (∀ x ∈ Sum.elim G.leaf (Sum.elim G.diskLeaf G.node) c,
      connectedComponentIn G.carrier x ⊆ U) ↔ c ∈ K := fun c => by
    rw [h.constituent_eq]
    refine key c (Nonempty.image _ ⟨(0, 1), ?_⟩) (image_mono subset_union_left)
    rcases c with c | c | c
    exacts [Clasper.zero_one_mem_stdAnnulus, Clasper.zero_one_mem_stdDisc,
      Clasper.zero_one_mem_stdDisc]
  have hedge : ∀ x, (∀ z ∈ G.edge (ends x).1, connectedComponentIn G.carrier z ⊆ U) ↔
      endConstituent x ∈ K := fun x => by
    refine key _ (G.edge_nonempty _) ?_
    rw [h.2.2.2.2.2.1 x]
    exact image_mono (subset_union_of_subset_right (subset_iUnion (fun y : {y //
      endConstituent y = endConstituent x} => Clasper.slotRot (endSlot y.1) '' Clasper.stdBand)
        ⟨x, rfl⟩) _)
  let i := ((GraphClasper.indices (fun x => connectedComponentIn G.carrier x ⊆ U)
    G.leaf).orderEmbOfFin rfl).toEmbedding
  let j := ((GraphClasper.indices (fun x => connectedComponentIn G.carrier x ⊆ U)
    G.diskLeaf).orderEmbOfFin rfl).toEmbedding
  let k := ((GraphClasper.indices (fun x => connectedComponentIn G.carrier x ⊆ U)
    G.node).orderEmbOfFin rfl).toEmbedding
  let l := ((GraphClasper.indices (fun x => connectedComponentIn G.carrier x ⊆ U)
    G.edge).orderEmbOfFin rfl).toEmbedding
  have hrange : ∀ c, c ∈ range (Sum.map i (Sum.map j k)) ↔ c ∈ K := fun c => by
    refine Iff.trans ?_ (hpiece c)
    rcases c with c | c | c
    · refine Iff.trans ?_ GraphClasper.mem_range_indices
      simp [i, -Finset.range_orderEmbOfFin]
    · refine Iff.trans ?_ GraphClasper.mem_range_indices
      simp [j, -Finset.range_orderEmbOfFin]
    · refine Iff.trans ?_ GraphClasper.mem_range_indices
      simp [k, -Finset.range_orderEmbOfFin]
  obtain ⟨ends', h', hends⟩ := h.comp_embedding i j k l fun x =>
    GraphClasper.mem_range_indices.trans ((hedge x).trans (hrange _).symm)
  -- the constituents and the edges of the two claspers
  have hf : Injective (Sum.map i (Sum.map j k)) :=
    i.injective.sumMap (j.injective.sumMap k.injective)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq
    (f := fun v => constituentEquiv G.numLeaves G.numDiskLeaves G.numNodes
      ((h.toOtherClasper forthModel).restrictConstituent A v).1)
    (g := fun w => Sum.map i (Sum.map j k) (constituentEquiv _ _ _ w))
    ((constituentEquiv _ _ _).injective.comp
      (Subtype.val_injective.comp (Equiv.injective _)))
    (hf.comp (constituentEquiv _ _ _).injective) <| by
      ext c
      refine Iff.trans ?_ ((hrange c).symm.trans ?_)
      · constructor
        · rintro ⟨v, rfl⟩
          exact (hKA _).2 (Subtype.prop _)
        · intro hc
          obtain ⟨v, hv⟩ := ((h.toOtherClasper forthModel).restrictConstituent A).surjective ⟨_, hc⟩
          exact ⟨v, (congrArg (fun w => constituentEquiv _ _ _ w.1) hv).trans
            (Equiv.apply_symm_apply _ _)⟩
      · exact ((constituentEquiv _ _ _).surjective.range_comp (Sum.map i (Sum.map j k))).symm ▸
          Iff.rfl
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq
    (f := fun e => ((h.toOtherClasper forthModel).restrictEdge A e).1) (g := l)
    (Subtype.val_injective.comp (Equiv.injective _)) l.injective <| by
      ext e
      obtain ⟨v, m, hv⟩ : ∃ v m, (h.toOtherClasper forthModel).attach (e, false) = ⟨v, m⟩ :=
        ⟨_, _, rfl⟩
      have he : ends (endPlace (constituentEquiv _ _ _ v) m) = (e, false) :=
        (congrArg (h.toOtherClasper forthModel).endEquiv hv).symm.trans
          ((h.toOtherClasper forthModel).endEquiv.apply_symm_apply _)
      have h1 : ∀ x c, ends x = (e, false) → endConstituent x = c →
          ((∀ z ∈ G.edge e, connectedComponentIn G.carrier z ⊆ U) ↔ c ∈ K) := by
        rintro x _ hx rfl
        have := hedge x
        rwa [hx] at this
      have h2 := ((h1 _ _ he (Clasper.endConstituent_endPlace _ _)).trans (hKA v)).symm
      refine Iff.trans ?_ (h2.trans GraphClasper.mem_range_indices.symm)
      rw [show v = ((h.toOtherClasper forthModel).attach (e, false)).1 by rw [hv]]
      constructor
      · rintro ⟨e', rfl⟩
        exact ((h.toOtherClasper forthModel).restrictEdge A e').2
      · intro he'
        obtain ⟨e', h3⟩ := ((h.toOtherClasper forthModel).restrictEdge A).surjective ⟨e, he'⟩
        exact ⟨e', congrArg Subtype.val h3⟩
  have hband : ∀ e, IsAtlas.bandChart ends' (χ ∘ Sum.map i (Sum.map j k)) e =
      IsAtlas.bandChart ends χ (l e) := fun e => by
    have hx : ends.symm (l e, false) =
        Sum.map i (Sum.map j (Prod.map k id)) (ends'.symm (e, false)) := by
      rw [Equiv.symm_apply_eq, ← hends, Equiv.apply_symm_apply]
      rfl
    funext q
    rw [IsAtlas.bandChart, IsAtlas.bandChart, hx, endConstituent_map, endSlot_map]
    rfl
  let F (c) := χ c ∘ forthModel.chart (kindOf c) ∘ forthModel.squeeze (kindOf c)
  refine ⟨ends', _, _, h', σ, τ, fun v => ⟨?_, ?_⟩, fun e => ?_, fun v m m' hm => ?_⟩
  · exact (kindOf_map i j k _).symm.trans (congrArg kindOf (hσ v))
  · refine Eq.trans ?_ (congrArg F (hσ v))
    simp only [F, kindOf_map]
    rfl
  · refine Eq.trans ?_ (congrArg (fun e => IsAtlas.bandChart ends χ e ∘ forthModel.edge (twist e) ∘
      forthModel.edgeSqueeze) (hτ e))
    rw [← hband]
    rfl
  · have hplace : ∀ {c c' : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes} (_ : c = c')
        (n : Fin (kindOf c).numEnds) (n' : Fin (kindOf c').numEnds), (n : ℕ) = n' →
          endPlace c n = endPlace c' n' := by
      rintro c _ rfl n n' e
      rw [Fin.ext e]
    have hy : ∀ y, Prod.map l id (Prod.map τ id y) =
        (h.toOtherClasper forthModel).restrictEnd A y := fun y => Prod.ext (hτ y.1) rfl
    refine l.injective.prodMap injective_id (Eq.trans ?_ ((hy _).trans
      ((h.toOtherClasper forthModel).restrictEnd_restrictEnds hA v m)).symm)
    refine (hends _).trans (congrArg ends ?_)
    exact (map_endPlace i j k _ m' (Fin.cast (congrArg _ (kindOf_map i j k _).symm) m') rfl).trans
      (hplace (hσ v) _ m hm.symm)

end Published2.Links.GraphClasper

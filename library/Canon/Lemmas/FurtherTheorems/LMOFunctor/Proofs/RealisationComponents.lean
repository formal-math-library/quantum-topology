/-
The components of the surface of a topological realisation are those of its diagram.
-/
import Canon.FiniteTypeFoundations.FiniteType.Realisation
import Canon.Lemmas.Clasper.ChartOpen
import Canon.Lemmas.Clasper.LeafPartner
import Canon.Models.FurtherTheory.LoopGrading
import Canon.Models.FurtherTheorems.LMOFunctor.ClasperParts

/-!
# The components of a topological realisation

The connected components of the surface of a graph clasper are those of the graph whose vertices are
the leaves, the disk-leaves and the nodes.  So a topological realisation of a Jacobi diagram has as
many components as the diagram.

## Main results

* `FurtherTheorems.LMOFunctor.card_connectedComponents_of_isAtlas`: the components of a surface with an
  atlas of star charts.
* `FurtherTheorems.LMOFunctor.card_connectedComponents_of_isTopologicalRealisation`: those of a
  topological realisation.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.LoopGrading FurtherTheorems.ClasperComponents
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

section Atlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- **The components of a surface with an atlas of star charts** are those of the graph of its
constituents. -/
theorem card_connectedComponents_of_isAtlas
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {S : Set M}
    (hS : S = (⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) {X : Type*}
    {r : Setoid X} (φ : X ≃ Fin nl ⊕ Fin nd ⊕ Fin nn)
    (hr : ∀ a b, r a b ↔ Relation.EqvGen (IsJoined ends) (φ a) (φ b)) :
    Nat.card (ConnectedComponents S) = Nat.card (Quotient r) := by
  have hstar : S = ⋃ c, χ c '' stdStar c := hS.trans h.iUnion_image_stdStar.symm
  have hpiece : ∀ c, piece leaf diskLeaf node c ⊆ S := fun c => by
    rw [hstar, piece_eq h]
    exact (image_mono subset_union_left).trans (subset_iUnion (fun c => χ c '' stdStar c) c)
  have hpt : ∀ c, χ c (0, 1) ∈ piece leaf diskLeaf node c := fun c => by
    rw [piece_eq h]
    rcases c with l | d | v
    exacts [⟨_, zero_one_mem_stdAnnulus, rfl⟩, ⟨_, zero_one_mem_stdDisc, rfl⟩,
      ⟨_, zero_one_mem_stdDisc, rfl⟩]
  have hK : ∀ y ∈ S, IsComponentUnion S (connectedComponentIn S y) := fun y _ =>
    ⟨connectedComponentIn_subset _ _, fun T hT hT' ⟨z, hz, hzK⟩ => by
      rw [connectedComponentIn_eq hzK]
      exact hT'.subset_connectedComponentIn hz hT⟩
  have hmem : ∀ x y : S, (x : ConnectedComponents S) = y ↔ x.1 ∈ connectedComponentIn S y := by
    intro x y
    rw [ConnectedComponents.coe_eq_coe', connectedComponentIn_eq_image y.2]
    exact Subtype.val_injective.mem_set_image.symm
  let p : Fin nl ⊕ Fin nd ⊕ Fin nn → S := fun c => ⟨χ c (0, 1), hpiece c (hpt c)⟩
  -- joined constituents lie in one component
  have hjoin : ∀ c c', IsJoined ends c c' →
      (p c : ConnectedComponents S) = (p c' : ConnectedComponents S) := by
    rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
    have hKx := hK _ (p (endConstituent y)).2
    refine (hmem _ _).2 ((edge_subset_iff h hS hKx x).1 ?_ (hpt _))
    rw [hxy]
    exact (edge_subset_iff h hS hKx y).2 (hKx.2 _ (hpiece _) (isConnected_piece h _).isPreconnected
      ⟨_, hpt _, mem_connectedComponentIn (p (endConstituent y)).2⟩)
  -- constituents in one component are reached from each other
  have hreach : ∀ c c', (p c' : ConnectedComponents S) = (p c : ConnectedComponents S) →
      Relation.EqvGen (IsJoined ends) c c' := by
    intro c c' e
    let V : Set M := ⋃ b, ⋃ _ : Relation.EqvGen (IsJoined ends) c b, χ b '' chartDomain b
    let W : Set M := ⋃ b, ⋃ _ : ¬ Relation.EqvGen (IsJoined ends) c b, χ b '' chartDomain b
    have ho : ∀ b, IsOpen (χ b '' chartDomain b) := fun b =>
      h.isOpen_image b (isOpen_chartDomain b) subset_rfl
    have hVW : Disjoint V W := by
      refine Set.disjoint_left.2 fun m hV hW => ?_
      obtain ⟨b, hb, q, hq, rfl⟩ := mem_iUnion₂.1 hV
      obtain ⟨b', hb', q', hq', e⟩ := mem_iUnion₂.1 hW
      rcases (h.2.2.2.2.2.2.1 _ _ _ _ hq hq').1 e.symm with
        ⟨rfl, -⟩ | ⟨x, y, -, hxy, rfl, rfl, -⟩
      · exact hb' hb
      · exact hb' (.trans _ _ _ hb (.rel _ _ ⟨x, y, hxy, rfl, rfl⟩))
    have hcov : S ⊆ V ∪ W := by
      rw [hstar]
      refine iUnion_subset fun b => (image_mono (stdStar_subset_chartDomain b)).trans ?_
      by_cases hb : Relation.EqvGen (IsJoined ends) c b
      · exact fun m hm => Or.inl (mem_iUnion₂.2 ⟨b, hb, hm⟩)
      · exact fun m hm => Or.inr (mem_iUnion₂.2 ⟨b, hb, hm⟩)
    have hCV : connectedComponentIn S (χ c (0, 1)) ⊆ V :=
      isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (isOpen_iUnion fun b => isOpen_iUnion fun _ => ho b)
        (isOpen_iUnion fun b => isOpen_iUnion fun _ => ho b) hVW
        ((connectedComponentIn_subset _ _).trans hcov)
        ⟨_, mem_connectedComponentIn (p c).2,
          mem_iUnion₂.2 ⟨c, .refl _, _, zero_one_mem_chartDomain c, rfl⟩⟩
    by_contra hn
    exact Set.disjoint_left.1 hVW (hCV ((hmem _ _).1 e))
      (mem_iUnion₂.2 ⟨c', hn, _, zero_one_mem_chartDomain c', rfl⟩)
  have hgen : ∀ c c', Relation.EqvGen (IsJoined ends) c c' →
      (p c : ConnectedComponents S) = (p c' : ConnectedComponents S) := by
    intro c c' hc
    induction hc with
    | rel _ _ hc => exact hjoin _ _ hc
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun a => (p (φ a) :
    ConnectedComponents S)) fun a b hab => hgen _ _ ((hr a b).1 hab)) ⟨?_, fun q => ?_⟩)).symm
  · rintro ⟨a⟩ ⟨b⟩ e
    exact Quotient.sound ((hr a b).2 (hreach _ _ e.symm))
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe q
    have key : ∀ c, (∃ T ⊆ S, IsPreconnected T ∧ y.1 ∈ T ∧
        (T ∩ piece leaf diskLeaf node c).Nonempty) → ∃ a : Quotient r,
          Quotient.lift (fun a => (p (φ a) : ConnectedComponents S)) (fun a b hab =>
            hgen _ _ ((hr a b).1 hab)) a = (y : ConnectedComponents S) := by
      rintro c ⟨T, hT, hT', hyT, hne⟩
      refine ⟨Quotient.mk _ (φ.symm c), ?_⟩
      show (p (φ (φ.symm c)) : ConnectedComponents S) = y
      rw [φ.apply_symm_apply]
      refine (hmem _ _).2 ?_
      obtain ⟨z, hzT, hz⟩ := hne
      have hTK := hT'.subset_connectedComponentIn hyT hT
      exact (hK _ y.2).2 _ (hpiece c) (isConnected_piece h c).isPreconnected ⟨z, hz, hTK hzT⟩
        (hpt c)
    have hp : ∀ c, y.1 ∈ piece leaf diskLeaf node c → _ := fun c hc => key c
      ⟨_, hpiece c, (isConnected_piece h c).isPreconnected, hc, _, hc, hc⟩
    rcases hS.subset y.2 with ((hy | hy) | hy) | hy <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    · exact hp (.inl i) hi
    · exact hp (.inr (.inl i)) hi
    · exact hp (.inr (.inr i)) hi
    · obtain ⟨x, hx⟩ := ends.surjective (i, false)
      obtain rfl : (ends x).1 = i := congrArg Prod.fst hx
      obtain ⟨z, hz, hz'⟩ := piece_inter_edge h x
      refine key (endConstituent x) ⟨_, ?_, (isConnected_edge h x).isPreconnected, hi, z, hz', hz⟩
      rw [hS]
      exact fun q hq => Or.inr (mem_iUnion.2 ⟨_, hq⟩)

end Atlas

/-- **A topological realisation has as many components as its diagram.** -/
theorem card_connectedComponents_of_isTopologicalRealisation {g f n m : ℕ} {M : Cobordism g f}
    {D : Jacobi.Diagram (Fin n) (Fin m)} {col : Fin m → Fin g ⊕ Fin f} {P : M.InteriorPiece}
    {C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    (hC : IsTopologicalRealisation D col P C) :
    Nat.card (ConnectedComponents C.carrier) = Nat.card (Quotient (componentSetoid D)) := by
  obtain ⟨node, ends, χ, -, hd, hχ, leaf, -, -, hends, -⟩ := hC
  have : IsEmpty (Fin C.numDiskLeaves) := by rw [hd]; infer_instance
  let φ : Fin n ⊕ Fin m ≃ Fin C.numLeaves ⊕ Fin C.numDiskLeaves ⊕ Fin C.numNodes :=
    (Equiv.sumComm _ _).trans (Equiv.sumCongr leaf (node.trans (Equiv.emptySum _ _).symm))
  have hφ : ∀ x, endConstituent (halfEdgePlace node leaf x) = φ (Jacobi.Diagram.vertexOf x) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hplace : Function.Bijective (halfEdgePlace (nd := C.numDiskLeaves) node leaf) := by
    refine ⟨?_, ?_⟩
    · rintro (⟨v, i⟩ | l) (⟨v', i'⟩ | l') e <;> simp_all [halfEdgePlace]
    · rintro (l | d | ⟨v, i⟩)
      · exact ⟨.inr (leaf.symm l), by simp [halfEdgePlace]⟩
      · exact isEmptyElim d
      · exact ⟨.inl (node.symm v, i), by simp [halfEdgePlace]⟩
  refine card_connectedComponents_of_isAtlas hχ rfl φ fun a b => ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => exact .refl _
    | tail _ h ih =>
      obtain ⟨x, rfl, rfl⟩ := h
      exact .trans _ _ _ ih (.rel _ _ ⟨_, _, hends x, hφ _, hφ _⟩)
  · suffices key : ∀ c c', Relation.EqvGen (IsJoined ends) c c' → D.Linked (φ.symm c) (φ.symm c') by
      have := key _ _ h
      rwa [φ.symm_apply_apply, φ.symm_apply_apply] at this
    intro c c' h
    induction h with
    | rel _ _ h =>
      obtain ⟨X, Y, hXY, rfl, rfl⟩ := h
      obtain ⟨x, rfl⟩ := hplace.2 X
      obtain ⟨y, rfl⟩ := hplace.2 Y
      rw [hφ, hφ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases eq_or_eq_of_ends_fst_eq (hplace.1.ne (D.pair_ne x).symm) (hends x).symm hXY.symm
        with e | e
      · rw [hplace.1 e]
        exact .refl _ _
      · rw [hplace.1 e]
        exact D.linked_pair x
    | refl => exact .refl _ _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FurtherTheorems.LMOFunctor

end

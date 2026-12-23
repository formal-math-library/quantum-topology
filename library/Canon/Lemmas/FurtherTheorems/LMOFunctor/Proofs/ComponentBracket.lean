/-
The surgery bracket of a graph clasper is that of the family of its connected components.
-/
import Canon.Lemmas.FurtherTheory.SurgeryBracket.Proofs.Brackets
import Canon.FurtherTheorems.LMOFunctor.ClasperBracket
import Canon.Models.FurtherTheorems.LMOFunctor.PartSurgery

/-!
# The bracket of a clasper, component by component

An allowable graph clasper has finitely many connected components.  They are disjoint connected
allowable claspers, and the surgery bracket of the clasper is that of the family of its components.
So there is exactly one.

## Main definitions and results

* `FurtherTheorems.LMOFunctor.exists_areComponents`: a numbering of the components.
* `FurtherTheorems.LMOFunctor.partNode`: the nodes, component by component.
* `FurtherTheorems.LMOFunctor.isClasperBracket_iff_part`: the bracket.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

open ClasperComponents

/-- Finitely many connected components can be numbered. -/
theorem exists_areComponents {X : Type*} [TopologicalSpace X] (S : Set X)
    [Finite (ConnectedComponents S)] :
    ∃ K : Fin (Nat.card (ConnectedComponents S)) → Set X, AreComponents S K := by
  let e := Finite.equivFin (ConnectedComponents S)
  choose r hr using ConnectedComponents.surjective_coe (α := S)
  have hK : ∀ x : S, connectedComponentIn S x = Subtype.val '' connectedComponent x := fun x =>
    connectedComponentIn_eq_image x.2
  have heq : ∀ x y : S, connectedComponentIn S x = connectedComponentIn S (y : X) ↔
      (x : ConnectedComponents S) = y := fun x y => by
    rw [hK, hK, Subtype.val_injective.image_injective.eq_iff, ConnectedComponents.coe_eq_coe]
  refine ⟨fun i => connectedComponentIn S (r (e.symm i)), fun i j h => ?_, fun T => ⟨?_, ?_⟩⟩
  · have := (heq _ _).1 h
    rwa [hr, hr, e.symm.injective.eq_iff] at this
  · rintro ⟨i, rfl⟩
    exact ⟨_, (r (e.symm i)).2, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨e (⟨y, hy⟩ : S), (heq _ ⟨y, hy⟩).2 ?_⟩
    rw [hr, e.symm_apply_apply]

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- An allowable clasper has finitely many components, as there is a node in each. -/
theorem finite_components (hA : G.IsAllowable) : Finite (ConnectedComponents G.carrier) := by
  choose z hz using fun v => G.node_nonempty v
  refine Finite.of_surjective (fun v : Fin G.numNodes =>
    ((⟨z v, G.node_subset_carrier v (hz v)⟩ : G.carrier) : ConnectedComponents G.carrier)) ?_
  intro q
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨v, hv⟩ := hA.2 x x.2
  refine ⟨v, ConnectedComponents.coe_eq_coe'.2 ?_⟩
  have := hv (hz v)
  rw [connectedComponentIn_eq_image x.2] at this
  obtain ⟨y, hy, e⟩ := this
  rwa [show (⟨z v, _⟩ : G.carrier) = y from Subtype.ext e.symm]

variable {k : ℕ} {K : Fin k → Set P.space.carrier}

/-- A component of an allowable clasper is a connected allowable clasper. -/
theorem isAllowable_part (hA : G.IsAllowable) (hK : AreComponents G.carrier K) (i : Fin k) :
    IsConnected (part G (K i) (hK.isComponentUnion i)).carrier ∧
      (part G (K i) (hK.isComponentUnion i)).IsAllowable := by
  obtain ⟨y, hy, e⟩ := (hK.2 _).1 ⟨i, rfl⟩
  have hc : IsConnected (part G (K i) (hK.isComponentUnion i)).carrier := by
    rw [carrier_part, e]
    exact isConnected_connectedComponentIn_iff.2 hy
  refine ⟨hc, (GraphClasper.isAllowable_iff_of_isConnected hc).2 ⟨?_, ?_⟩⟩
  · have : IsEmpty (Fin G.numDiskLeaves) := hA.1 ▸ Fin.isEmpty
    exact Nat.card_of_isEmpty
  · obtain ⟨v, hv⟩ := hA.2 y hy
    rw [← e] at hv
    exact Nat.card_pos_iff.2 ⟨⟨⟨v, hv⟩⟩, inferInstance⟩

/-- The components as claspers do not meet. -/
theorem disjoint_part (hK : AreComponents G.carrier K) :
    Pairwise fun i j => Disjoint (part G (K i) (hK.isComponentUnion i)).carrier
      (part G (K j) (hK.isComponentUnion j)).carrier := fun i j hij => by
  show Disjoint _ _
  rw [carrier_part, carrier_part]
  exact disjoint_left.2 fun z hz hz' => hij (hK.eq_of_mem hz hz')

/-- The nodes of a clasper, component by component. -/
def partNode (hK : AreComponents G.carrier K) :
    (Σ i, Fin (part G (K i) (hK.isComponentUnion i)).numNodes) ≃ Fin G.numNodes :=
  Equiv.ofBijective (fun x => inside G.node (K x.1) x.2) <| by
    refine ⟨?_, fun v => ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ e
      have e : inside G.node (K i) a = inside G.node (K j) b := e
      obtain ⟨z, hz⟩ := G.node_nonempty (inside G.node (K i) a)
      obtain rfl : i = j := hK.eq_of_mem (inside_subset _ _ a hz)
        (inside_subset G.node (K j) b (congrArg G.node e ▸ hz))
      rw [inside_injective _ _ e]
    · obtain ⟨z, hz⟩ := G.node_nonempty v
      obtain ⟨i, hi⟩ := (hK.2 _).2 ⟨z, G.node_subset_carrier v hz, rfl⟩
      obtain ⟨a, ha⟩ := exists_inside (s := G.node) (K := K i) (i := v)
        (hi ▸ G.node_subset_connectedComponentIn v hz)
      exact ⟨⟨i, a⟩, ha⟩

/-- **The bracket of a clasper** is that of the family of its components. -/
theorem isClasperBracket_part (hK : AreComponents G.carrier K) {x : yGraphClass M₀ →₀ ℚ}
    (h : IsClasperBracket M₀ P G x) : FurtherTheory.SurgeryBracket.IsClasperBracket M₀ P
      (fun i => part G (K i) (hK.isComponentUnion i)) x := by
  obtain ⟨hA, C, U, κ, W, hC, hκ, hW, rfl⟩ := h
  obtain ⟨V, hV, hVd⟩ := exists_isSurgeryTube_part hκ
  let j : Fin k ↪ Set P.space.carrier := ⟨K, hK.1⟩
  obtain rfl : C = Finset.univ.map j := by
    ext T
    rw [hC, ← hK.2]
    simp [j]
  choose R hR using fun q : Finset (Fin k) =>
    hW (q.map j) (Finset.map_subset_map.2 (Finset.subset_univ q))
  refine ⟨fun i => V (K i), fun i x => κ (inside G.edge (K i) x.1, x.2), R, fun q => W (q.map j),
    fun i => ⟨(isAllowable_part hA hK i).1, (isAllowable_part hA hK i).2,
      (hV _ (hK.isComponentUnion i)).2⟩, fun i i' hii => hVd _ _
      (hK.isComponentUnion i) (hK.isComponentUnion i')
      (disjoint_left.2 fun z hz hz' => hii (hK.eq_of_mem hz hz')),
    fun q => ⟨(hR q).1, (isSurgeryAlong_components_iff hK q).2 (hR q).2⟩, ?_⟩
  rw [sum_components]
  simp only [Finset.card_map]

/-- **An allowable clasper has exactly one bracket**, that of the family of its components. -/
theorem isClasperBracket_iff_part (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    (hA : G.IsAllowable) (hK : AreComponents G.carrier K) {x : yGraphClass M₀ →₀ ℚ} :
    IsClasperBracket M₀ P G x ↔ FurtherTheory.SurgeryBracket.IsClasperBracket M₀ P
      (fun i => part G (K i) (hK.isComponentUnion i)) x := by
  classical
  refine ⟨isClasperBracket_part hK, fun hx => ?_⟩
  suffices h : ∃ y, IsClasperBracket M₀ P G y by
    obtain ⟨y, hy⟩ := h
    rwa [(existsUnique_isClasperBracket c hM (fun i => isAllowable_part hA hK i)
      (disjoint_part hK)).unique hx (isClasperBracket_part hK hy)]
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  let κ : Fin G.numEdges × Bool → ℝ × ℂ → P.space.carrier := fun z p =>
    χ (endConstituent (ends.symm z)) (slotRot (endSlot (ends.symm z)) (stdTube p))
  have hκ : G.IsSurgeryTube (⋃ c, χ c '' chartDomain c) κ :=
    ⟨ends, twist, χ, hχ, rfl, fun x t w _ => by simp only [κ, Equiv.symm_apply_apply]⟩
  obtain ⟨V, hV, hVd⟩ := exists_isSurgeryTube_part hκ
  choose R W hR using exists_isSurgeryAlong_yGraphClass c hM
    (H := fun i => part G (K i) (hK.isComponentUnion i))
    (fun i => ⟨(isAllowable_part hA hK i).1, (isAllowable_part hA hK i).2,
      (hV _ (hK.isComponentUnion i)).2⟩) fun i i' hii => hVd _ _
      (hK.isComponentUnion i) (hK.isComponentUnion i')
      (disjoint_left.2 fun z hz hz' => hii (hK.eq_of_mem hz hz'))
  refine ⟨_, hA, Finset.univ.map ⟨K, hK.1⟩, _, κ, fun p => W (Finset.univ.filter fun i => K i ∈ p),
    fun T => ?_, hκ, fun p hp => ?_, rfl⟩
  · rw [← hK.2]
    simp
  · obtain ⟨q, -, rfl⟩ := Finset.subset_map_iff.1 hp
    have hq : (Finset.univ.filter fun i => K i ∈ q.map ⟨K, hK.1⟩) = q := by
      ext i
      simp
    exact ⟨R q, (hR q).1.trans (congrArg (fun r => (W r).1.1) hq).symm,
      (isSurgeryAlong_components_iff hK q).1 (hR q).2⟩

end FurtherTheorems.LMOFunctor

end

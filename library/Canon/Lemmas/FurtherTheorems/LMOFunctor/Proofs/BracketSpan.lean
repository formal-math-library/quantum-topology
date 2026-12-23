/-
The surgery brackets of graph claspers span the Y-filtration.
-/
import Canon.Lemmas.Clasper.FamilyUnion
import Canon.Lemmas.FurtherTheorems.LMOFunctor.Proofs.ComponentBracket

/-!
# The Y-filtration by graph claspers

An allowable graph clasper in a member of a Y-equivalence class has exactly one surgery bracket.
The brackets of the graph claspers with `k` nodes span the step `k` of the Y-filtration: the members
of a family of disjoint claspers are the components of one clasper, with the same bracket.

## Main results

* `FurtherTheorems.LMOFunctor.existsUnique_graphClasperBracket`: a clasper has exactly one bracket.
* `FurtherTheorems.LMOFunctor.yFiltration_eq_span_graphClasperBracket`: the Y-filtration.
-/

open Set Clasper FiniteTypeFoundations FurtherTheory.SurgeryBracket
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.LMOFunctor

open ClasperComponents

variable {g f : ℕ} {M₀ : LagrangianClass g f} {M : Cobordism g f} {P : M.InteriorPiece}
  {G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)}

/-- `FurtherTheorems.LMOFunctor.IsClasperBracket`: **an allowable graph clasper has exactly one surgery
bracket**, whatever solid tori and results of surgeries are used. -/
theorem existsUnique_graphClasperBracket (c : yGraphClass M₀) (hM : Quot.mk _ M = c.1.1)
    (hA : G.IsAllowable) : ∃! x, IsClasperBracket M₀ P G x := by
  have := finite_components hA
  obtain ⟨K, hK⟩ := exists_areComponents G.carrier
  simp only [isClasperBracket_iff_part c hM hA hK]
  exact existsUnique_isClasperBracket c hM (fun i => isAllowable_part hA hK i) (disjoint_part hK)

/-- The bracket of a family of disjoint connected claspers is that of one clasper, whose components
they are. -/
theorem exists_isClasperBracket_family {m : ℕ}
    {H : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {x : yGraphClass M₀ →₀ ℚ} (hx : FurtherTheory.SurgeryBracket.IsClasperBracket M₀ P H x) :
    ∃ G : GraphClasper P.space.orientation (∅ : Set P.space.carrier),
      G.numNodes = ∑ i, (H i).numNodes ∧ IsClasperBracket M₀ P G x := by
  classical
  obtain ⟨U, κ, R, W, hH, hU, hR, rfl⟩ := hx
  obtain ⟨G, ν, e, hν, hG, he, hνe, hGe, hd, hn, hnode⟩ :=
    GraphClasper.exists_familyUnion H (fun i => (hH i).2.2) hU
  let K (i : Fin m) : Set P.space.carrier := (H i).carrier
  have hsub (i) : (H i).carrier ⊆ U i := (hH i).2.2.carrier_subset_tube
  have hKd : Pairwise fun i j => Disjoint (K i) (K j) := fun i j hij =>
    (hU hij).mono (hsub i) (hsub j)
  have hK : Function.Injective K := fun i j hij => by
    by_contra h
    obtain ⟨y, hy⟩ := (hH i).1.nonempty
    exact disjoint_left.1 (hKd h) hy (hij ▸ hy)
  have hcomp (i) {y : P.space.carrier} (hy : y ∈ K i) : connectedComponentIn G.carrier y = K i := by
    have hyG : y ∈ G.carrier := hG ▸ mem_iUnion.2 ⟨i, hy⟩
    refine Subset.antisymm (fun z hz => ?_)
      ((hH i).1.isPreconnected.subset_connectedComponentIn hy (hG ▸ subset_iUnion K i))
    have hU' : Disjoint (U i) (⋃ j : {j // i ≠ j}, U j) :=
      disjoint_iUnion_right.2 fun j => hU j.2
    have hU'o : IsOpen (⋃ j : {j // i ≠ j}, U j) := isOpen_iUnion fun j => (hH j).2.2.isOpen
    have hzU : z ∈ U i := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hH i).2.2.isOpen hU'o hU' (fun w hw => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 (hG ▸ connectedComponentIn_subset _ _ hw)
        obtain rfl | hij := eq_or_ne i j
        · exact .inl (hsub i hj)
        · exact .inr (mem_iUnion.2 ⟨⟨j, hij⟩, hsub j hj⟩))
      ⟨y, mem_connectedComponentIn hyG, hsub i hy⟩ hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hG ▸ connectedComponentIn_subset _ _ hz)
    obtain rfl | hij := eq_or_ne i j
    · exact hj
    · exact absurd (hsub j hj) (disjoint_left.1 (hU hij) hzU)
  let j : Fin m ↪ Set P.space.carrier := ⟨K, hK⟩
  have hq (q : Finset (Fin m)) : (Finset.univ.filter fun i => K i ∈ q.map j) = q := by
    ext i
    exact ⟨fun h => (Finset.mem_map' j).1 (Finset.mem_filter.1 h).2, fun h =>
      Finset.mem_filter.2 ⟨Finset.mem_univ i, Finset.mem_map_of_mem j h⟩⟩
  refine ⟨G, hn, ⟨hd.trans (Finset.sum_eq_zero fun i _ => (hH i).2.1.1), fun y hy => ?_⟩,
    Finset.univ.map j, _, ν, fun p => W (Finset.univ.filter fun i => K i ∈ p), fun T => ?_, hν,
    fun p hp => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (hG ▸ hy)
    obtain ⟨v, hv⟩ := (hH i).2.1.2 y hi
    obtain ⟨w, hw⟩ := hnode i v
    exact ⟨w, hw ▸ hv.trans (connectedComponentIn_mono y (hG ▸ subset_iUnion K i))⟩
  · constructor
    · rintro hT
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hT
      obtain ⟨y, hy⟩ := (hH i).1.nonempty
      exact ⟨y, hG ▸ mem_iUnion.2 ⟨i, hy⟩, (hcomp i hy).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hG ▸ hy)
      exact hcomp i hi ▸ Finset.mem_map_of_mem j (Finset.mem_univ i)
  · obtain ⟨q, -, rfl⟩ := Finset.subset_map_iff.1 hp
    let i : (Σ i : q, Fin (H i).numEdges × Bool) →
        {x : Fin G.numEdges × Bool // ∃ T ∈ q.map j, G.edge x.1 ⊆ T} := fun x =>
      ⟨(e ⟨x.1, x.2.1⟩, x.2.2), K x.1, Finset.mem_map_of_mem j x.1.2,
        (hGe ⟨x.1, x.2.1⟩).trans_subset fun y hy => .inr (mem_iUnion.2 ⟨_, hy⟩)⟩
    refine ⟨R q, (hR q).1.trans (congrArg (fun r => (W r).1.1) (hq q)).symm,
      (isSurgeryAlong_iff_of_bijective (e := i) ⟨?_, ?_⟩ fun x => hνe _ _).1 (hR q).2⟩
    · rintro ⟨⟨a, ha⟩, b, t⟩ ⟨⟨a', ha'⟩, b', t'⟩ h
      have h₁ : (⟨a, b⟩ : Σ i, Fin (H i).numEdges) = ⟨a', b'⟩ :=
        he.1 (congrArg (fun x => x.1.1) h)
      obtain rfl : t = t' := congrArg (fun x => x.1.2) h
      cases h₁
      rfl
    · rintro ⟨⟨a, t⟩, T, hT, ha⟩
      obtain ⟨⟨k, b⟩, rfl⟩ := he.2 a
      obtain ⟨k', hk', rfl⟩ := Finset.mem_map.1 hT
      obtain ⟨y, hy⟩ := (isConnected_clasperEdge (H k) b).nonempty
      obtain rfl : k' = k := by
        by_contra hne
        exact disjoint_left.1 (hKd hne) (ha ((hGe ⟨k, b⟩).symm ▸ hy))
          (.inr (mem_iUnion.2 ⟨b, hy⟩))
      exact ⟨⟨⟨k', hk'⟩, b, t⟩, rfl⟩
  · rw [sum_components]
    simp only [Finset.card_map, hq]

/-- `FurtherTheorems.LMOFunctor.IsClasperBracket`: **the Y-filtration is spanned by the surgery
brackets** of the graph claspers with `k` nodes in the members of the class. -/
theorem yFiltration_eq_span_graphClasperBracket (M₀ : LagrangianClass g f) (k : ℕ) :
    yFiltration M₀ k = Submodule.span ℚ {x | ∃ (c : yGraphClass M₀) (M : Cobordism g f)
      (_ : Quot.mk _ M = c.1.1) (P : M.InteriorPiece)
      (G : GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      G.numNodes = k ∧ IsClasperBracket M₀ P G x} := by
  rw [yFiltration_eq_span_isClasperBracket]
  refine congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨c, M, hM, P, m, H, rfl, hx⟩
    obtain ⟨G, hn, hG⟩ := exists_isClasperBracket_family hx
    exact ⟨c, M, hM, P, G, hn, hG⟩
  · rintro ⟨c, M, hM, P, G, rfl, hx⟩
    have := finite_components hx.1
    obtain ⟨K, hK⟩ := exists_areComponents G.carrier
    refine ⟨c, M, hM, P, _, _, ?_, isClasperBracket_part hK hx⟩
    have h := Fintype.card_congr (partNode hK)
    simpa using h

end FurtherTheorems.LMOFunctor

end

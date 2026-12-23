/-
Simultaneous surgery on claspers is surgery on one clasper after another.
-/
import Canon.Lemmas.FurtherTheory.NullMove.ClasperImage
import Canon.Lemmas.FurtherTheory.NullMove.Result
import Canon.Lemmas.FurtherTheory.NullMove.Successive

/-!
# Simultaneous surgery is surgery on one clasper after another

Let `K` be a knot in a closed oriented 3-manifold and `G i` disjoint claspers which miss it.
Surgery on the claspers with `i ∈ I` carries one more clasper `G j` to a clasper for the new knot.
Surgery on this one has the same results as the simultaneous surgery on all the claspers with
`i ∈ I` and `G j`.

## Main results

* `FurtherTheory.NullMove.exists_isNullSurgeryResult_insert_iff`: the statement.
-/

open scoped Manifold ContDiff Topology
open Set Clasper
open StatementNotions.NullType (exists_link_of_isFramedSurgery)

namespace FurtherTheory.NullMove

/-- A map which is continuous and injective on a compact set maps it homeomorphically. -/
theorem nonempty_homeomorph_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hi : InjOn f s) : Nonempty (↥(f '' s) ≃ₜ ↥s) := by
  have := isCompact_iff_compactSpace.1 hs
  have h : Topology.IsClosedEmbedding (s.domRestrict f) :=
    hf.domRestrict.isClosedEmbedding hi.injective
  exact ⟨((h.isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_domRestrict f s))).symm⟩

/-- The union of a family over `insert j I` is the sum of the one over `I` and the one at `j`. -/
theorem exists_equiv_sigma_insert {α : Type*} [DecidableEq α] {β : α → Type*} {I : Finset α} {j : α}
    (hj : j ∉ I) :
    ∃ e : (Σ i : ↥(insert j I), β i) ≃ (Σ i : I, β i) ⊕ β j,
      (∀ x : Σ i : I, β i, e.symm (Sum.inl x) = ⟨⟨x.1, Finset.mem_insert_of_mem x.1.2⟩, x.2⟩) ∧
        ∀ y, e.symm (Sum.inr y) = ⟨⟨j, Finset.mem_insert_self j I⟩, y⟩ := by
  let φ : (Σ i : I, β i) ⊕ β j → Σ i : ↥(insert j I), β i :=
    Sum.elim (fun x => ⟨⟨x.1, Finset.mem_insert_of_mem x.1.2⟩, x.2⟩)
      fun y => ⟨⟨j, Finset.mem_insert_self j I⟩, y⟩
  let ψ : (Σ i : ↥(insert j I), β i) → Σ i, β i := fun x => ⟨x.1, x.2⟩
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (⟨⟨i, hi⟩, x⟩ | y) (⟨⟨i', hi'⟩, x'⟩ | y') h
      · have h : (⟨i, x⟩ : Σ i, β i) = ⟨i', x'⟩ := congrArg ψ h
        cases h
        rfl
      · have h : (⟨i, x⟩ : Σ i, β i) = ⟨j, y'⟩ := congrArg ψ h
        cases h
        exact absurd hi hj
      · have h : (⟨j, y⟩ : Σ i, β i) = ⟨i', x'⟩ := congrArg ψ h
        cases h
        exact absurd hi' hj
      · have h : (⟨j, y⟩ : Σ i, β i) = ⟨j, y'⟩ := congrArg ψ h
        cases h
        rfl
    · rintro ⟨⟨i, hi⟩, x⟩
      rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact ⟨Sum.inr x, rfl⟩
      · exact ⟨Sum.inl ⟨⟨i, hi'⟩, x⟩, rfl⟩
  exact ⟨(Equiv.ofBijective φ hφ).symm, fun x => rfl, fun y => rfl⟩

variable {m : ℕ} {I : Finset (Fin m)} {j : Fin m}

/-- **Simultaneous surgery is surgery on one clasper after another.** -/
theorem exists_isNullSurgeryResult_insert_iff (Y : BordismB.ClosedOrientedManifold 3)
    {K : Knot.Link (𝓡 3) Y.carrier 1} (G : Fin m → GraphClasper Y.orientation K.carrier)
    (hj : j ∉ I)
    (hd : (↑(insert j I) : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier)
    (hK : ∀ i ∈ insert j I, Disjoint (G i).carrier K.carrier) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (K₁ : Knot.Link (𝓡 3) N.carrier 1)
      (C : GraphClasper N.orientation K₁.carrier),
      IsNullSurgeryResult K G I N.orientation K₁ ∧
        (Nonempty (C.carrier ≃ₜ (G j).carrier) ∧ C.numLeaves = (G j).numLeaves ∧
          C.numDiskLeaves = (G j).numDiskLeaves ∧ C.numNodes = (G j).numNodes) ∧
        ∀ (P : BordismB.ClosedOrientedManifold 3) (K₂ : Knot.Link (𝓡 3) P.carrier 1),
          IsNullSurgeryResult K G (insert j I) P.orientation K₂ ↔
            IsNullSurgeryResult K₁ (fun _ : Fin 1 => C) Finset.univ P.orientation K₂ := by
  obtain ⟨U, κ, hκ, hU, hKU⟩ := exists_systems hd hK
  let inc : I → ↥(insert j I) := fun i => ⟨i, Finset.mem_insert_of_mem i.2⟩
  let j' : ↥(insert j I) := ⟨j, Finset.mem_insert_self j I⟩
  have hinc : ∀ i i' : I, i ≠ i' → inc i ≠ inc i' := fun i i' h e =>
    h (Subtype.ext (Subtype.mk.inj e))
  have hj' : ∀ i : I, inc i ≠ j' := fun i e => hj ((Subtype.mk.inj e : (i : Fin m) = j) ▸ i.2)
  -- the surgery on the claspers of `I`
  obtain ⟨N, f₁, ν₁, h₁⟩ := exists_isFramedSurgery Y (ι := I) (fun i => hκ (inc i))
    fun i i' h => hU (hinc i i' h)
  have hcore : ∀ p, (∀ i : I, p ∉ U (inc i)) → p ∉ GraphClasper.tubeCores
      fun x : Σ i : I, Fin (G i).numEdges × Bool => κ (inc x.1) x.2 := fun p hp hm => by
    obtain ⟨x, s, hx⟩ := mem_iUnion.1 hm
    exact hp x.1 (hx ▸ (hκ (inc x.1)).apply_mem x.2 s (by simp))
  have hKc := fun t => hcore (K 0 t) fun i => hKU (inc i) t
  obtain ⟨K₁, hK₁⟩ := exists_link_of_isFramedSurgery h₁ K fun i t => by
    obtain rfl := Subsingleton.elim i 0
    exact hKc t
  have hUj : U j' ⊆ (GraphClasper.tubeCores
      fun x : Σ i : I, Fin (G i).numEdges × Bool => κ (inc x.1) x.2)ᶜ := fun p hp =>
    hcore p fun i hi => disjoint_left.1 (hU (hj' i)) hi hp
  -- the image of the last clasper
  obtain ⟨C, e, hC, hCc, hCl, hCd, hCn⟩ := exists_clasper_image h₁ hKc (hK₁ 0) (hκ j') hUj
  have hKC : ∀ t, K₁ 0 t ∉ f₁ '' U j' := by
    rintro t ⟨p, hp, hpt⟩
    rw [hK₁] at hpt
    exact hKU j' t (h₁.2.2.1 (hUj hp) (hKc t) hpt ▸ hp)
  -- the surgery on it
  obtain ⟨N₂, f₂, ν₂, h₂⟩ := exists_isFramedSurgery N (ι := (Finset.univ : Finset (Fin 1)))
    (fun _ => hC) fun i i' h => absurd (Subsingleton.elim i i') h
  have hKc₂ : ∀ t, K₁ 0 t ∉ GraphClasper.tubeCores
      fun x : Σ _ : (Finset.univ : Finset (Fin 1)), Fin C.numEdges × Bool => f₁ ∘ κ j' (e x.2) :=
    fun t hm => by
      obtain ⟨x, s, hx⟩ := mem_iUnion.1 hm
      exact hKC t ⟨_, (hκ j').apply_mem (e x.2) s (by simp), hx⟩
  obtain ⟨K₂, hK₂⟩ := exists_link_of_isFramedSurgery h₂ K₁ fun i t => by
    obtain rfl := Subsingleton.elim i 0
    exact hKc₂ t
  have r₂ : IsNullSurgeryResult K₁ (fun _ : Fin 1 => C) Finset.univ N₂.orientation K₂ :=
    isNullSurgeryResult_of_isFramedSurgery (fun _ => hC)
      (fun i i' h => absurd (Subsingleton.elim i i') h) (fun _ => hKC) h₂ (hK₂ 0)
  -- together they are the surgery on all the claspers
  let a : Fin (G j).numEdges × Bool ≃
      Σ _ : (Finset.univ : Finset (Fin 1)), Fin C.numEdges × Bool :=
    { toFun := fun y => ⟨⟨0, Finset.mem_univ _⟩, e.symm y⟩
      invFun := fun x => e x.2
      left_inv := fun y => e.apply_symm_apply y
      right_inv := fun x => by
        obtain ⟨⟨i, hi⟩, x⟩ := x
        obtain rfl := Subsingleton.elim i 0
        exact congrArg (Sigma.mk _) (e.symm_apply_apply x) }
  have h₂' : IsFramedSurgery N.orientation (fun y => f₁ ∘ κ j' y) N₂.orientation f₂
      fun y => ν₂ (a y) := by
    have h := h₂.reindex a
    have ha : (fun y => f₁ ∘ κ j' (e (a y).2)) = fun y => f₁ ∘ κ j' y :=
      funext fun y => congrArg (fun z => f₁ ∘ κ j' z) (e.apply_symm_apply y)
    exact ha ▸ h
  obtain ⟨b, hb₁, hb₂⟩ := exists_equiv_sigma_insert (β := fun i => Fin (G i).numEdges × Bool) hj
  have hsum : (fun x => κ (b.symm x).1 (b.symm x).2) =
      Sum.elim (fun x : Σ i : I, Fin (G i).numEdges × Bool => κ (inc x.1) x.2) (κ j') := by
    funext x
    rcases x with x | y
    · rw [hb₁]
      rfl
    · rw [hb₂]
      rfl
  have h₃ := isFramedSurgery_sumElim (hκ j').isFramedTubes (fun x y q q' hq hq' h =>
    disjoint_left.1 (hU (hj' x.1)) ((hκ (inc x.1)).apply_mem x.2 q.1 hq)
      ((show κ (inc x.1) x.2 q = κ j' y q' from h) ▸ (hκ j').apply_mem y q'.1 hq')) h₁ h₂'
  obtain ⟨ν₄, h₄⟩ : ∃ ν, IsFramedSurgery Y.orientation
      (fun x : Σ i : ↥(insert j I), Fin (G i).numEdges × Bool => κ x.1 x.2) N₂.orientation
      (f₂ ∘ f₁) ν := by
    have h := (hsum ▸ h₃).reindex b
    have hb : (fun x => κ (b.symm (b x)).1 (b.symm (b x)).2) =
        fun x : Σ i : ↥(insert j I), Fin (G i).numEdges × Bool => κ x.1 x.2 :=
      funext fun x => congrArg (fun z : Σ i : ↥(insert j I), Fin (G i).numEdges × Bool =>
        κ z.1 z.2) (b.symm_apply_apply x)
    exact ⟨_, hb ▸ h⟩
  have r₁ : IsNullSurgeryResult K G (insert j I) N₂.orientation K₂ :=
    isNullSurgeryResult_of_isFramedSurgery hκ hU hKU h₄ fun t => by
      rw [hK₂, hK₁]
      rfl
  refine ⟨N, K₁, C, isNullSurgeryResult_of_isFramedSurgery (fun i => hκ (inc i))
    (fun i i' h => hU (hinc i i' h)) (fun i => hKU (inc i)) h₁ (hK₁ 0),
    ⟨?_, hCl, hCd, hCn⟩, fun P K₃ => (isNullSurgeryResult_iff r₁).trans
      (isNullSurgeryResult_iff r₂).symm⟩
  have hs : (G j).carrier ⊆ (GraphClasper.tubeCores
      fun x : Σ i : I, Fin (G i).numEdges × Bool => κ (inc x.1) x.2)ᶜ :=
    (hκ j').carrier_subset_tube.trans hUj
  rw [hCc]
  exact nonempty_homeomorph_image (G j).isCompact_carrier (h₁.2.1.continuousOn.mono hs)
    (h₁.2.2.1.mono hs)

end FurtherTheory.NullMove

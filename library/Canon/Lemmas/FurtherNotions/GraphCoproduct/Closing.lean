import Canon.Lemmas.Jacobi.GaussianParts.GroupLike
import Canon.Lemmas.Jacobi.GaussianParts.Vacuum
import Canon.Lemmas.LMO.Respects
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Circles

/-!
# The coproduct of a glued graph

Gluing all legs of a diagram in pairs and then splitting the glued graph is splitting the diagram
so that the pairs stay together and gluing the legs of each part. A circle without vertices counts
`δ₀ + δ₁` before the splitting, and `δ₀` or `δ₁` afterwards, according to its part.

## Main results

* `FurtherNotions.GraphCoproduct.coproduct_glueAll`: the coproduct of a glued graph.
* `FurtherNotions.GraphCoproduct.coproduct_sum_glueAll`: the coproduct of a sum of glued graphs.
-/

open scoped TensorProduct
open Jacobi Jacobi.Diagram Jacobi.TangleDiagram Jacobi.GaussianParts Checks.ConnectedPart
open FiniteTypeFoundations LMO

noncomputable section

namespace FurtherNotions.GraphCoproduct

section Close

variable {k : Type*} [CommRing k] {L : Type} [Fintype L] [DecidableEq L]

/-- The glued graph of a graph. -/
theorem glueAll_cls (δ : k) {V : Type} [Fintype V] [DecidableEq V] (G : Diagram V L)
    (m : LegPairs L) [IsEmpty {l : L // m.1 l = l}] :
    glueAll k δ m.1 m.2 (G.cls k) = δ ^ G.glueLoops m.1 • (closedGlue G m).cls k := by
  rw [glueAll_of_forall_ne k δ m.2 fun l hl => IsEmpty.false (⟨l, hl⟩ : {l : L // m.1 l = l}),
    Space.contract_cls, map_smul, Space.relabelLegs_cls]
  rfl

end Close

section Parts

variable {k : Type*} [CommRing k] {p : ℕ} (D : TangleDiagram (Colour p))

/-- The pairing of the legs of one part that a pairing keeping the parts gives. -/
def restrictPairs (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) (m : LegPairs D.L)
    (hm : ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)) (i : Fin 2) : LegPairs (D.part c hc i).L :=
  ⟨fun x => ⟨m.1 x.1, (hm x.1).trans x.2⟩, fun x => Subtype.ext (m.2 x.1)⟩

/-- A pairing that keeps the parts is given by pairings of the two parts. -/
theorem partsPairs_restrictPairs (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m : LegPairs D.L) (hm : ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)) :
    partsPairs D c hc (restrictPairs D c hc m hm 0) (restrictPairs D c hc m hm 1) = m := by
  refine Subtype.ext (funext fun l => ?_)
  obtain ⟨x, rfl⟩ := (partLegEquiv D c hc).surjective l
  rw [partsPairs_apply]
  rcases x with x | x <;> rfl

/-- A pairing given by pairings of the two parts keeps the parts. -/
theorem partsPairs_keeps (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m₀ : LegPairs (D.part c hc 0).L) (m₁ : LegPairs (D.part c hc 1).L) (l : D.L) :
    c (Sum.inr ((partsPairs D c hc m₀ m₁).1 l)) = c (Sum.inr l) := by
  obtain ⟨x | x, rfl⟩ := (partLegEquiv D c hc).surjective l
  · rw [partsPairs_apply]
    exact (m₀.1 x).2.trans x.2.symm
  · rw [partsPairs_apply]
    exact (m₁.1 x).2.trans x.2.symm

/-- Its restrictions are the two pairings. -/
theorem restrictPairs_partsPairs (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c)
    (m₀ : LegPairs (D.part c hc 0).L) (m₁ : LegPairs (D.part c hc 1).L) :
    restrictPairs D c hc _ (partsPairs_keeps D c hc m₀ m₁) 0 = m₀ ∧
      restrictPairs D c hc _ (partsPairs_keeps D c hc m₀ m₁) 1 = m₁ :=
  ⟨Subtype.ext (funext fun x => Subtype.ext (partsPairs_apply D c hc m₀ m₁ (Sum.inl x))),
    Subtype.ext (funext fun x => Subtype.ext (partsPairs_apply D c hc m₀ m₁ (Sum.inr x)))⟩

/-- A glued part is a part of the glued graph, with the circles that meet it. -/
theorem glueAll_part (δ : k) (c : D.V ⊕ D.L → Fin 2) (hc : D.IsNodeColoring c) (m : LegPairs D.L)
    (hm : ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)) [IsEmpty {l // m.1 l = l}] (i : Fin 2)
    (hs : IsSides (closedGlue D.graph m) fun v => finTwoEquiv (c (Sum.inl v))) :
    glueAll k δ _ (restrictPairs D c hc m hm i).2 ((D.part c hc i).graph.cls k) =
      δ ^ {C ∈ loopClasses D.graph m.1 | ∃ z ∈ C, finTwoEquiv (c (vertexOf z)) =
        finTwoEquiv i}.ncard •
        side k (closedGlue D.graph m) (fun v => finTwoEquiv (c (Sum.inl v))) (finTwoEquiv i) := by
  have hi : IsEmpty {l // (restrictPairs D c hc m hm i).1 l = l} :=
    ⟨fun l => IsEmpty.false (⟨l.1.1, congrArg Subtype.val l.2⟩ : {l // m.1 l = l})⟩
  set ι : HalfEdge (D.part c hc i).V (D.part c hc i).L → HalfEdge D.V D.L :=
    D.partIncl fun x => c x = i
  have hp : ∀ x, D.graph.pair (ι x) = ι ((D.part c hc i).graph.pair x) := fun x =>
    (D.partIncl_restrictGraph_pair (fun x => c x = i) (hc.isPart i) x).symm
  have hl : ∀ x, legMap m.1 (ι x) = ι (legMap (restrictPairs D c hc m hm i).1 x) := by
    rintro (x | l) <;> rfl
  have hinj : Function.Injective ι := D.partIncl_injective fun x => c x = i
  rw [glueAll_cls, side, dif_pos hs]
  congr 1
  · rw [glueLoops_eq_ncard_loopClasses (restrictPairs D c hc m hm i).2,
      ← Set.ncard_image_of_injective (loopClasses (D.part c hc i).graph _)
        (Set.image_injective.2 hinj), image_loopClasses hp hl m.2 hinj]
    refine congrArg (δ ^ ·)
      (congrArg Set.ncard (Set.ext fun C => and_congr_right fun _ => ⟨?_, ?_⟩))
    · rintro ⟨x, hx⟩
      refine ⟨_, hx, congrArg _ ?_⟩
      exact (congrArg c (D.vertexOf_partIncl (fun x => c x = i) x)).trans
        (D.partNode_mem (fun x => c x = i) _)
    · rintro ⟨z, hz, h⟩
      let z' : {x // c (vertexOf x) = i} := ⟨z, finTwoEquiv.injective h⟩
      have h' : ι (D.partEquiv (fun x => c x = i) z') = z :=
        congrArg Subtype.val ((D.partEquiv fun x => c x = i).symm_apply_apply z')
      exact ⟨_, h'.symm ▸ hz⟩
  · exact cls_eq_cls k (isOver_closedGlue hp hl hinj fun x => rfl) (isOver_part _ _ _)
      Subtype.val_injective (Equiv.subtypeEquivRight fun v => finTwoEquiv.injective.eq_iff.symm)
      fun v => rfl

open Classical in
/-- **The coproduct of a glued graph.** Splitting the glued graph is splitting the diagram so that
the pairs stay together, and gluing the two parts. -/
theorem coproduct_glueAll (δ₀ δ₁ : k) (m : LegPairs D.L) :
    coproduct k (glueAll k (δ₀ + δ₁) m.1 m.2 (D.graph.cls k)) = ∑ c : D.V ⊕ D.L → Fin 2,
      if h : D.IsNodeColoring c ∧ ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l) then
        glueAll k δ₀ _ (restrictPairs D c h.1 m h.2 0).2 ((D.part c h.1 0).graph.cls k) ⊗ₜ[k]
          glueAll k δ₁ _ (restrictPairs D c h.1 m h.2 1).2 ((D.part c h.1 1).graph.cls k)
      else 0 := by
  by_cases hm : ∃ l, m.1 l = l
  · obtain ⟨l, hl⟩ := hm
    rw [glueAll_of_not k _ m.2 fun h => h l hl, LinearMap.zero_apply, map_zero]
    refine (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs with h
    · obtain h0 | h1 : c (Sum.inr l) = 0 ∨ c (Sum.inr l) = 1 := by
        generalize c (Sum.inr l) = b
        fin_cases b <;> simp
      · rw [glueAll_of_not k _ (restrictPairs D c h.1 m h.2 0).2
          fun h => h ⟨l, h0⟩ (Subtype.ext hl),
          LinearMap.zero_apply, TensorProduct.zero_tmul]
      · rw [glueAll_of_not k _ (restrictPairs D c h.1 m h.2 1).2
          fun h => h ⟨l, h1⟩ (Subtype.ext hl),
          LinearMap.zero_apply, TensorProduct.tmul_zero]
    · rfl
  have : IsEmpty {l : D.L // m.1 l = l} := ⟨fun l => hm ⟨l.1, l.2⟩⟩
  have key := sum_keepsPairs D.graph m (fun b => cond b δ₁ δ₀) fun c =>
    side k (closedGlue D.graph m) c false ⊗ₜ[k] side k (closedGlue D.graph m) c true
  rw [Fintype.sum_bool, cond_true, cond_false, add_comm δ₁] at key
  rw [glueAll_cls, map_smul, coproduct_cls]
  refine Eq.trans (congrArg _ (Finset.sum_congr (by congr!) fun c _ => ?_)) (key.symm.trans ?_)
  · split_ifs with h
    · rfl
    · rw [side, dif_neg h, TensorProduct.zero_tmul]
  refine (Fintype.sum_equiv ((Equiv.refl (D.V ⊕ D.L)).arrowCongr finTwoEquiv) _ _
    fun c => ?_).symm
  have hiff : (D.IsNodeColoring c ∧ ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)) ↔
      KeepsPairs D.graph m fun a => finTwoEquiv (c a) :=
    and_congr (forall_congr' fun _ => finTwoEquiv.injective.eq_iff.symm)
      (forall_congr' fun _ => finTwoEquiv.injective.eq_iff.symm)
  by_cases h : D.IsNodeColoring c ∧ ∀ l, c (Sum.inr (m.1 l)) = c (Sum.inr l)
  · have hs : IsSides (closedGlue D.graph m) fun v => finTwoEquiv (c (Sum.inl v)) :=
      (hiff.1 h).isSides
    rw [dif_pos h, glueAll_part D δ₀ c h.1 m h.2 0 hs, glueAll_part D δ₁ c h.1 m h.2 1 hs,
      TensorProduct.smul_tmul_smul]
    refine Eq.trans ?_ (if_pos (hiff.1 h)).symm
    rw [Fintype.prod_bool, mul_comm]
    rfl
  · rw [dif_neg h]
    exact (if_neg (mt hiff.2 h)).symm

/-- The coproduct of a weighted sum of glued graphs, for a weight that is the product of the weights
of the two parts. -/
theorem coproduct_sum_glueAll (W : ∀ E : TangleDiagram (Colour p), LegPairs E.L → k)
    (hW : ∀ c hc m₀ m₁, W D (partsPairs D c hc m₀ m₁) =
      W (D.part c hc 0) m₀ * W (D.part c hc 1) m₁) (δ₀ δ₁ : k) :
    coproduct k (∑ m, W D m • glueAll k (δ₀ + δ₁) m.1 m.2 (D.graph.cls k)) =
      ∑ c : D.V ⊕ D.L → Fin 2, if hc : D.IsNodeColoring c then
        (∑ m, W (D.part c hc 0) m • glueAll k δ₀ m.1 m.2 ((D.part c hc 0).graph.cls k)) ⊗ₜ[k]
          ∑ m, W (D.part c hc 1) m • glueAll k δ₁ m.1 m.2 ((D.part c hc 1).graph.cls k) else 0 := by
  classical
  rw [map_sum]
  simp only [map_smul, coproduct_glueAll, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : D.IsNodeColoring c
  swap
  · rw [dif_neg hc]
    exact Finset.sum_eq_zero fun m _ => by rw [dif_neg fun h => hc h.1, smul_zero]
  rw [dif_pos hc, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun x : LegPairs (D.part c hc 0).L ×
    LegPairs (D.part c hc 1).L => partsPairs D c hc x.1 x.2) (fun x y h => ?_) _ _
    (fun m hm => ?_) fun x => ?_).symm
  · have e : ∀ {m m' : LegPairs D.L} (_ : m = m') (hm hm') (i : Fin 2),
        restrictPairs D c hc m hm i = restrictPairs D c hc m' hm' i := by
      rintro m _ rfl hm hm' i
      rfl
    obtain ⟨hx0, hx1⟩ := restrictPairs_partsPairs D c hc x.1 x.2
    obtain ⟨hy0, hy1⟩ := restrictPairs_partsPairs D c hc y.1 y.2
    exact Prod.ext (hx0.symm.trans ((e h _ _ 0).trans hy0)) (hx1.symm.trans ((e h _ _ 1).trans hy1))
  · rw [dif_neg fun h => hm ⟨(_, _), partsPairs_restrictPairs D c hc m h.2⟩, smul_zero]
  · obtain ⟨h0, h1⟩ := restrictPairs_partsPairs D c hc x.1 x.2
    rw [dif_pos ⟨hc, partsPairs_keeps D c hc x.1 x.2⟩, h0, h1, hW, smul_smul, mul_comm]

end Parts

end FurtherNotions.GraphCoproduct

end

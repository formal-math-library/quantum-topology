/-
Strutless open diagrams as trivalent graphs times diagrams with a leg on every component.
-/
import Canon.Lemmas.Jacobi.FullOpenExamples
import Canon.Lemmas.Jacobi.GaussianParts.InnerGlue
import Canon.Lemmas.Jacobi.WheelsPairing.Values

/-!
# Components without legs of strutless open diagrams

An open diagram is the disjoint union of its components without legs, a trivalent graph, and of
its components with legs. The inner product with a strutless diagram is linear over the trivalent
graphs.

## Main results

* `Jacobi.FullOpenSpace.exists_cls_eq_ofSpace_mul`: the decomposition.
* `Jacobi.FullOpenSpace.innerProduct_ofSpace_mul`: trivalent graphs pass through the inner product.
-/

noncomputable section

namespace Jacobi

namespace FullOpenSpace

open Diagram

variable {k : Type*} [CommRing k] {V L : Type} [Fintype V] [Fintype L]

/-- A graph without struts is a trivalent graph times a graph without struts in which every
component has a leg. -/
theorem exists_cls_eq_ofSpace_mul (D : Diagram V L) (hD : D.LegsOnVertices) :
    ∃ (z : Space k Empty) (C : TangleDiagram Unit), C.graph.LegsOnVertices ∧
      cls k D = ofSpace k Empty z * cls k C.graph := by
  classical
  let P : V → Prop := fun v => ∃ l, D.Linked (Sum.inl v) (Sum.inr l)
  let e : HalfEdge ({v // ¬P v} ⊕ {v // P v}) (Empty ⊕ L) ≃ HalfEdge V L :=
    Equiv.sumCongr (Equiv.prodCongr ((Equiv.sumComm _ _).trans (Equiv.sumCompl P)) (Equiv.refl _))
      (Equiv.emptySum Empty L)
  let D' : Diagram ({v // ¬P v} ⊕ {v // P v}) (Empty ⊕ L) := D.map e.symm
  have hleg : ∀ (v : V) (i : Fin 3) (l : L), D.pair (Sum.inl (v, i)) = Sum.inr l → P v :=
    fun v i l h => ⟨l, by simpa [h, vertexOf] using D.linked_pair (Sum.inl (v, i))⟩
  have hadj : ∀ (v w : V) (i j : Fin 3), D.pair (Sum.inl (v, i)) = Sum.inl (w, j) →
      (P v ↔ P w) := by
    intro v w i j h
    have h' : D.Linked (Sum.inl v) (Sum.inl w) := by
      simpa [h, vertexOf] using D.linked_pair (Sum.inl (v, i))
    exact ⟨fun ⟨l, hl⟩ => ⟨l, h'.symm.trans hl⟩, fun ⟨l, hl⟩ => ⟨l, h'.trans hl⟩⟩
  -- The two halves of the edges.
  let g₀ : {v // ¬P v} × Fin 3 → {v // ¬P v} × Fin 3 := fun x =>
    match h : D.pair (Sum.inl (x.1.1, x.2)) with
    | Sum.inl (w, j) => (⟨w, fun hw => x.1.2 ((hadj _ _ _ _ h).2 hw)⟩, j)
    | Sum.inr l => absurd (hleg _ _ l h) x.1.2
  let g₁ : HalfEdge {v // P v} L → HalfEdge {v // P v} L := fun x =>
    match x with
    | Sum.inl (v, i) => match h : D.pair (Sum.inl (v.1, i)) with
      | Sum.inl (w, j) => Sum.inl (⟨w, (hadj _ _ _ _ h).1 v.2⟩, j)
      | Sum.inr l => Sum.inr l
    | Sum.inr l => match h : D.pair (Sum.inr l) with
      | Sum.inl (w, j) => Sum.inl (⟨w, hleg w j l (by rw [← h, D.pair_pair])⟩, j)
      | Sum.inr l' => Sum.inr l'
  let ι₁ : HalfEdge {v // P v} L → HalfEdge V L := Sum.map (Prod.map Subtype.val id) id
  have hι₁ : Function.Injective ι₁ :=
    Sum.map_injective.2 ⟨Subtype.val_injective.prodMap Function.injective_id,
      Function.injective_id⟩
  let ι₀ : {v // ¬P v} × Fin 3 → HalfEdge V L := fun x => Sum.inl (x.1.1, x.2)
  have hι₀ : Function.Injective ι₀ :=
    Sum.inl_injective.comp (Subtype.val_injective.prodMap Function.injective_id)
  have hg₀ : ∀ x, ι₀ (g₀ x) = D.pair (ι₀ x) := by
    intro x
    simp only [g₀, ι₀]
    split
    · next w j h => exact h.symm
    · next l h => exact absurd (hleg _ _ l h) x.1.2
  have hg₁ : ∀ x, ι₁ (g₁ x) = D.pair (ι₁ x) := by
    rintro (⟨v, i⟩ | l) <;> simp only [g₁, ι₁, Sum.map_inl, Sum.map_inr, Prod.map_apply, id_eq]
    all_goals split
    all_goals (next h => simpa using h.symm)
  have hp₀ : Function.Involutive g₀ := fun x => hι₀ (by rw [hg₀, hg₀, D.pair_pair])
  have hp₁ : Function.Involutive g₁ := fun x => hι₁ (by rw [hg₁, hg₁, D.pair_pair])
  let j₀ : HalfEdge {v // ¬P v} Empty ≃ {v // ¬P v} × Fin 3 := Equiv.sumEmpty _ _
  let D₀ : Diagram {v // ¬P v} Empty :=
    { pair := (j₀.trans hp₀.toPerm).trans j₀.symm
      pair_pair := fun x => by simp [hp₀ (j₀ x)]
      pair_ne := fun x h => D.pair_ne (ι₀ (j₀ x)) (by
        rw [← hg₀]; exact congrArg ι₀ (by simpa using congrArg j₀ h)) }
  let D₁ : Diagram {v // P v} L :=
    { pair := hp₁.toPerm
      pair_pair := hp₁
      pair_ne := fun x h => D.pair_ne (ι₁ x) (by rw [← hg₁]; exact congrArg ι₁ h) }
  have he : D' = D₀.sum D₁ := by
    ext z
    obtain ⟨z, rfl⟩ := (sumEquiv _ _ Empty L).surjective z
    refine e.injective ?_
    simp only [D', map_pair, Equiv.symm_symm, Equiv.apply_symm_apply]
    rcases z with (⟨v, i⟩ | l) | y
    · rw [sum_pair_inl]
      exact (hg₀ (v, i)).symm
    · exact l.elim
    · rw [sum_pair_inr]
      refine Eq.trans ?_ ((hg₁ y).symm.trans ?_)
      · rcases y with ⟨v, i⟩ | l <;> rfl
      · rcases hy : g₁ y with ⟨v, i⟩ | l <;> simp [hy, D₁, e, ι₁]
  have hlinked : ∀ v : {v // P v}, ∃ l, D₁.Linked (Sum.inl v) (Sum.inr l) := by
    rintro ⟨v, l, hl⟩
    refine ⟨l, ?_⟩
    have key : ∀ b : V ⊕ L, D.Linked (Sum.inl v) b → ∃ a : {v // P v} ⊕ L,
        Sum.map Subtype.val id a = b ∧ D₁.Linked (Sum.inl ⟨v, l, hl⟩) a := by
      intro b hb
      induction hb with
      | refl => exact ⟨Sum.inl ⟨v, l, hl⟩, rfl, Linked.refl _ _⟩
      | tail _ hbc ih =>
        obtain ⟨a, ha, hav⟩ := ih
        obtain ⟨x, hx, rfl⟩ := hbc
        rw [← ha] at hx
        obtain ⟨y, rfl⟩ : ∃ y, ι₁ y = x := by
          rcases x with ⟨w, i⟩ | m
          · rcases a with ⟨a, ha'⟩ | a <;> simp [vertexOf] at hx
            exact ⟨Sum.inl (⟨w, by rw [hx]; exact ha'⟩, i), rfl⟩
          · exact ⟨Sum.inr m, rfl⟩
        refine ⟨vertexOf (g₁ y), ?_, hav.trans ?_⟩
        · rw [← hg₁ y]
          rcases g₁ y with ⟨w, i⟩ | m <;> rfl
        · have hya : vertexOf y = a :=
            Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
              (Eq.trans (by rcases y with ⟨w, i⟩ | m <;> rfl) hx)
          exact hya ▸ D₁.linked_pair y
    obtain ⟨a, ha, hav⟩ := key _ hl
    rcases a with a | a <;> simp at ha
    exact ha ▸ hav
  refine ⟨D₀.cls k,
    { V := {v // P v}
      L := L
      graph := D₁
      legs := fun _ => (Finset.univ : Finset L).toList
      legs_nodup := fun _ => Finset.nodup_toList _
      legs_disjoint := fun s t h => absurd (Subsingleton.elim s t) h
      legs_cover := fun l => ⟨(), by simp⟩
      linked_leg := hlinked }, ?_, ?_⟩
  · intro l
    obtain ⟨⟨w, j⟩, hw⟩ := hD l
    refine ⟨(⟨w, hleg w j l (by rw [← hw, D.pair_pair])⟩, j), hι₁ ?_⟩
    exact (hg₁ (Sum.inr l)).trans hw
  · rw [ofSpace_cls, cls_mul_cls, ← he]
    exact (cls_map D ((Equiv.sumComm _ _).trans (Equiv.sumCompl P)).symm
      (Equiv.emptySum Empty L).symm).symm

/-- A trivalent graph passes through the closed part. -/
theorem closedPart_ofSpace_mul (z : Space k Empty) (x : FullOpenSpace k) :
    closedPart k (ofSpace k Empty z * x) = z * closedPart k x := by
  classical
  induction x using induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
  | hsmul r a ha => simp only [mul_smul_comm, map_smul, ha]
  | hof n m G =>
    rw [← cls_fin n m G]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [cls_eq_ofSpace_empty, ← ofSpace_empty_mul, closedPart_ofSpace, closedPart_ofSpace]
    · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      rw [GaussianParts.closedPart_cls_of_nonempty, mul_zero]
      induction z using Space.induction_on with
      | h0 => simp
      | hadd a b ha hb => simp only [map_add, add_mul, ha, hb, add_zero]
      | hsmul r a ha => simp only [map_smul, smul_mul_assoc, ha, smul_zero]
      | hof a K =>
        rw [← Diagram.cls_fin, ofSpace_cls, cls_mul_cls,
          GaussianParts.closedPart_cls_of_nonempty]

variable {K : Type*} [Field K] [CharZero K]

/-- A trivalent graph passes through the inner product with a graph without struts. -/
theorem innerProduct_ofSpace_mul (z : Space K Empty) (C : Diagram V L) [DecidableEq V]
    [DecidableEq L] (hC : C.LegsOnVertices) (u : FullOpenSpace K) :
    innerProduct K (ofSpace K Empty z * cls K C) u = z * innerProduct K (cls K C) u := by
  classical
  induction z using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, LinearMap.add_apply, ha, hb]
  | hsmul r a ha => simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, ha]
  | hof n Z =>
    induction u using induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
    | hsmul r a ha => simp only [map_smul, mul_smul_comm, ha]
    | hof n' m' U =>
      have hZC : (Z.sum C).LegsOnVertices :=
        Diagram.LegsOnVertices.sum (fun l => l.elim) hC
      rw [← Diagram.cls_fin n Z, ofSpace_cls, cls_mul_cls, ← cls_fin n' m' U,
        ← GaussianParts.closedPart_diffOp_cls _ U hZC, ← GaussianParts.closedPart_diffOp_cls _ U hC,
        ← cls_mul_cls, ← ofSpace_cls Z, diffOp_ofSpace_mul, closedPart_ofSpace_mul]

end FullOpenSpace

end Jacobi

end

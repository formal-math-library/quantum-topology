/-
Cuts of a disjoint union of diagrams.
-/
import Canon.Lemmas.Jacobi.EdgeSubstitution.Unique
import Canon.Lemmas.Jacobi.EdgeSubstitution.UnionPairing
import Canon.Lemmas.Jacobi.Wheeling.GlueStack

/-!
# Cuts of a disjoint union

A disjoint union of diagrams with cuts in both of them is the disjoint union of the cut diagrams, so
the series in the edges of the union is the product of what it gives in the two diagrams.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram Diagram Function

namespace Diagram

variable {V L W M : Type*} {p q m : ℕ}

/-- Cuts of both parts of a disjoint union. -/
def unionCuts (τ : Fin p ⊕ Fin q ≃ Fin m) (c₁ : Fin p → HalfEdge V L) (c₂ : Fin q → HalfEdge W M)
    (i : Fin m) : HalfEdge (V ⊕ W) (L ⊕ M) :=
  sumEquiv V W L M (Sum.map c₁ c₂ (τ.symm i))

/-- The components of a part of a graph, and the half-edges in them. -/
theorem IsSpreadByDegree.two_mul_card_of_map {Γ : Diagram V L} {Γ' : Diagram W M}
    {c : Fin p → HalfEdge V L} (hc : Γ.IsSpreadByDegree c) {C : Fin m → HalfEdge W M}
    {t : V ⊕ L → W ⊕ M} (ht : Injective t) {ι : Fin p → Fin m} (hι : Injective ι)
    (hC : ∀ i, vertexOf (C (ι i)) = t (vertexOf (c i)))
    (hC' : ∀ j a, vertexOf (C j) = t a → ∃ i, ι i = j)
    (hlink : ∀ a b, Γ'.Linked (t a) b ↔ ∃ b', b = t b' ∧ Γ.Linked a b') (a : V ⊕ L) :
    2 * Nat.card {j // Γ'.Linked (t a) (vertexOf (C j))} = Nat.card {b // Γ'.Linked (t a) b} := by
  have e1 : {i // Γ.Linked a (vertexOf (c i))} ≃ {j // Γ'.Linked (t a) (vertexOf (C j))} :=
    Equiv.ofBijective (fun i => ⟨ι i.1, (hlink _ _).mpr ⟨_, hC i.1, i.2⟩⟩)
      ⟨fun i j h => Subtype.ext (hι (congrArg Subtype.val h)), fun ⟨j, hj⟩ => by
        obtain ⟨b, hb, hab⟩ := (hlink _ _).mp hj
        obtain ⟨i, rfl⟩ := hC' j b hb
        rw [hC] at hb
        exact ⟨⟨i, by rwa [ht hb]⟩, rfl⟩⟩
  have e2 : {b // Γ.Linked a b} ≃ {b // Γ'.Linked (t a) b} :=
    Equiv.ofBijective (fun b => ⟨t b.1, (hlink _ _).mpr ⟨_, rfl, b.2⟩⟩)
      ⟨fun b b' h => Subtype.ext (ht (congrArg Subtype.val h)), fun ⟨b, hb⟩ => by
        obtain ⟨b', rfl, hab⟩ := (hlink _ _).mp hb
        exact ⟨⟨b', hab⟩, rfl⟩⟩
  rw [← Nat.card_congr e1, ← Nat.card_congr e2]
  exact hc a

/-- Half-edges in each component of both parts as many as its degree. -/
theorem IsSpreadByDegree.sum (τ : Fin p ⊕ Fin q ≃ Fin m) {Γ : Diagram V L} {Δ : Diagram W M}
    {c₁ : Fin p → HalfEdge V L} {c₂ : Fin q → HalfEdge W M} (h₁ : Γ.IsSpreadByDegree c₁)
    (h₂ : Δ.IsSpreadByDegree c₂) : (Γ.sum Δ).IsSpreadByDegree (unionCuts τ c₁ c₂) := by
  have el : ∀ i, vertexOf (unionCuts τ c₁ c₂ (τ (Sum.inl i))) =
      Sum.map Sum.inl Sum.inl (vertexOf (c₁ i)) := fun i => by
    rw [unionCuts, τ.symm_apply_apply]
    exact vertexOf_sumEquiv_inl _
  have er : ∀ j, vertexOf (unionCuts τ c₁ c₂ (τ (Sum.inr j))) =
      Sum.map Sum.inr Sum.inr (vertexOf (c₂ j)) := fun j => by
    rw [unionCuts, τ.symm_apply_apply]
    exact vertexOf_sumEquiv_inr _
  have hne : ∀ (a : V ⊕ L) (b : W ⊕ M),
      (Sum.map Sum.inl Sum.inl a : (V ⊕ W) ⊕ (L ⊕ M)) ≠ Sum.map Sum.inr Sum.inr b := by
    rintro (v | l) (w | m) <;> simp
  have left := h₁.two_mul_card_of_map (Γ' := Γ.sum Δ) (C := unionCuts τ c₁ c₂)
    (Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩)
    (τ.injective.comp Sum.inl_injective) el (fun j a h => by
      obtain ⟨j | j, rfl⟩ := τ.surjective j
      · exact ⟨j, rfl⟩
      · exact absurd (h.symm.trans (er j)) (hne _ _))
    fun a b => ⟨Linked.of_sum_inl, fun ⟨b', hb, h⟩ => hb ▸ h.sum_inl Δ⟩
  have right := h₂.two_mul_card_of_map (Γ' := Γ.sum Δ) (C := unionCuts τ c₁ c₂)
    (Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩)
    (τ.injective.comp Sum.inr_injective) er (fun j a h => by
      obtain ⟨j | j, rfl⟩ := τ.surjective j
      · exact absurd ((el j).symm.trans h) (hne _ _)
      · exact ⟨j, rfl⟩)
    fun a b => ⟨Linked.of_sum_inr, fun ⟨b', hb, h⟩ => hb ▸ h.sum_inr Γ⟩
  rintro ((v | w) | (l | m))
  · exact left (Sum.inl v)
  · exact right (Sum.inl w)
  · exact left (Sum.inr l)
  · exact right (Sum.inr m)

end Diagram

/-- The names of the cuts of both parts, in their order. -/
theorem finRange_add (p q : ℕ) : List.finRange (p + q) =
    (List.finRange p).map (fun i => finSumFinEquiv (Sum.inl i)) ++
      (List.finRange q).map fun j => finSumFinEquiv (Sum.inr j) := by
  have h : Fin.append (fun i => finSumFinEquiv (Sum.inl i)) (fun j => finSumFinEquiv (Sum.inr j)) =
      (id : Fin (p + q) → Fin (p + q)) := Fin.append_castAdd_natAdd (f := id)
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map, ← List.ofFn_fin_append, h, List.ofFn_id]

theorem filterMap_finRange_left (p q : ℕ) :
    (List.finRange (p + q)).filterMap (fun z => (finSumFinEquiv.symm z).getLeft?) =
      List.finRange p := by
  rw [finRange_add, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  simp [Function.comp_def]

theorem filterMap_finRange_right (p q : ℕ) :
    (List.finRange (p + q)).filterMap (fun z => (finSumFinEquiv.symm z).getRight?) =
      List.finRange q := by
  rw [finRange_add, List.filterMap_append, List.filterMap_map, List.filterMap_map]
  simp [Function.comp_def]

/-- **A disjoint union with cuts in both parts** is the union of the cut diagrams. -/
theorem iso_cutEdges_unionAt {p q : ℕ} (D E : TangleDiagram Unit) (c₁ : Fin p → HalfEdge D.V D.L)
    (c₂ : Fin q → HalfEdge E.V E.L) :
    Iso (freeKinds (Unit ⊕ Colour (p + q)))
      (((D.cutEdges c₁).embedSites
          (isPartialInv_labelInv (isPartialInv_left finSumFinEquiv))).stack
        ((E.cutEdges c₂).embedSites (isPartialInv_labelInv (isPartialInv_right finSumFinEquiv))))
      ((unionAt () D E).cutEdges (unionCuts finSumFinEquiv c₁ c₂)) := by
  let g : (D.L ⊕ Fin p × Fin 2) ⊕ (E.L ⊕ Fin q × Fin 2) ≃ (D.L ⊕ E.L) ⊕ Fin (p + q) × Fin 2 :=
    (Equiv.sumSumSumComm D.L (Fin p × Fin 2) E.L (Fin q × Fin 2)).trans
      (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumProdDistrib (Fin p) (Fin q) (Fin 2)).symm.trans
        (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))))
  have hl : ∀ y, halfEdgeEquiv (Equiv.refl (D.V ⊕ E.V)) g (sumEquiv _ _ _ _ (Sum.inl y)) =
      cutMap (fun x => sumEquiv D.V E.V D.L E.L (Sum.inl x))
        (fun i => finSumFinEquiv (Sum.inl i)) y := by
    rintro (⟨v, i⟩ | l | ⟨i, b⟩) <;> rfl
  have hr : ∀ y, halfEdgeEquiv (Equiv.refl (D.V ⊕ E.V)) g (sumEquiv _ _ _ _ (Sum.inr y)) =
      cutMap (fun x => sumEquiv D.V E.V D.L E.L (Sum.inr x))
        (fun i => finSumFinEquiv (Sum.inr i)) y := by
    rintro (⟨v, i⟩ | l | ⟨i, b⟩) <;> rfl
  refine iso_of_labels (Equiv.refl _) g (fun x => ?_) fun z => ?_
  · obtain ⟨y | y, rfl⟩ := (sumEquiv _ _ _ _).surjective x
    · have h := D.graph.cut_pair_cutMap c₁ (C := unionCuts finSumFinEquiv c₁ c₂)
        ((sumEquiv _ _ _ _).injective.comp Sum.inl_injective)
        (isPartialInv_left finSumFinEquiv) (sum_pair_inl D.graph E.graph)
        (fun i => by simp [unionCuts]) (fun j hj x hx => ?_) (List.finRange (p + q)) y
      · rw [filterMap_finRange_left] at h
        refine (congrArg _ (hl y)).trans (h.trans ((hl _).symm.trans ?_))
        exact congrArg _ (sum_pair_inl (D.cutEdges c₁).graph (E.cutEdges c₂).graph y).symm
      · have hx := (sumEquiv _ _ _ _).injective hx
        generalize finSumFinEquiv.symm j = j at hj hx
        rcases j with j | j
        · cases hj
        · exact Sum.inr_ne_inl hx
    · have h := E.graph.cut_pair_cutMap c₂ (C := unionCuts finSumFinEquiv c₁ c₂)
        ((sumEquiv _ _ _ _).injective.comp Sum.inr_injective)
        (isPartialInv_right finSumFinEquiv) (sum_pair_inr D.graph E.graph)
        (fun i => by simp [unionCuts]) (fun j hj x hx => ?_) (List.finRange (p + q)) y
      · rw [filterMap_finRange_right] at h
        refine (congrArg _ (hr y)).trans (h.trans ((hr _).symm.trans ?_))
        exact congrArg _ (sum_pair_inr (D.cutEdges c₁).graph (E.cutEdges c₂).graph y).symm
      · have hx := (sumEquiv _ _ _ _).injective hx
        generalize finSumFinEquiv.symm j = j at hj hx
        rcases j with j | j
        · exact Sum.inl_ne_inr hx
        · cases hj
  · obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
    refine List.Perm.of_eq ?_
    change [Sum.inr (finSumFinEquiv z, 0), Sum.inr (finSumFinEquiv z, 1)] =
      List.map g ((((finSumFinEquiv.symm (finSumFinEquiv z)).getLeft?.map Sum.inr).elim []
          (D.cutEdges c₁).legs).map (@Sum.inl (D.L ⊕ Fin p × Fin 2) (E.L ⊕ Fin q × Fin 2)) ++
        (((finSumFinEquiv.symm (finSumFinEquiv z)).getRight?.map Sum.inr).elim []
          (E.cutEdges c₂).legs).map (@Sum.inr (D.L ⊕ Fin p × Fin 2) (E.L ⊕ Fin q × Fin 2)))
    rw [finSumFinEquiv.symm_apply_apply]
    rcases z with i | j <;> rfl

end Jacobi

end

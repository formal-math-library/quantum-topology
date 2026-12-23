import Canon.Jacobi.GaussianIntegral
import Canon.Lemmas.Jacobi.GaussianParts.Glued
import Canon.Lemmas.Jacobi.Wheeling.GlueStack

/-!
# The coloured open diagram of a graph with named legs

A graph with named legs and a colour for every leg gives a coloured open diagram when every
component has a leg, and zero otherwise. This is a linear map on the space of graphs, which turns
disjoint unions into products, and the class of a coloured diagram is the image of its graph.

## Main definitions and results

* `Jacobi.GaussianParts.openClass`: the linear map.
* `Jacobi.GaussianParts.openClass_union`: it is multiplicative.
* `Jacobi.GaussianParts.strutPairing_openClass_cls`: the pairing of the image of a graph.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable (k : Type*) [CommRing k] {q : ℕ}

/-- Every component of the graph has a leg. -/
abbrev AllLinked {V L : Type*} (G : Diagram V L) : Prop :=
  ∀ v : V, ∃ l : L, G.Linked (Sum.inl v) (Sum.inr l)

variable {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {V W : Type}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- The coloured diagram of a graph every component of which has a leg. -/
def colouredTangle (G : Diagram V L) (col : L → Colour q) (h : AllLinked G) :
    TangleDiagram (Colour q) where
  V := V
  L := L
  graph := G
  legs s := (Finset.univ.filter fun l => col l = s).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t hst l hs ht := by
    simp only [Finset.mem_toList, Finset.mem_filter] at hs ht
    exact hst (hs.2.symm.trans ht.2)
  legs_cover l := ⟨col l, by simp⟩
  linked_leg := h

/-- The legs at a colour are those of that colour. -/
theorem mem_colouredTangle_legs (G : Diagram V L) (col : L → Colour q) (h : AllLinked G)
    (s : Colour q) (l : L) : l ∈ (colouredTangle G col h).legs s ↔ col l = s :=
  Finset.mem_toList.trans (by simp)

open Classical in
/-- The class of the coloured diagram of a graph, zero when a component has no leg. -/
def openValue (G : Diagram V L) (col : L → Colour q) : TangleSpace k (colourKinds q) :=
  if h : AllLinked G then of k _ (colouredTangle G col h) else 0

variable {k}

/-- A graph with a leg on every component has the value of its coloured diagram. -/
theorem openValue_of_linked {G : Diagram V L} (col : L → Colour q) (h : AllLinked G) :
    openValue k G col = of k _ (colouredTangle G col h) :=
  dif_pos h

/-- A graph with a component without legs has value zero. -/
theorem openValue_of_not_linked {G : Diagram V L} (col : L → Colour q) (h : ¬ AllLinked G) :
    openValue k G col = 0 :=
  dif_neg h

/-- Renaming the vertices and the legs does not change the value. -/
theorem openValue_map (G : Diagram V L) (f : V ≃ W) (g : L ≃ M) (col : L → Colour q)
    (col' : M → Colour q) (hcol : ∀ l, col' (g l) = col l) :
    openValue k (G.map (halfEdgeEquiv f g)) col' = openValue k G col := by
  have hiff : AllLinked (G.map (halfEdgeEquiv f g)) ↔ AllLinked G :=
    forall_exists_linked_map_iff G f g
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h, openValue_of_linked col' (hiff.mpr h)]
    refine of_iso (colouredOpenAlgebra.iso_of_equiv (D := colouredTangle G col h)
      (E := colouredTangle _ col' (hiff.mpr h)) f g (fun x => map_pair_apply _ _ x)
      fun s l => ?_)
    exact ((mem_colouredTangle_legs _ col' (hiff.mpr h) s (g l)).trans
      (Eq.congr (hcol l) rfl)).trans
      (mem_colouredTangle_legs G col h s l).symm
  · rw [openValue_of_not_linked col h, openValue_of_not_linked col' (mt hiff.mp h)]

/-- Reversing the cyclic order at a vertex changes the sign. -/
theorem openValue_swap_slots (G : Diagram V L) (col : L → Colour q) (v : V) {i j : Fin 3}
    (hij : i ≠ j) :
    openValue k (G.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j)))) col =
      -openValue k G col := by
  have hiff := forall_exists_linked_conj_swap_iff G (Sum.inl (v, i)) (Sum.inl (v, j))
    (Linked.refl G _) (Linked.refl _ _)
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h, openValue_of_linked col (hiff.mpr h)]
    exact TangleSpace.of_swapSlots (colouredTangle G col h) v hij
  · rw [openValue_of_not_linked col h, openValue_of_not_linked col (mt hiff.mp h), neg_zero]

/-- The value respects the IHX relation. -/
theorem openValue_ihx (G : Diagram V L) (col : L → Colour q) {v w : V} (hvw : v ≠ w)
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) :
    openValue k G col =
      openValue k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 1)))) col +
        openValue k (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, 2)))) col := by
  have hiff : ∀ j : Fin 3, j ≠ 0 →
      (AllLinked (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))) ↔ AllLinked G) := by
    intro j hj
    refine forall_exists_linked_conj_swap_iff G _ _ ?_ ?_
    · have h := G.linked_pair (Sum.inl (v, 0))
      rwa [hG] at h
    · have hp : (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).pair (Sum.inl (v, 0)) =
          Sum.inl (w, 0) := by
        simp [Equiv.swap_apply_of_ne_of_ne, hG, hvw, hvw.symm, hj.symm]
      have h := (G.conj (Equiv.swap (Sum.inl (v, 2)) (Sum.inl (w, j)))).linked_pair
        (Sum.inl (v, 0))
      rwa [hp] at h
  by_cases h : AllLinked G
  · rw [openValue_of_linked col h, openValue_of_linked col ((hiff 1 (by decide)).mpr h),
      openValue_of_linked col ((hiff 2 (by decide)).mpr h)]
    exact TangleSpace.of_ihx (colouredTangle G col h) hG hvw
  · rw [openValue_of_not_linked col h, openValue_of_not_linked col (mt (hiff 1 (by decide)).mp h),
      openValue_of_not_linked col (mt (hiff 2 (by decide)).mp h), add_zero]

variable (k) in
/-- The linear map that sends the class of a graph to the class of its coloured diagram, and to
zero when a component of the graph has no leg. -/
def openClass (col : L → Colour q) : Space k L →ₗ[k] TangleSpace k (colourKinds q) :=
  Space.lift (fun _ D => openValue k D col)
    (fun _ D f => (congrArg (fun e => openValue k (D.map e) col)
      (by ext (⟨v, i⟩ | l) <;> rfl)).trans (openValue_map D f (Equiv.refl L) col col fun _ => rfl))
    (fun _ D v _ _ hij => openValue_swap_slots D col v hij)
    (fun _ D _ _ hvw h => openValue_ihx D col hvw h)

/-- The open class of a graph is its open value. -/
theorem openClass_cls (col : L → Colour q) (G : Diagram V L) :
    openClass k col (G.cls k) = openValue k G col := by
  unfold openClass Diagram.cls
  refine (Space.lift_of _ _ _ _ _ _).trans ?_
  exact (congrArg (fun e => openValue k (G.map e) col) (by ext (⟨v, i⟩ | l) <;> rfl)).trans
    (openValue_map G (Fintype.equivFin V) (Equiv.refl L) col col fun _ => rfl)

/-- Renaming the legs and carrying the colours along does not change the class. -/
theorem openClass_relabelLegs (g : L ≃ M) (col : L → Colour q) (col' : M → Colour q)
    (hcol : ∀ l, col' (g l) = col l) (x : Space k L) :
    openClass k col' (Space.relabelLegs k g x) = openClass k col x := by
  refine LinearMap.congr_fun (f := (openClass k col').comp (Space.relabelLegs k g))
    (Space.hom_ext fun n D => ?_) x
  rw [LinearMap.comp_apply, Space.relabelLegs_of]
  unfold openClass
  refine (Space.lift_of _ _ _ _ _ _).trans (Eq.trans ?_ (Space.lift_of _ _ _ _ _ _).symm)
  exact (congrArg (fun e => openValue k (D.map e) col') (by ext (⟨v, i⟩ | l) <;> rfl)).trans
    (openValue_map D (Equiv.refl _) g col col' hcol)

/-- The class of a coloured diagram is the image of its graph. -/
theorem of_eq_openClass (D : TangleDiagram (Colour q)) :
    of k (colourKinds q) D = openClass k D.site (D.graph.cls k) := by
  rw [openClass_cls, openValue_of_linked D.site D.linked_leg]
  refine of_iso (colouredOpenAlgebra.iso_of_equiv (D := colouredTangle _ _ D.linked_leg) (E := D)
    (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun s l => ?_)
  · have e : ∀ y : HalfEdge D.V D.L, halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) y = y := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg D.graph.pair (e x)).trans (e _).symm
  · refine Iff.trans ?_ (mem_colouredTangle_legs D.graph D.site D.linked_leg s l).symm
    change l ∈ D.legs s ↔ D.site l = s
    exact ⟨fun h => D.site_eq_of_mem h, fun h => h ▸ D.mem_legs_site l⟩

/-- The disjoint union goes to the product. -/
theorem openClass_union (c : L → Colour q) (d : M → Colour q) (x : Space k L) (y : Space k M) :
    openClass k (Sum.elim c d) (Space.union k x y) = openClass k c x * openClass k d y := by
  induction x using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, add_mul]
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha, smul_mul_assoc]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb, mul_add]
    | hsmul r a ha => simp only [map_smul, ha, mul_smul_comm]
    | hof m E =>
      rw [← Diagram.cls_fin, ← Diagram.cls_fin (R := k) m E, Space.union_cls_cls, openClass_cls,
        openClass_cls, openClass_cls]
      have hiff := forall_exists_linked_sum_iff D E
      by_cases hDE : AllLinked (D.sum E)
      · obtain ⟨hD, hE⟩ := hiff.mp hDE
        rw [openValue_of_linked _ hDE, openValue_of_linked _ hD, openValue_of_linked _ hE,
          colouredOpenAlgebra.of_mul_of]
        refine (of_iso (colouredOpenAlgebra.iso_of_equiv
          (D := colouredTangle (D.sum E) (Sum.elim c d) hDE)
          (E := (colouredTangle D c hD).stack (colouredTangle E d hE)) (Equiv.refl _)
          (Equiv.refl _) (fun z => ?_) fun s l => ?_)).symm
        · have e : ∀ z : HalfEdge (Fin n ⊕ Fin m) (L ⊕ M),
              halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) z = z := by
            rintro (⟨v, i⟩ | l) <;> rfl
          exact (congrArg (D.sum E).pair (e z)).trans (e _).symm
        · refine Iff.trans ?_ (mem_colouredTangle_legs _ _ hDE s l).symm
          change l ∈ ((colouredTangle D c hD).legs s).map Sum.inl ++
            ((colouredTangle E d hE).legs s).map Sum.inr ↔ _
          rcases l with l | l
          · exact ⟨fun h => (mem_colouredTangle_legs D c hD s l).mp
              ((List.mem_map_of_injective Sum.inl_injective).mp ((List.mem_append.mp h).resolve_right
                fun h' => by obtain ⟨x, -, hx⟩ := List.mem_map.mp h'; exact Sum.inr_ne_inl hx)),
              fun h => List.mem_append_left _ ((List.mem_map_of_injective Sum.inl_injective).mpr
                ((mem_colouredTangle_legs D c hD s l).mpr h))⟩
          · exact ⟨fun h => (mem_colouredTangle_legs E d hE s l).mp
              ((List.mem_map_of_injective Sum.inr_injective).mp ((List.mem_append.mp h).resolve_left
                fun h' => by obtain ⟨x, -, hx⟩ := List.mem_map.mp h'; exact Sum.inl_ne_inr hx)),
              fun h => List.mem_append_right _ ((List.mem_map_of_injective Sum.inr_injective).mpr
                ((mem_colouredTangle_legs E d hE s l).mpr h))⟩
      · rw [openValue_of_not_linked _ hDE]
        by_cases hD : AllLinked D
        · have hE : ¬ AllLinked E := fun hE => hDE (hiff.mpr ⟨hD, hE⟩)
          rw [openValue_of_not_linked d hE, mul_zero]
        · rw [openValue_of_not_linked c hD, zero_mul]

open Classical in
/-- The pairing of the image of a graph. -/
theorem strutPairing_openClass_cls {K : Type*} [Field K] [CharZero K]
    (A : Matrix (Colour q) (Colour q) K) (col : L → Colour q) (G : Diagram V L) :
    strutPairing A (openClass K col (G.cls K)) =
      if AllLinked G then glueThroughStruts A col (G.cls K) else 0 := by
  rw [openClass_cls]
  split_ifs with h
  · rw [openValue_of_linked col h, strutPairing, TangleSpace.lift_of]
    refine congrArg (fun c => glueThroughStruts A c (G.cls K)) (funext fun l => ?_)
    exact (colouredTangle G col h).site_eq_of_mem ((mem_colouredTangle_legs G col h _ l).mpr rfl)
  · rw [openValue_of_not_linked col h, map_zero]

end GaussianParts

end Jacobi

end

/-
Antisymmetry, IHX and the Kirchhoff law for marked graphs.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Shift
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Flip

/-!
# Antisymmetry, IHX and the Kirchhoff law for marked graphs

The value of a marked graph changes sign when two half-edges at a vertex exchange their partners
together with their marks.  At an edge with constant marks it satisfies the relation IHX.  One leg
more next to a vertex, on each of its three half-edges in turn, gives terms with sum zero; so only
the constant coefficient counts of a mark on an edge that ends at a loop.

## Main definitions

* `FurtherTheorems.LoopExpansion.closeLegs`: the loop part of a graph some of whose legs are glued.
* `FurtherTheorems.LoopExpansion.detach`: one leg more, taken off its edge.

## Main results

* `FurtherTheorems.LoopExpansion.closedValue_swapSlots`: antisymmetry.
* `FurtherTheorems.LoopExpansion.closedValue_ihx`: the relation IHX.
* `FurtherTheorems.LoopExpansion.sum_closedTerm_incr`: the Kirchhoff law at a vertex.
* `FurtherTheorems.LoopExpansion.closedValue_bridge`: marks on an edge that ends at a loop.
-/

noncomputable section

namespace FurtherTheorems.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.GaussianParts SkeinStructure.LoopExpansion
  SkeinStructure.LoopExpansion.Beads

variable (k : Type*) [CommRing k] (ℓ : ℕ) {L : Type} [Fintype L] [DecidableEq L] (p : LegPairs L)

section Close

variable (B : Type) [Fintype B] [DecidableEq B]

omit [Fintype L] [DecidableEq L] [Fintype B] [DecidableEq B] in
/-- The pairs of the legs in `L`, with the legs in `B` left free, form an involution. -/
theorem freePairs (l : L ⊕ B) : Sum.map p.1 id (Sum.map p.1 id l) = l := by
  rcases l with l | b
  · exact congrArg Sum.inl (p.2 l)
  · rfl

/-- The loop part of a graph whose legs in `L` are glued in pairs and whose legs in `B` are free
legs of one colour. -/
def closeLegs : Space k (L ⊕ B) →ₗ[k] OpenSpace k :=
  loopComponent k ℓ ∘ₗ colouredOpenAlgebra.toOpenLinear k ∘ₗ
    openClass k (fun _ => (0 : Colour 1)) ∘ₗ
      Space.contract k 0 (Sum.map p.1 id : L ⊕ B → L ⊕ B) (freePairs p B)

end Close

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The terms of a marked graph are the loop parts of the graph with the legs of the marks. -/
theorem closedTerm_eq_closeLegs (G : Diagram V L) (n : HalfEdge V L → ℕ) :
    closedTerm k ℓ G p n = closeLegs k ℓ p (Bead n) ((attachGraph G n).cls k) :=
  rfl

variable {k ℓ p}

/-- The loop part does not depend on the names of the vertices and of the free legs. -/
theorem closeLegs_map {W W' B B' : Type} [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']
    [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] (H : Diagram W (L ⊕ B))
    (φ : W ≃ W') (β : B ≃ B') :
    closeLegs k ℓ p B' ((H.map (isoEquiv φ ((Equiv.refl L).sumCongr β))).cls k) =
      closeLegs k ℓ p B (H.cls k) := by
  have hcls : (H.map (isoEquiv φ ((Equiv.refl L).sumCongr β))).cls k =
      Space.relabelLegs k ((Equiv.refl L).sumCongr β) (H.cls k) := by
    rw [Space.relabelLegs_cls, ← Diagram.cls_relabel (H.relabelLegs _) φ, Diagram.relabel,
      Diagram.relabelLegs, Diagram.map_map]
    congr 2
    ext x
    rcases x with ⟨v, i⟩ | l <;> rfl
  have hcomm : ∀ x : L ⊕ B, Sum.map p.1 id ((Equiv.refl L).sumCongr β x) =
      (Equiv.refl L).sumCongr β (Sum.map p.1 id x) := by
    rintro (l | b) <;> rfl
  unfold closeLegs
  simp only [LinearMap.comp_apply]
  rw [hcls, Space.contract_relabelLegs k 0 _ (freePairs p B) (freePairs p B') hcomm]
  exact congrArg (fun y => loopComponent k ℓ (colouredOpenAlgebra.toOpenLinear k y))
    (openClass_relabelLegs _ _ _ (fun _ => rfl) _)

/-- The legs of the marks have decidable equality. -/
local instance decidableEqBead (n : HalfEdge V L → ℕ) : DecidableEq (Bead n) := inferInstance

section Swap

variable (G : Diagram V L) (a b : V × Fin 3)

/-- Two half-edges at vertices exchange their roles. -/
abbrev slotSwap (L : Type) [DecidableEq L] (a b : V × Fin 3) : Equiv.Perm (HalfEdge V L) :=
  Equiv.swap (Sum.inl a) (Sum.inl b)

omit [Fintype V] [Fintype L] in
/-- When two half-edges at vertices exchange their partners together with their legs, the old
half-edges do so in the graph with the legs. -/
theorem attachGraph_conj_swap (m : HalfEdge V L → ℕ) :
    attachGraph (G.conj (slotSwap L a b)) m =
      ((attachGraph G fun h => m (slotSwap L a b h)).conj
        (Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2)))).map
          (isoEquiv ((Equiv.refl V).sumCongr
              (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) (slotSwap L a b)))
            ((Equiv.refl L).sumCongr
              (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) (slotSwap L a b)))) := by
  set σ := slotSwap L a b
  set n : HalfEdge V L → ℕ := fun h => m (σ h) with hn
  set g : Equiv.Perm (BeadedHalfEdge n) :=
    Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2)) with hg
  set Θ := isoEquiv ((Equiv.refl V).sumCongr
      (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ))
    ((Equiv.refl L).sumCongr (Equiv.sigmaCongrLeft (β := fun h => Fin (m h)) σ)) with hΘ
  have hold : ∀ h, Θ (oldHalf n h) = oldHalf m h := by rintro (⟨v, j⟩ | l) <;> rfl
  have hgold : ∀ h, g (oldHalf n h) = oldHalf n (σ h) := fun h =>
    (oldHalf_injective n).swap_apply (Sum.inl a) (Sum.inl b) h
  have key : ∀ x : BeadedHalfEdge n, Θ (g x) = embedHalf σ m x := by
    rintro (⟨v | ⟨h, i⟩, j⟩ | l | ⟨h, i⟩)
    · exact (congrArg Θ (hgold (Sum.inl (v, j)))).trans (hold _)
    · rw [hg, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
    · exact (congrArg Θ (hgold (Sum.inr l))).trans (hold _)
    · rw [hg, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      rfl
  refine Diagram.ext fun y => ?_
  obtain ⟨x, rfl⟩ := (g.trans Θ).surjective y
  rw [Equiv.trans_apply, map_pair_apply, map_pair_apply, attachGraph_pair, attachGraph_pair, key,
    key]
  exact (attachFun_natural σ m (fun h => map_pair_apply _ _ h) x).symm

/-- The terms after such an exchange. -/
theorem closedTerm_conj_swap (n : HalfEdge V L → ℕ) :
    closedTerm k ℓ (G.conj (slotSwap L a b)) p (fun h => n (slotSwap L a b h)) =
      closeLegs k ℓ p (Bead n) (((attachGraph G n).conj
        (Equiv.swap (Sum.inl (Sum.inl a.1, a.2)) (Sum.inl (Sum.inl b.1, b.2)))).cls k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = fun h => m (slotSwap L a b h) :=
    ⟨fun h => n (slotSwap L a b h), funext fun h => congrArg n (Equiv.swap_apply_self _ _ _).symm⟩
  have hm : (fun h => m (slotSwap L a b (slotSwap L a b h))) = m :=
    funext fun h => congrArg m (Equiv.swap_apply_self _ _ _)
  rw [hm, closedTerm_eq_closeLegs, attachGraph_conj_swap]
  exact closeLegs_map _ _ _

/-- **Antisymmetry for the terms of a marked graph.** -/
theorem closedTerm_swapSlots (n : HalfEdge V L → ℕ) (v : V) {i j : Fin 3} (hij : i ≠ j) :
    closedTerm k ℓ (G.conj (slotSwap L (v, i) (v, j))) p
      (fun h => n (slotSwap L (v, i) (v, j) h)) = -closedTerm k ℓ G p n := by
  rw [closedTerm_conj_swap, closedTerm_eq_closeLegs, ← map_neg]
  exact congrArg _ (cls_swap_slots _ _ hij)

/-- **The relation IHX for the terms of a marked graph**, at an edge without legs. -/
theorem closedTerm_ihx {v w : V} (hvw : v ≠ w)
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (n : HalfEdge V L → ℕ)
    (hv : n (Sum.inl (v, 0)) = 0) (hw : n (Sum.inl (w, 0)) = 0) :
    closedTerm k ℓ G p n =
      closedTerm k ℓ (G.conj (slotSwap L (v, 2) (w, 1))) p
          (fun h => n (slotSwap L (v, 2) (w, 1) h)) +
        closedTerm k ℓ (G.conj (slotSwap L (v, 2) (w, 2))) p
          (fun h => n (slotSwap L (v, 2) (w, 2) h)) := by
  have hpair : (attachGraph G n).pair (Sum.inl (Sum.inl v, 0)) = Sum.inl (Sum.inl w, 0) := by
    rw [attachGraph_pair]
    change enter G n (Sum.inl (v, 0)) = _
    rw [enter, dif_neg (by omega), dif_neg (by rw [hG]; omega), hG]
    rfl
  rw [closedTerm_conj_swap, closedTerm_conj_swap, closedTerm_eq_closeLegs, ← map_add]
  exact congrArg _ (cls_ihx _ (fun h => hvw (Sum.inl_injective h)) hpair)

end Swap

section Kirchhoff

variable (G : Diagram V L) (n : HalfEdge V L → ℕ) (h₀ : HalfEdge V L)

/-- The half-edges of the graph with legs among those of the graph with one leg more. -/
def keepHalf : BeadedHalfEdge n → HalfEdge (V ⊕ Option (Bead n)) (L ⊕ Option (Bead n)) :=
  Sum.map (Prod.map (Sum.map id some) id) (Sum.map id some)

/-- The names of the graph with one leg more at `h₀`. -/
abbrev addHalf :
    HalfEdge (V ⊕ Option (Bead n)) (L ⊕ Option (Bead n)) ≃ BeadedHalfEdge (incr n h₀) :=
  isoEquiv ((Equiv.refl V).sumCongr (shiftEquiv n h₀)) ((Equiv.refl L).sumCongr (shiftEquiv n h₀))

omit [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] in
/-- The half-edges of the graph with legs are distinct. -/
theorem keepHalf_injective : Function.Injective (keepHalf n) :=
  (Function.Injective.prodMap (Function.Injective.sumMap Function.injective_id
    (Option.some_injective _)) Function.injective_id).sumMap
    (Function.Injective.sumMap Function.injective_id (Option.some_injective _))

/-- The graph with one leg more at `h₀`, whose vertex is taken off the edge of `h₀`. -/
def detach : Diagram (V ⊕ Option (Bead n)) (L ⊕ Option (Bead n)) :=
  ((attachGraph G (incr n h₀)).map (addHalf n h₀).symm).conj
    (Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1)))

omit [Fintype V] [Fintype L] in
/-- The place of a half-edge of the graph with legs in the graph with one leg more. -/
theorem addHalf_swap (x : BeadedHalfEdge n) :
    addHalf n h₀ (Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1))
      (keepHalf n x)) = shiftHalf n h₀ x := by
  by_cases hx : x = oldHalf n h₀
  · rw [hx, Equiv.swap_apply_left, shiftHalf_oldHalf, shiftOld, if_pos rfl]
    rfl
  · rw [Equiv.swap_apply_of_ne_of_ne ((keepHalf_injective n).ne hx)
      (by rcases x with ⟨v | b, j⟩ | l <;> simp [keepHalf])]
    rcases x with ⟨v | b, j⟩ | l | b
    · exact (if_neg fun h : Sum.inl (v, j) = h₀ => hx (h ▸ rfl)).symm
    · rfl
    · exact (if_neg fun h : Sum.inr l = h₀ => hx (h ▸ rfl)).symm
    · rfl

omit [Fintype V] [Fintype L] in
/-- The pairing of the graph with the detached vertex. -/
theorem detach_pair (x : HalfEdge (V ⊕ Option (Bead n)) (L ⊕ Option (Bead n))) :
    (detach G n h₀).pair x =
      Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1)) ((addHalf n h₀).symm
        (attachFun G (incr n h₀) (addHalf n h₀
          (Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1)) x)))) := by
  rw [detach, Diagram.conj, map_pair, map_pair, Equiv.symm_swap, Equiv.symm_symm, attachGraph_pair]

omit [Fintype V] [Fintype L] in
/-- The old half-edges are paired as before. -/
theorem detach_keepHalf (x : BeadedHalfEdge n) :
    (detach G n h₀).pair (keepHalf n x) = keepHalf n (attachFun G n x) := by
  rw [detach_pair, addHalf_swap, attachFun_shiftHalf, ← addHalf_swap, Equiv.symm_apply_apply,
    Equiv.swap_apply_self]

omit [Fintype V] [Fintype L] in
/-- The detached vertex carries a loop and the new leg. -/
theorem detach_new :
    (detach G n h₀).pair (Sum.inl (Sum.inr none, 2)) = Sum.inl (Sum.inr none, 1) ∧
      (detach G n h₀).pair (Sum.inl (Sum.inr none, 0)) = Sum.inr (Sum.inr none) := by
  have hold : ∀ j, Sum.inl (Sum.inr none, j) ≠ keepHalf n (oldHalf n h₀) := fun j h => by
    rcases h₀ with ⟨v, i⟩ | l <;> simp [keepHalf, oldHalf] at h
  constructor
  · rw [detach_pair, Equiv.swap_apply_of_ne_of_ne (hold _) (by simp)]
    have e : attachFun G (incr n h₀) (addHalf n h₀ (Sum.inl (Sum.inr none, 2))) =
        addHalf n h₀ (keepHalf n (oldHalf n h₀)) :=
      (attachFun_newBead n h₀ G).trans (by rcases h₀ with ⟨v, i⟩ | l <;> rfl)
    rw [e, Equiv.symm_apply_apply, Equiv.swap_apply_left]
  · rw [detach_pair, Equiv.swap_apply_of_ne_of_ne (hold _) (by simp)]
    have e : attachFun G (incr n h₀) (addHalf n h₀ (Sum.inl (Sum.inr none, 0))) =
        addHalf n h₀ (Sum.inr (Sum.inr none)) := rfl
    rw [e, Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne _ (by simp)]
    rcases h₀ with ⟨v, i⟩ | l <;> simp [keepHalf, oldHalf]

omit [Fintype V] [Fintype L] in
/-- The graph with the detached vertex does not depend on the half-edge. -/
theorem detach_eq (h₁ : HalfEdge V L) : detach G n h₀ = detach G n h₁ := by
  have key : ∀ x y, (detach G n h₀).pair x = y → (detach G n h₁).pair x = y →
      (detach G n h₀).pair x = (detach G n h₁).pair x ∧
        (detach G n h₀).pair y = (detach G n h₁).pair y := fun x y h h' =>
    ⟨h.trans h'.symm, by rw [← h, pair_pair, h, ← h', pair_pair]⟩
  have h1 := key _ _ (detach_new G n h₀).1 (detach_new G n h₁).1
  have h2 := key _ _ (detach_new G n h₀).2 (detach_new G n h₁).2
  have h3 : ∀ x, (detach G n h₀).pair (keepHalf n x) = (detach G n h₁).pair (keepHalf n x) :=
    fun x => (detach_keepHalf G n h₀ x).trans (detach_keepHalf G n h₁ x).symm
  refine Diagram.ext fun x => ?_
  rcases x with ⟨v | _ | b, j⟩ | l | _ | b
  · exact h3 (Sum.inl (Sum.inl v, j))
  · fin_cases j
    exacts [h2.1, h1.2, h1.1]
  · exact h3 (Sum.inl (Sum.inr b, j))
  · exact h3 (Sum.inr (Sum.inl l))
  · exact h2.2
  · exact h3 (Sum.inr (Sum.inr b))

/-- The term with one leg more at `h₀`, in terms of the graph with the detached vertex. -/
theorem closedTerm_incr (h₁ : HalfEdge V L) :
    closedTerm k ℓ G p (incr n h₀) = closeLegs k ℓ p (Option (Bead n)) (((detach G n h₁).conj
      (Equiv.swap (keepHalf n (oldHalf n h₀)) (Sum.inl (Sum.inr none, 1)))).cls k) := by
  rw [detach_eq G n h₁ h₀, detach, conj_swap_conj_swap, closedTerm_eq_closeLegs,
    ← closeLegs_map _ ((Equiv.refl V).sumCongr (shiftEquiv n h₀)) (shiftEquiv n h₀),
    Diagram.map_map, Equiv.symm_trans_self]
  rfl

/-- **The Kirchhoff law for the terms of a marked graph**: one leg more, on the three half-edges at
a vertex in turn. -/
theorem sum_closedTerm_incr (v : V) :
    ∑ j, closedTerm k ℓ G p (incr n (Sum.inl (v, j))) = 0 := by
  have hloop : (detach G n (Sum.inl (v, 0))).pair (Sum.inl (Sum.inr none, 1)) =
      Sum.inl (Sum.inr none, 2) := by
    rw [← (detach_new G n (Sum.inl (v, 0))).1, pair_pair]
  rw [Finset.sum_congr rfl fun j _ => closedTerm_incr G n (Sum.inl (v, j)) (Sum.inl (v, 0)),
    ← map_sum]
  refine (congrArg _ ?_).trans (map_zero _)
  set D := detach G n (Sum.inl (v, 0))
  have hD : D.conj (Equiv.swap (Sum.inl (Sum.inr none, 1)) (Sum.inl (Sum.inr none, 2))) = D := by
    have h := D.conj_swap_self_pair (Sum.inl (Sum.inr none, 1))
    rwa [hloop] at h
  have hneg : ∀ j : Fin 3, (D.conj (Equiv.swap (Sum.inl (Sum.inl v, j))
      (Sum.inl (Sum.inr none, 1)))).cls k =
        -(D.conj (Equiv.swap (Sum.inl (Sum.inl v, j)) (Sum.inl (Sum.inr none, 2)))).cls k :=
    fun j => by
    rw [← cls_swap_slots _ (Sum.inr none) (show (1 : Fin 3) ≠ 2 by decide), ← conj_mul,
      Equiv.mul_swap_eq_swap_mul, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp),
      Equiv.swap_apply_right, conj_mul, hD]
  refine (Finset.sum_congr rfl fun j _ => hneg j).trans ?_
  rw [Finset.sum_neg_distrib, kirchhoff_vertex D hloop (by simp), neg_zero]

end Kirchhoff

section Value

variable (G : Diagram V L) (f : HalfEdge V L → PowerSeries k) (d : ℕ)

/-- A value with the marks permuted, as a sum over the numbers of legs in the old order. -/
theorem closedValue_comp (G' : Diagram V L) (g : Equiv.Perm (HalfEdge V L)) :
    closedValue k ℓ G' p (fun h => f (g h)) d =
      ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (f h)) • closedTerm k ℓ G' p fun h => n (g h) := by
  refine Finset.sum_equiv (g.arrowCongr (Equiv.refl ℕ)) (fun n => ?_) fun n _ => ?_
  · simp only [Finset.mem_filter, Fintype.mem_piFinset]
    exact and_congr ⟨fun h x => h (g.symm x), fun h x => by simpa using h (g x)⟩
      (iff_of_eq (congrArg (· = d) (g.symm.sum_comp n).symm))
  · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact congrArg (· • _) (Fintype.prod_equiv g _ _ fun h => by rw [Equiv.symm_apply_apply])

/-- **Antisymmetry for the values of a marked graph.** -/
theorem closedValue_swapSlots (v : V) {i j : Fin 3} (hij : i ≠ j) :
    closedValue k ℓ (G.conj (slotSwap L (v, i) (v, j))) p
      (fun h => f (slotSwap L (v, i) (v, j) h)) d = -closedValue k ℓ G p f d := by
  rw [closedValue_comp, closedValue, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => by rw [closedTerm_swapSlots G n v hij, smul_neg]

/-- **The relation IHX for the values of a marked graph**, at an edge with constant marks. -/
theorem closedValue_ihx {v w : V} (hvw : v ≠ w)
    (hG : G.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) {a b : k}
    (hv : f (Sum.inl (v, 0)) = PowerSeries.C a) (hw : f (Sum.inl (w, 0)) = PowerSeries.C b) :
    closedValue k ℓ G p f d =
      closedValue k ℓ (G.conj (slotSwap L (v, 2) (w, 1))) p
          (fun h => f (slotSwap L (v, 2) (w, 1) h)) d +
        closedValue k ℓ (G.conj (slotSwap L (v, 2) (w, 2))) p
          (fun h => f (slotSwap L (v, 2) (w, 2) h)) d := by
  rw [closedValue_comp, closedValue_comp, closedValue, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← smul_add]
  by_cases hn : n (Sum.inl (v, 0)) = 0 ∧ n (Sum.inl (w, 0)) = 0
  · rw [closedTerm_ihx G hvw hG n hn.1 hn.2]
  · obtain ⟨h, c, hh, hc⟩ : ∃ h c, n h ≠ 0 ∧ f h = PowerSeries.C c :=
      (not_and_or.1 hn).elim (fun h => ⟨_, _, h, hv⟩) fun h => ⟨_, _, h, hw⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ h) (by rw [hc, PowerSeries.coeff_C, if_neg hh]),
      zero_smul, zero_smul]

variable {G} {v : V} (hG : G.pair (Sum.inl (v, 1)) = Sum.inl (v, 2))
include hG

/-- A leg on an edge that ends at a loop gives zero. -/
theorem closedTerm_bridge (n : HalfEdge V L → ℕ) (hn : n (Sum.inl (v, 2)) = 0) :
    closedTerm k ℓ G p (incr n (Sum.inl (v, 0))) = 0 := by
  have key := sum_closedTerm_incr (k := k) (ℓ := ℓ) (p := p) G n v
  have hm : mergeCount G (incr n (Sum.inl (v, 2))) (Sum.inl (v, 1)) = incr n (Sum.inl (v, 1)) := by
    obtain ⟨h0, h1, h2⟩ := mergeCount_values (incr n (Sum.inl (v, 2))) (Sum.inl (v, 1)) G
    rw [hG] at h0 h1 h2
    funext x
    by_cases hx1 : x = Sum.inl (v, 1)
    · rw [hx1, h0]
      simp [incr, hn]
    by_cases hx2 : x = Sum.inl (v, 2)
    · rw [hx2, h1]
      simp [incr, hn]
    · rw [h2 x hx1 hx2, incr_of_ne _ _ hx1, incr_of_ne _ _ hx2]
  have hflip := closedTerm_mergeCount (k := k) (ℓ := ℓ) (G := G) (incr n (Sum.inl (v, 2)))
    (Sum.inl (v, 1)) p
  rw [hm, hG, incr_self, hn, zero_add, pow_one, neg_one_smul] at hflip
  rwa [Fin.sum_univ_three, hflip, neg_add_cancel_right] at key

/-- **On an edge that ends at a loop only the constant coefficient counts.** -/
theorem closedValue_bridge (hf : f (Sum.inl (v, 2)) = 1) :
    closedValue k ℓ G p (Function.update f (Sum.inl (v, 0))
      (PowerSeries.C (PowerSeries.constantCoeff (f (Sum.inl (v, 0)))))) d =
        closedValue k ℓ G p f d := by
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h0 : n (Sum.inl (v, 0)) = 0
  · refine congrArg (· • _) (Finset.prod_congr rfl fun h _ => ?_)
    by_cases hh : h = Sum.inl (v, 0)
    · rw [hh, Function.update_self, h0, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C]
    · rw [Function.update_of_ne hh]
  rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl (v, 0)))
    (by rw [Function.update_self, PowerSeries.coeff_C, if_neg h0]), zero_smul]
  by_cases h2 : n (Sum.inl (v, 2)) = 0
  · obtain ⟨m, rfl⟩ : ∃ m, n = incr m (Sum.inl (v, 0)) :=
      ⟨Function.update n (Sum.inl (v, 0)) (n (Sum.inl (v, 0)) - 1), by
        rw [incr_eq_update, Function.update_self, Function.update_idem, Nat.sub_add_cancel
          (Nat.one_le_iff_ne_zero.2 h0), Function.update_eq_self]⟩
    rw [closedTerm_bridge hG m (by rwa [incr_of_ne _ _ (by simp)] at h2), smul_zero]
  · rw [Finset.prod_eq_zero (Finset.mem_univ (Sum.inl (v, 2)))
      (by rw [hf, PowerSeries.coeff_one, if_neg h2]), zero_smul]

end Value

end FurtherTheorems.LoopExpansion

end

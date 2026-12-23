/-
The mirror of a code and the exchange of its two families.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.CodeSquare.Partner

/-!
# Symmetries of a code

Turning the numbering of the ends over exchanges the two families and leaves the two generators
of a domain in place; turning it by a quarter exchanges the families and the two generators.
The partner of a split at a reflex corner then exists for either quadrant and either generator.

## Main statements

* `FloerTheory.BorderedUniqueness.CodeSquare.isNiceClosedCode_reflect`,
  `FloerTheory.BorderedUniqueness.CodeSquare.isNiceClosedCode_rotate`: the two symmetries.
* `FloerTheory.BorderedUniqueness.CodeSquare.IsReflex.exists_pair`: exactly two splits, or none.
-/

namespace FloerTheory.BorderedUniqueness.CodeSquare

open Finset Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeDarts

variable {m g : ℕ} {edge edge' : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ circ' : Fin m × Bool → Fin g} {P P' : Finset (Fin m × ZMod 4)} {x y z : Finset (Fin m)}

/-- The circles with the families exchanged. -/
def swapCirc (circ : Fin m × Bool → Fin g) (q : Fin m × Bool) : Fin g :=
  circ (q.1, !q.2)

/-- The arcs read in another numbering of the ends. -/
def conjEdge (e : ZMod 4 ≃ ZMod 4) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
    (d : Fin m × ZMod 4) : Fin m × ZMod 4 :=
  ((edge (d.1, e.symm d.2)).1, e (edge (d.1, e.symm d.2)).2)

/-- The numbering of the ends turned over. -/
def flipEnd : ZMod 4 ≃ ZMod 4 :=
  ⟨fun j => 1 - j, fun j => 1 - j, fun j => by simp, fun j => by simp⟩

/-- The corners under the numbering turned over. -/
def flipCorner : Equiv.Perm (Fin m × ZMod 4) :=
  (Equiv.refl (Fin m)).prodCongr (Equiv.neg (ZMod 4))

/-- The corners under the numbering turned by a quarter. -/
def turnCorner : Equiv.Perm (Fin m × ZMod 4) :=
  (Equiv.refl (Fin m)).prodCongr (Equiv.addRight (-1 : ZMod 4))

/-- Exchanging the families keeps the generators. -/
theorem isGenerator_swapCirc : IsGenerator (swapCirc circ) x ↔ IsGenerator circ x := by
  constructor <;> intro h s i <;> have := h (!s) i <;> simp only [swapCirc, Bool.not_not] at this ⊢ <;>
    exact (congrArg card (Finset.filter_congr fun p _ => Iff.rfl)).trans this

/-- A numbering that exchanges the parities and commutes with the half turn gives a code. -/
theorem isDartCode_conjEdge (hc : IsDartCode edge circ) (e : ZMod 4 ≃ ZMod 4)
    (hflip : ∀ j, decide (e j = 1 ∨ e j = 3) = !decide (j = 1 ∨ j = 3))
    (htwo : ∀ j, e (j + 2) = e j + 2) : IsDartCode (conjEdge e edge) (swapCirc circ) := by
  have col : ∀ d : Fin m × ZMod 4, endColour d = !endColour (d.1, e.symm d.2) := fun d => by
    have := hflip (e.symm d.2)
    rwa [e.apply_symm_apply] at this
  have conj : ∀ (k : ℕ) d, ((fun a => ((conjEdge e edge a).1, (conjEdge e edge a).2 + 2))^[k]
      (d.1, e d.2)) = (((fun a => ((edge a).1, (edge a).2 + 2))^[k] d).1,
        e ((fun a => ((edge a).1, (edge a).2 + 2))^[k] d).2) := by
    intro k d
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp [conjEdge, htwo]
  refine ⟨fun d => ?_, fun d h => ?_, fun d => ?_, fun d => ?_, fun d q hq => ?_⟩
  · simp [conjEdge, hc.edge_edge]
  · refine hc.edge_ne (d.1, e.symm d.2) (Prod.ext (congrArg Prod.fst h :) ?_)
    rw [← e.symm_apply_apply (edge (d.1, e.symm d.2)).2]
    exact congrArg e.symm (congrArg Prod.snd h :)
  · rw [col, col d]
    simp [conjEdge, hc.colour_edge]
  · rw [col d]
    simpa [swapCirc, conjEdge] using hc.circ_edge (d.1, e.symm d.2)
  · obtain ⟨k, hk⟩ := hc.exists_iterate (d.1, e.symm d.2) q (by
      rw [col d] at hq
      simpa [swapCirc] using hq)
    have := congrArg Prod.fst (conj k (d.1, e.symm d.2))
    exact ⟨k, by simpa [hk] using this⟩

/-- The corners of one code are those of another, face by face and crossing by crossing. -/
structure IsTransport (edge edge' : Fin m × ZMod 4 → Fin m × ZMod 4)
    (K : Equiv.Perm (Fin m × ZMod 4)) : Prop where
  /-- A corner stays at its crossing. -/
  fst : ∀ d, (K d).1 = d.1
  /-- The faces have the same sizes. -/
  periodic : ∀ k d, IsPeriodicPt (faceNext edge') k d ↔ IsPeriodicPt (faceNext edge) k (K d)
  /-- Functions of faces are functions of faces. -/
  face : ∀ f : Fin m × ZMod 4 → ℤ,
    (∀ d, f (faceNext edge' d) = f d) ↔ ∀ d, f (K.symm (faceNext edge d)) = f (K.symm d)

/-- The index in a transported code. -/
theorem IsTransport.index_eq {K : Equiv.Perm (Fin m × ZMod 4)} (hK : IsTransport edge edge' K)
    (hc : IsDartCode edge circ) (hc' : IsDartCode edge' circ') (A : Fin m × ZMod 4 → ℤ) :
    index hc' x y (A ∘ K) = index hc x y A := by
  classical
  have hb : ∀ d, (codeMap hc').next ((codeMap hc').next d) = d ↔
      (codeMap hc).next ((codeMap hc).next (K d)) = K d := fun d => by
    simpa [codeMap_next, IsPeriodicPt, IsFixedPt] using hK.periodic 2 d
  simp only [index, DartMap.indexSum, sum_filter, comp_apply]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  all_goals refine Fintype.sum_equiv K _ _ fun d => ?_
  · simp only [hb]
    congr
  · simp only [hK.fst]
  · simp only [hK.fst]

/-- A transport gives a nice code. -/
theorem IsTransport.isNiceClosedCode {K : Equiv.Perm (Fin m × ZMod 4)}
    (hK : IsTransport edge edge' K) (hN : IsNiceClosedCode edge circ P)
    (hc' : IsDartCode edge' circ') (halt : ∀ f : Fin m × ZMod 4 → ℤ, ∀ p,
      alternation (f ∘ K) p = alternation f p ∨ alternation (f ∘ K) p = -alternation f p)
    (hjump : ∀ d : Fin m × ZMod 4, ∃ d', endColour d' = !endColour d ∧
      ((K d' = d ∧ K (d'.1, d'.2 - 1) = (d.1, d.2 - 1)) ∨
        (K d' = (d.1, d.2 - 1) ∧ K (d'.1, d'.2 - 1) = d))) :
    IsNiceClosedCode edge' circ' (P.map K.symm.toEmbedding) := by
  have hmem : ∀ {d}, d ∈ P.map K.symm.toEmbedding ↔ K d ∈ P := fun {d} => by simp
  refine ⟨hc', fun d hd => ?_, fun φ hφ h0 d => ?_, fun e f hf hP he => ?_⟩
  · have e : ((faceOf edge' d).card) = (faceOf edge (K d)).card := by
      rw [card_faceOf hc'.edge_edge, card_faceOf hN.dart.edge_edge,
        minimalPeriod_eq_minimalPeriod_iff]
      exact fun k => hK.periodic k d
    rw [e]
    exact hN.nice _ fun h => hd (hmem.2 h)
  · have hd : HeegaardFloer.IsDomain edge P (φ ∘ K.symm) ∅ ∅ := by
      refine ⟨(hK.face φ).1 hφ.1, fun a ha => hφ.2.1 _ (hmem.2 (by simpa using ha)), fun p => ?_⟩
      have e := hφ.2.2 p
      simp only [notMem_empty, if_false, sub_zero] at e ⊢
      rcases halt (φ ∘ K.symm) p with q | q <;>
        simp only [alternation, comp_apply, K.symm_apply_apply] at q ⊢ <;> omega
    have := hN.admissible _ hd (fun a => h0 _) (K d)
    simpa using this
  · have h0 := hN.jump (!e) (f ∘ K.symm) ((hK.face f).1 hf)
      (fun a ha => hP _ (hmem.2 (by simpa using ha))) fun d hd => ?_
    · funext d
      simpa using congrFun h0 (K d)
    · obtain ⟨d', hcol, hK'⟩ := hjump d
      have hjd := (apply_edge hc'.edge_edge hf d').symm.trans (he d' (by rw [hcol, hd, Bool.not_not]))
      rw [apply_edge hN.dart.edge_edge (f := f ∘ K.symm) ((hK.face f).1 hf)]
      simp only [comp_apply]
      rcases hK' with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← b, show K.symm d = d' from K.symm_apply_eq.2 a.symm, K.symm_apply_apply]
        exact hjd
      · rw [← a, show K.symm d = (d'.1, d'.2 - 1) from K.symm_apply_eq.2 b.symm, K.symm_apply_apply]
        exact hjd.symm

/-- Turning the numbering over transports corners. -/
theorem isTransport_flip (he : ∀ d, edge (edge d) = d) :
    IsTransport edge (conjEdge flipEnd edge) flipCorner := by
  have key : ∀ d, faceNext edge (flipCorner (faceNext (conjEdge flipEnd edge) d)) =
      flipCorner d := by
    rintro ⟨p, j⟩
    have e : flipCorner (faceNext (conjEdge flipEnd edge) (p, j)) = edge (p, 1 - j) :=
      Prod.ext rfl (show -(1 - (edge (p, 1 - j)).2 - 1) = _ by ring)
    rw [e, faceNext, he]
    exact Prod.ext rfl (show 1 - j - 1 = -j by ring)
  have iter : ∀ k d, (faceNext edge)^[k]
      (flipCorner ((faceNext (conjEdge flipEnd edge))^[k] d)) = flipCorner d := by
    intro k d
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply (faceNext edge),
        iterate_succ_apply' (faceNext (conjEdge flipEnd edge)), key, ih]
  have inj : Injective (faceNext edge) := fun a b h => by
    simp only [faceNext, Prod.ext_iff, sub_left_inj] at h
    rw [← he a, ← he b, show edge a = edge b from Prod.ext h.1 h.2]
  refine ⟨fun _ => rfl, fun k d => ⟨fun h => ?_, fun h => ?_⟩, fun f => ⟨fun h d => ?_, fun h d => ?_⟩⟩
  · have := iter k d
    rwa [h.eq] at this
  · exact flipCorner.injective ((inj.iterate k) ((iter k d).trans h.eq.symm))
  · have hsurj : Surjective fun a => flipCorner (faceNext (conjEdge flipEnd edge) a) :=
      fun b => ⟨flipCorner.symm (faceNext edge b), inj ((key _).trans (by simp))⟩
    obtain ⟨a, rfl⟩ := hsurj d
    simp only [key, Equiv.symm_apply_apply, h]
  · have := h (flipCorner (faceNext (conjEdge flipEnd edge) d))
    simpa [key] using this.symm

/-- Turning the numbering by a quarter transports corners. -/
theorem isTransport_turn : IsTransport edge (conjEdge (Equiv.addRight 1) edge) turnCorner := by
  have key : Semiconj turnCorner (faceNext (conjEdge (Equiv.addRight 1) edge)) (faceNext edge) := by
    rintro ⟨p, j⟩
    simp [turnCorner, faceNext, conjEdge, sub_eq_add_neg]
    rfl
  refine ⟨fun _ => rfl, fun k d => ⟨fun h => ?_, fun h => ?_⟩, fun f => ⟨fun h d => ?_, fun h d => ?_⟩⟩
  · exact h.map key
  · exact turnCorner.injective (((key.iterate_right k) d).trans h.eq)
  · have := h (turnCorner.symm d)
    rwa [show turnCorner.symm (faceNext edge d) =
      faceNext (conjEdge (Equiv.addRight 1) edge) (turnCorner.symm d) from
        turnCorner.injective (by rw [Equiv.apply_symm_apply, key, Equiv.apply_symm_apply])]
  · have := h (turnCorner d)
    rwa [Equiv.symm_apply_apply, ← key, Equiv.symm_apply_apply] at this

/-- The alternating sums with the numbering turned over. -/
theorem alternation_flip (f : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    alternation (f ∘ flipCorner) p = alternation f p := by
  have h : -(1 : ZMod 4) = 3 ∧ -(3 : ZMod 4) = 1 ∧ -(2 : ZMod 4) = 2 := by decide
  simp [alternation, flipCorner, h.1, h.2.1, h.2.2]
  ring

/-- The alternating sums with the numbering turned by a quarter. -/
theorem alternation_turn (f : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    alternation (f ∘ turnCorner) p = -alternation f p := by
  have h : (1 : ZMod 4) + -1 = 0 ∧ (3 : ZMod 4) + -1 = 2 ∧ (0 : ZMod 4) + -1 = 3 ∧
      (2 : ZMod 4) + -1 = 1 := by decide
  simp only [alternation, turnCorner, comp_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.coe_addRight, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ring

/-- **The code with the numbering turned over.** -/
theorem isNiceClosedCode_reflect (hN : IsNiceClosedCode edge circ P) :
    IsNiceClosedCode (conjEdge flipEnd edge) (swapCirc circ)
      (P.map flipCorner.symm.toEmbedding) := by
  refine (isTransport_flip hN.dart.edge_edge).isNiceClosedCode hN
    (isDartCode_conjEdge hN.dart flipEnd (by decide) (by decide))
    (fun f p => Or.inl (alternation_flip f p)) fun d => ?_
  obtain ⟨p, j⟩ := d
  refine ⟨(p, 1 - j), ?_, Or.inr ⟨?_, ?_⟩⟩
  · have : ∀ j : ZMod 4, decide (1 - j = 1 ∨ 1 - j = 3) = !decide (j = 1 ∨ j = 3) := by decide
    exact this j
  · exact Prod.ext rfl (show -(1 - j) = j - 1 by ring)
  · exact Prod.ext rfl (show -(1 - j - 1) = j by ring)

/-- **The code with the numbering turned by a quarter.** -/
theorem isNiceClosedCode_rotate (hN : IsNiceClosedCode edge circ P) :
    IsNiceClosedCode (conjEdge (Equiv.addRight 1) edge) (swapCirc circ)
      (P.map turnCorner.symm.toEmbedding) := by
  refine isTransport_turn.isNiceClosedCode hN
    (isDartCode_conjEdge hN.dart (Equiv.addRight 1) (by decide) (by decide))
    (fun f p => Or.inr (alternation_turn f p)) fun d => ?_
  obtain ⟨p, j⟩ := d
  refine ⟨(p, j + 1), ?_, Or.inl ⟨?_, ?_⟩⟩
  · have : ∀ j : ZMod 4, decide (j + 1 = 1 ∨ j + 1 = 3) = !decide (j = 1 ∨ j = 3) := by decide
    exact this j
  · exact Prod.ext rfl (show j + 1 + -1 = j by ring)
  · exact Prod.ext rfl (show j + 1 - 1 + -1 = j - 1 by ring)

/-- The index does not see the order of the generators. -/
theorem index_comm (hc : IsDartCode edge circ) (A : Fin m × ZMod 4 → ℤ) :
    index hc x y A = index hc y x A := by
  simp only [index, DartMap.indexSum]
  ring

variable (hN : IsNiceClosedCode edge circ P) {D A B : Fin m × ZMod 4 → ℤ}

/-- A domain of index one read with the numbering turned over. -/
theorem IsSmallDomain.reflect (hA : IsSmallDomain hN.dart P x y A) :
    IsSmallDomain (isNiceClosedCode_reflect hN).dart (P.map flipCorner.symm.toEmbedding) x y
      (A ∘ flipCorner) := by
  refine ⟨⟨((isTransport_flip hN.dart.edge_edge).face _).2 fun d => by simp [hA.domain.1],
    fun d hd => hA.domain.2.1 _ (by simpa using hd),
    fun p => (alternation_flip A p).trans (hA.domain.2.2 p)⟩, fun d => hA.nonneg _, ?_⟩
  rw [(isTransport_flip hN.dart.edge_edge).index_eq hN.dart]
  exact hA.index_eq

/-- A domain of index one of the code with the numbering turned over, read in the code. -/
theorem IsSmallDomain.of_reflect
    (hA : IsSmallDomain (isNiceClosedCode_reflect hN).dart (P.map flipCorner.symm.toEmbedding) x y A) :
    IsSmallDomain hN.dart P x y (A ∘ flipCorner) := by
  have e : (A ∘ flipCorner) ∘ flipCorner = A :=
    funext fun d => congrArg A (Prod.ext rfl (neg_neg d.2))
  refine ⟨⟨fun d => ?_, fun d hd => hA.domain.2.1 _ (mem_map.2 ⟨d, hd, rfl⟩), fun p => ?_⟩,
    fun d => hA.nonneg _, ?_⟩
  · simpa [flipCorner] using ((isTransport_flip hN.dart.edge_edge).face A).1 hA.domain.1 d
  · rw [← hA.domain.2.2 p]
    exact alternation_flip A p
  · rw [← (isTransport_flip hN.dart.edge_edge).index_eq hN.dart (isNiceClosedCode_reflect hN).dart,
      e]
    exact hA.index_eq

/-- A domain of index one read with the numbering turned by a quarter goes the other way. -/
theorem IsSmallDomain.rotate (hA : IsSmallDomain hN.dart P x y A) :
    IsSmallDomain (isNiceClosedCode_rotate hN).dart (P.map turnCorner.symm.toEmbedding) y x
      (A ∘ turnCorner) := by
  refine ⟨⟨(isTransport_turn.face _).2 fun d => by simp [hA.domain.1],
    fun d hd => hA.domain.2.1 _ (by simpa using hd), fun p => ?_⟩, fun d => hA.nonneg _, ?_⟩
  · refine ((alternation_turn A p).trans (congrArg Neg.neg (hA.domain.2.2 p))).trans ?_
    ring
  · rw [isTransport_turn.index_eq hN.dart, index_comm]
    exact hA.index_eq

/-- A split read with the numbering turned over. -/
theorem IsSplit.reflect (hS : IsSplit hN.dart P x z D y A B) :
    IsSplit (isNiceClosedCode_reflect hN).dart (P.map flipCorner.symm.toEmbedding) x z
      (D ∘ flipCorner) y (A ∘ flipCorner) (B ∘ flipCorner) :=
  ⟨isGenerator_swapCirc.2 hS.generator, hS.first.reflect hN, hS.second.reflect hN,
    funext fun _ => congrFun hS.add_eq _⟩

/-- A split read with the numbering turned by a quarter. -/
theorem IsSplit.rotate (hS : IsSplit hN.dart P x z D y A B) :
    IsSplit (isNiceClosedCode_rotate hN).dart (P.map turnCorner.symm.toEmbedding) z x
      (D ∘ turnCorner) y (B ∘ turnCorner) (A ∘ turnCorner) :=
  ⟨isGenerator_swapCirc.2 hS.generator, hS.second.rotate hN, hS.first.rotate hN,
    funext fun _ => (add_comm _ _).trans (congrFun hS.add_eq _)⟩

/-- A reflex end seen with the numbering turned over. -/
theorem IsReflex.reflect {h : Fin m × ZMod 4} (hR : IsReflex hN.dart D h) :
    IsReflex (isNiceClosedCode_reflect hN).dart (D ∘ flipCorner) (h.1, 2 - h.2) := by
  obtain ⟨p, j⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hR
  simp only [codeMap_rot, add_assoc] at h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = false →
        decide (2 - j = 1 ∨ 2 - j = 3) = false := by decide
    exact this j h1
  all_goals simp only [codeMap_rot, comp_apply, flipCorner, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.refl_apply, Equiv.neg_apply, add_assoc]
  · rwa [show -(2 - j) = j + (1 + 1) by exact (by decide : ∀ j : ZMod 4, -(2 - j) = j + (1 + 1)) j]
  · rwa [show -(2 - j + 1) = j + 1 by exact (by decide : ∀ j : ZMod 4, -(2 - j + 1) = j + 1) j]
  · rwa [show -(2 - j + (1 + 1)) = j by
      exact (by decide : ∀ j : ZMod 4, -(2 - j + (1 + 1)) = j) j]
  · rwa [show -(2 - j + (1 + (1 + 1))) = j + (1 + (1 + 1)) by
      exact (by decide : ∀ j : ZMod 4, -(2 - j + (1 + (1 + 1))) = j + (1 + (1 + 1))) j]

variable (hx : IsGenerator circ x) (hz : IsGenerator circ z)

include hx hz in
/-- **At a reflex end every split has exactly one partner.** -/
theorem IsReflex.exists_pair {h : Fin m × ZMod 4} (hR : IsReflex hN.dart D h)
    (hS : IsSplit hN.dart P x z D y A B) :
    ∃ y' A' B', IsSplit hN.dart P x z D y' A' B' ∧ A' ≠ A ∧
      ∀ y'' A'' B'', IsSplit hN.dart P x z D y'' A'' B'' →
        (y'' = y ∧ A'' = A ∧ B'' = B) ∨ (y'' = y' ∧ A'' = A' ∧ B'' = B') := by
  set M := codeMap hN.dart with hM
  have back : ∀ f : Fin m × ZMod 4 → ℤ, (f ∘ flipCorner) ∘ flipCorner = f := fun f =>
    funext fun d => congrArg f (Prod.ext rfl (neg_neg d.2))
  have hval : ∀ f : Fin m × ZMod 4 → ℤ,
      (f ∘ flipCorner) (h.1, 2 - h.2) = f (M.rot (M.rot h)) := fun f => by
    refine congrArg f (Prod.ext rfl ?_)
    show -(2 - h.2) = h.2 + 1 + 1
    exact (by decide : ∀ j : ZMod 4, -(2 - j) = j + 1 + 1) h.2
  have hR' := hR.reflect hN
  have uniq : ∀ {w C E w' C' E'}, IsSplit hN.dart P x z D w C E →
      IsSplit hN.dart P x z D w' C' E' → C (M.rot (M.rot h)) = 1 → C' (M.rot (M.rot h)) = 1 →
      w' = w ∧ C' = C ∧ E' = E := by
    intro w C E w' C' E' h₁ h₂ e₁ e₂
    obtain ⟨a, b, c⟩ := hR'.unique (isNiceClosedCode_reflect hN) (isGenerator_swapCirc.2 hx)
      (isGenerator_swapCirc.2 hz) (h₁.reflect hN) (h₂.reflect hN) ((hval C).trans e₁)
      ((hval C').trans e₂)
    exact ⟨a, (back C').symm.trans ((congrArg (· ∘ flipCorner) b).trans (back C)),
      (back E').symm.trans ((congrArg (· ∘ flipCorner) c).trans (back E))⟩
  have excl : ∀ {w C E}, IsSplit hN.dart P x z D w C E →
      (C h = 1 ∧ C (M.rot (M.rot h)) = 0) ∨ (C h = 0 ∧ C (M.rot (M.rot h)) = 1) := by
    intro w C E hC
    rcases (hR.cases hN hx hz hC).2.2.2 with t | t
    · exact Or.inl ⟨t.1, t.2.2.1⟩
    · have e := t.2.2.1
      rw [(codeMap hN.dart).rot_four] at e
      exact Or.inr ⟨e, t.1⟩
  rcases excl hS with ⟨a, a'⟩ | ⟨a, a'⟩
  · obtain ⟨y', A', B', hS', b⟩ := hR.exists_partner hN hx hz hS a
    refine ⟨y', A', B', hS', fun e => by rw [e] at b; exact zero_ne_one (a'.symm.trans b), fun y'' A'' B'' hS'' => ?_⟩
    rcases excl hS'' with ⟨c, -⟩ | ⟨-, c⟩
    · exact Or.inl (hR.unique hN hx hz hS hS'' a c)
    · exact Or.inr (uniq hS' hS'' b c)
  · have hNr := isNiceClosedCode_reflect hN
    obtain ⟨y', A', B', hS', b⟩ := hR'.exists_partner hNr (isGenerator_swapCirc.2 hx)
      (isGenerator_swapCirc.2 hz) (hS.reflect hN) ((hval A).trans a')
    have b' : A' (flipCorner h) = 1 := by
      rw [← b]
      refine congrArg A' (Prod.ext rfl ?_)
      show -h.2 = 2 - h.2 + 1 + 1
      exact (by decide : ∀ j : ZMod 4, -j = 2 - j + 1 + 1) h.2
    have hT : IsSplit hN.dart P x z D y' (A' ∘ flipCorner) (B' ∘ flipCorner) :=
      ⟨isGenerator_swapCirc.1 hS'.generator, hS'.first.of_reflect hN, hS'.second.of_reflect hN,
        funext fun d => (congrFun hS'.add_eq (flipCorner d)).trans (congrFun (back D) d)⟩
    refine ⟨y', _, _, hT, fun e => by rw [← e] at a; exact absurd (b'.symm.trans a) one_ne_zero,
      fun y'' A'' B'' hS'' => ?_⟩
    rcases excl hS'' with ⟨c, -⟩ | ⟨-, c⟩
    · exact Or.inr (hR.unique hN hx hz hT hS'' b' c)
    · exact Or.inl (uniq hS hS'' a' c)

end FloerTheory.BorderedUniqueness.CodeSquare

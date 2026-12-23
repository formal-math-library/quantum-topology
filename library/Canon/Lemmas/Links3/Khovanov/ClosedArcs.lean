/-
The arcs of a flat tangle that is closed from above by a matching.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Lemmas.Khovanov.ArcAlgebra.PairingJoin
import Canon.Lemmas.TemperleyLieb.StackLaws

/-!
# The arcs of a flat tangle closed from above

Stacking a crossingless matching, turned upside down, on a resolved tangle diagram joins two bottom
end points exactly when one curve of the resolution closed from above passes through both.

## Main results

* `Published3.Khovanov.stack_flipPartner_eq_iff`
-/

namespace Published3.Khovanov

open KhovanovArc TangleB TemperleyLiebB

/-- The points that are reached from a point along a pairing are the point and its partner. -/
theorem joinRel_nil_iff {W : Type*} {σ : W → W} (h : ∀ w, σ (σ w) = w) (a b : W) :
    JoinRel σ (fun _ _ => False) [] a b ↔ a = b ∨ σ a = b := by
  constructor
  · intro hab
    induction hab with
    | rel a b hab => exact hab.elim Or.inr fun h' => h'.elim False.elim fun h' => by simp at h'
    | refl a => exact Or.inl rfl
    | symm a b _ ih => exact ih.elim (fun e => Or.inl e.symm) fun e => Or.inr (e ▸ h a)
    | trans a b c _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | rfl
      · exact ih₂
      · rcases ih₂ with e | e
        · exact Or.inr e
        · exact Or.inl ((h a).symm.trans e)
  · rintro (rfl | rfl)
    · exact .refl _
    · exact .rel _ _ (Or.inl rfl)

/-- Two outer points of two stacked strips are joined by an arc exactly when they are different and
the arcs of the two strips lead from one to the other. -/
theorem stack_eq_iff {l m p : ℕ} {σ : Fin l ⊕ Fin m → Fin l ⊕ Fin m}
    {τ : Fin m ⊕ Fin p → Fin m ⊕ Fin p} (hσ : IsPairing σ ∅) (hτ : IsPairing τ ∅)
    (x y : Fin l ⊕ Fin p) :
    (stack σ τ).1 x = y ↔ y ≠ x ∧ JoinRel (Sum.map σ τ) (fun _ _ => False)
      ((List.finRange m).map (midPair l m p)) (Sum.map Sum.inl Sum.inr x)
        (Sum.map Sum.inl Sum.inr y) := by
  have hj : Joinable (∅ : Set ((Fin l ⊕ Fin m) ⊕ (Fin m ⊕ Fin p)))
      ((List.finRange m).map (midPair l m p)) :=
    joinable_map_finRange m _ _ (fun j => by simp) (fun i j => by simp [midPair])
      (fun i j e => by simpa [midPair] using e) (fun i j e => by simpa [midPair] using e)
  have hout (z : Fin l ⊕ Fin p) : Sum.map Sum.inl Sum.inr z ∉
      pairPoints ((List.finRange m).map (midPair l m p)) := fun h => by
    obtain ⟨j, h | h⟩ := (mem_pairPoints_map_finRange m _ _).1 h <;> rcases z with z | z <;>
      simp [midPair] at h
  rw [joinRel_iff _ (Sum.map σ τ) 0 ∅ (isPairing_sumMap hσ hτ) hj (fun _ _ h => h.elim) (hout x)
    (hout y)]
  change _ ↔ _ ∧ JoinRel (stackAll σ τ).1 _ _ _ _
  have hinj : Function.Injective (Sum.map (Sum.inl : Fin l → Fin l ⊕ Fin m)
      (Sum.inr : Fin p → Fin m ⊕ Fin p)) :=
    Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inr_injective⟩
  rw [joinRel_nil_iff (isPairing_stackAll hσ hτ).1, stackAll_outer hσ hτ, hinj.eq_iff, hinj.eq_iff]
  have hne : (stack σ τ).1 x ≠ x := fun h => ((isPairing_stack hσ hτ).2 x).1 h
  constructor
  · rintro rfl
    exact ⟨hne, Or.inr rfl⟩
  · exact fun h => h.2.resolve_left fun e => h.1 e.symm

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) (e : Matching m)

/-- A step along an arc of the matching `e` at the top end points. -/
def TopStep (a b : D.Dart) : Prop :=
  ∃ j, a = Sum.inr (Sum.inr j) ∧ b = Sum.inr (Sum.inr (e.partner j))

/-- The circles of a resolution closed from above, in terms of the pairs of ends that the resolution
joins at the crossings. -/
theorem circleSetoid_iff_joinRel (a b : D.Dart) :
    circleSetoid D (Sum.map (D.smooth s) (Sum.map id e.partner)) (Sum.inl a) (Sum.inl b) ↔
      JoinRel D.edge (TopStep D e) (D.joins s) a b := by
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  constructor
  · intro h
    have key : ∀ p q, circleSetoid D (Sum.map (D.smooth s) (Sum.map id e.partner)) p q →
        p = q ∨ ∃ a b, p = Sum.inl a ∧ q = Sum.inl b ∧
          JoinRel D.edge (TopStep D e) (D.joins s) a b := fun p q h => by
      induction h with
      | rel p q h =>
        rcases p with a | l <;> rcases q with b | l' <;> try exact h.elim
        refine Or.inr ⟨a, b, rfl, rfl, ?_⟩
        rcases h with rfl | rfl
        · exact .rel _ _ (Or.inl rfl)
        · rcases a with ⟨c, i⟩ | i | j
          · have hmem (i' : ZMod 4) (h : i' = 0 ∨ i' = 2) : JoinRel D.edge (TopStep D e) (D.joins s)
                (Sum.inl (c, i')) (Sum.inl (D.smooth s (c, i'))) := by
              refine .rel _ _ (Or.inr (Or.inr (List.mem_flatMap.2 ⟨c, List.mem_finRange c, ?_⟩)))
              rcases h with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self
            have hinv (i' : ZMod 4) (h : D.smooth s (c, i') = (c, i)) (h' : i' = 0 ∨ i' = 2) :
                JoinRel D.edge (TopStep D e) (D.joins s) (Sum.inl (c, i))
                  (Sum.inl (D.smooth s (c, i))) := by
              have h2 : D.smooth s (c, i) = (c, i') :=
                h ▸ D.toRaw.smooth_involutive s (c, i')
              have := hmem i' h'
              rw [h] at this
              exact h2 ▸ this.symm
            rcases hi i with rfl | rfl | rfl | rfl
            · exact hmem 0 (Or.inl rfl)
            · exact (D.toRaw.smooth_zero_two s c).elim (fun h => hinv 0 h.1 (Or.inl rfl))
                fun h => hinv 2 h.2 (Or.inr rfl)
            · exact hmem 2 (Or.inr rfl)
            · exact (D.toRaw.smooth_zero_two s c).elim (fun h => hinv 2 h.2 (Or.inr rfl))
                fun h => hinv 0 h.1 (Or.inl rfl)
          · exact .refl _
          · exact .rel _ _ (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
      | refl p => exact Or.inl rfl
      | symm p q _ ih =>
        rcases ih with rfl | ⟨a, b, rfl, rfl, h⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b, a, rfl, rfl, h.symm⟩
      | trans p q r _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | ⟨a, b, rfl, rfl, h⟩
        · exact ih₂
        · rcases ih₂ with rfl | ⟨b', c, hb, rfl, h'⟩
          · exact Or.inr ⟨a, b, rfl, rfl, h⟩
          · cases hb
            exact Or.inr ⟨a, c, rfl, rfl, h.trans _ _ _ h'⟩
    rcases key _ _ h with h | ⟨a, b, ha, hb, h⟩
    · cases h
      exact .refl _
    · cases ha
      cases hb
      exact h
  · intro h
    induction h with
    | rel a b h =>
      refine .rel _ _ ?_
      rcases h with rfl | ⟨j, rfl, rfl⟩ | h
      · exact Or.inl rfl
      · exact Or.inr rfl
      · obtain ⟨c, -, h⟩ := List.mem_flatMap.1 h
        rcases List.mem_cons.1 h with h | h
        · cases h
          exact Or.inr rfl
        · cases List.mem_singleton.1 h
          exact Or.inr rfl
    | refl a => exact .refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- Put the matching `e`, turned upside down, on top of a resolution.  Two bottom end points are
joined by an arc then exactly when they are different and lie on one circle of the resolution closed
from above by `e`. -/
theorem stack_flipPartner_eq_iff (i j : Fin (2 * n)) :
    (stack (D.partner s) (flipPartner e.1)).1 (Sum.inl i) = Sum.inl j ↔ j ≠ i ∧
      circleSetoid D (Sum.map (D.smooth s) (Sum.map id e.partner)) (Sum.inl (Sum.inr (Sum.inl i)))
        (Sum.inl (Sum.inr (Sum.inl j))) := by
  have hσ : IsPairing (D.partner s) ∅ :=
    ⟨D.partner_partner s, fun p => ⟨fun h => (D.partner_ne s p h).elim, fun h => h.elim⟩⟩
  have hτ : IsPairing (flipPartner e.1) ∅ :=
    isPairing_flipPartner ⟨e.2.1, fun p => ⟨fun h => (e.2.2.1 p h).elim, fun h => h.elim⟩⟩
  have hout (p : Fin (2 * n) ⊕ Fin (2 * m)) : (Sum.inr p : D.Dart) ∉ pairPoints (D.joins s) :=
    fun h => by
      obtain ⟨x, hx⟩ := (Set.ext_iff.1 (D.toRaw.pairPoints_joins s) _).1 h
      cases hx
  have hR (a b : D.Dart) (h : TopStep D e a b) :
      a ∉ pairPoints (D.joins s) ∧ b ∉ pairPoints (D.joins s) := by
    obtain ⟨j, rfl, rfl⟩ := h
    exact ⟨hout _, hout _⟩
  have hflip (j : Fin (2 * m)) :
      flipPartner e.1 (Sum.inl j : Fin (2 * m) ⊕ Fin 0) = Sum.inl (e.partner j) :=
    congrArg Sum.swap (e.apply_inr j)
  rw [stack_eq_iff hσ hτ, circleSetoid_iff_joinRel, joinRel_iff (D.joins s) D.edge D.loops ∅
    ⟨D.edge_edge, fun w => ⟨fun h => (D.edge_ne w h).elim, fun h => h.elim⟩⟩
    (D.toRaw.joinable_joins s) hR (hout _) (hout _), ne_eq, Sum.inl.injEq]
  refine and_congr_right fun _ => ?_
  change _ ↔ JoinRel (D.resolve s).1 _ _ _ _
  constructor
  · intro h
    let φ : (Fin (2 * n) ⊕ Fin (2 * m)) ⊕ (Fin (2 * m) ⊕ Fin 0) → D.Dart :=
      Sum.elim Sum.inr (Sum.elim (fun j => Sum.inr (Sum.inr j)) fun k => k.elim0)
    have key : ∀ u v, JoinRel (Sum.map (D.partner s) (flipPartner e.1)) (fun _ _ => False)
        ((List.finRange (2 * m)).map (midPair (2 * n) (2 * m) 0)) u v →
        JoinRel (D.resolve s).1 (TopStep D e) [] (φ u) (φ v) := fun u v h => by
      induction h with
      | rel u v h =>
        rcases h with rfl | h | h
        · rcases u with p | j | k
          · exact .rel _ _ (Or.inl (D.toRaw.resolve_inr s p))
          · rw [Sum.map_inr, hflip]
            exact .rel _ _ (Or.inr (Or.inl ⟨j, rfl, rfl⟩))
          · exact k.elim0
        · exact h.elim
        · obtain ⟨j, -, h⟩ := List.mem_map.1 h
          cases h
          exact .refl _
      | refl u => exact .refl _
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    exact key _ _ h
  · intro h
    let ψ : D.Dart → (Fin (2 * n) ⊕ Fin (2 * m)) ⊕ (Fin (2 * m) ⊕ Fin 0) :=
      Sum.elim (fun _ => Sum.inl (Sum.inl i)) Sum.inl
    have key : ∀ a b, JoinRel (D.resolve s).1 (TopStep D e) [] a b →
        JoinRel (Sum.map (D.partner s) (flipPartner e.1)) (fun _ _ => False)
          ((List.finRange (2 * m)).map (midPair (2 * n) (2 * m) 0)) (ψ a) (ψ b) := fun a b h => by
      have hmid (j : Fin (2 * m)) : JoinRel (Sum.map (D.partner s) (flipPartner e.1))
          (fun _ _ => False) ((List.finRange (2 * m)).map (midPair (2 * n) (2 * m) 0))
          (Sum.inl (Sum.inr j)) (Sum.inr (Sum.inl j)) :=
        .rel _ _ (Or.inr (Or.inr (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)))
      induction h with
      | rel a b h =>
        rcases h with rfl | ⟨j, rfl, rfl⟩ | h
        · rcases a with x | p
          · rw [show (D.resolve s).1 (Sum.inl x) = Sum.inl x from D.toRaw.resolve_inl s x]
            exact .refl _
          · rw [show (D.resolve s).1 (Sum.inr p) = Sum.inr (D.partner s p) from
              D.toRaw.resolve_inr s p]
            exact .rel _ _ (Or.inl rfl)
        · exact ((hmid j).trans _ _ _ (.rel _ _ (Or.inl (congrArg Sum.inr (hflip j))))).trans _ _ _
            (hmid _).symm
        · exact absurd h List.not_mem_nil
      | refl a => exact .refl _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
    exact key _ _ h

end Published3.Khovanov

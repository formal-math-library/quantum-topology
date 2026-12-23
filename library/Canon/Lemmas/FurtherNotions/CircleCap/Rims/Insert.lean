/-
A new rim at a corner of a ribbon graph.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Apart

/-!
# A new rim

A new slot at a corner of a ribbon graph, enclosed by an edge, is a rim.  The other rims stay.

## Main definitions

* `FurtherNotions.CircleCap.IsInsertion`: a new slot enclosed by an edge.

## Main results

* `FurtherNotions.CircleCap.IsInsertion.isRims_iff`: the rims of a ribbon graph with a new one.
* `FurtherNotions.CircleCap.hasRims_insert_iff`: the rims of a surface with a new one.
* `FurtherNotions.CircleCap.hasApartRims_insert_iff`: the rims apart from the new one.
-/

universe u

namespace FurtherNotions.CircleCap

open Equiv Perm MulAction
open scoped Pointwise

section Ribbon

variable {σ τ σ' τ' : Perm ℕ} {A : Set ℕ} {v y z : ℕ}

/-- The next slots without an edge between `y` and `z` that encloses the slot `v`. -/
theorem takeOut_takeOut_takeOut (hy : σ y = v) (hv : σ v = z) (hyv : y ≠ v)
    (hvz : v ≠ z) :
    takeOut y (takeOut v (takeOut z (σ * swap y z))) = takeOut y (takeOut v (takeOut z σ)) := by
  have h₂ : σ z ≠ z := fun h => hvz (σ.injective (hv.trans h.symm))
  have e₁ : takeOut z (σ * swap y z) = swap z v * σ * swap y z := by
    rw [takeOut, Perm.mul_apply, swap_apply_right, hy, mul_assoc]
  have e₂ : swap z v * swap v (σ z) = swap v (σ z) * swap z (σ z) := by
    rw [mul_swap_eq_swap_mul (swap v (σ z)), swap_apply_of_ne_of_ne hvz.symm h₂.symm,
      swap_apply_right]
  refine congrArg _ ?_
  rw [e₁, takeOut, takeOut, takeOut, Perm.mul_apply, swap_apply_of_ne_of_ne hyv.symm hvz,
    Perm.mul_apply, Perm.mul_apply, hv, swap_apply_left, swap_apply_left, swap_self, ← Perm.one_def,
    one_mul, mul_assoc, mul_swap_eq_swap_mul, hy, ← mul_assoc, e₂, mul_assoc]

/-- The ribbon graph `σ'`, `τ'` is `σ`, `τ` without the slot `v` and the edge between `y` and `z`
that encloses it. -/
structure IsInsertion (σ τ σ' τ' : Perm ℕ) (v y z : ℕ) : Prop where
  next_left : σ y = v
  next_slot : σ v = z
  next_right : σ z ≠ y
  left_ne : y ≠ v
  right_ne : y ≠ z
  ne_right : v ≠ z
  opposite_left : τ y = z
  opposite_right : τ z = y
  opposite_slot : τ v = v
  next_eq : σ' = takeOut y (takeOut v (takeOut z σ))
  opposite_eq : τ' = swap y z * τ

namespace IsInsertion

variable (h : IsInsertion σ τ σ' τ' v y z)

include h

/-- The opposite of the slot is fixed. -/
theorem opposite_apply : τ' y = y ∧ τ' v = v ∧ τ' z = z := by
  simp [h.opposite_eq, h.opposite_left, h.opposite_right, h.opposite_slot,
    swap_apply_of_ne_of_ne h.left_ne.symm h.ne_right]

/-- **The boundary circles** of the other slots do not change. -/
theorem mem_rim_iff {s x : ℕ} (hs : s ≠ y ∧ s ≠ v ∧ s ≠ z) (hx : x ≠ y ∧ x ≠ v ∧ x ≠ z) :
    x ∈ rim σ' τ' s ↔ x ∈ rim σ τ s := by
  obtain ⟨h₁, h₂, h₃⟩ := h.opposite_apply
  have hg : σ' * τ' = takeOut y (takeOut v (takeOut z (σ * τ))) := by
    rw [h.next_eq, ← takeOut_takeOut_takeOut h.next_left h.next_slot h.left_ne h.ne_right,
      ← takeOut_mul h₁, ← takeOut_mul h₂, ← takeOut_mul h₃, h.opposite_eq]
    simp [mul_assoc]
  rw [rim, hg]
  exact (sameCycle_takeOut hs.1 hx.1).trans ((sameCycle_takeOut hs.2.1 hx.2.1).trans
    (sameCycle_takeOut hs.2.2 hx.2.2))

/-- **The new boundary circle.** -/
theorem mem_rim_slot_iff {x : ℕ} : x ∈ rim σ τ v ↔ x = v ∨ x = z := by
  have hv₀ : σ * τ ∈ stabilizer (Perm ℕ) ({v, z} : Set ℕ) :=
    (mem_stabilizer_set_iff_smul_set_subset (Set.toFinite _)).2 (by
      rintro _ ⟨x, rfl | rfl, rfl⟩
      · simp [Perm.smul_def, h.opposite_slot, h.next_slot]
      · simp [Perm.smul_def, h.opposite_right, h.next_left])
  refine ⟨fun h => (mem_iff_of_sameCycle hv₀ h).1 (.inl rfl), ?_⟩
  rintro (rfl | rfl)
  · exact self_mem_rim
  · exact ⟨1, by simp [h.opposite_slot, h.next_slot]⟩

/-- **The rims with the new one.** -/
theorem isRims_iff (hA : ∀ s ∈ A, τ s = s) (hvA : v ∉ A) :
    IsRims σ τ (insert v A) ↔ IsRims σ' τ' A := by
  have h₀ := h
  obtain ⟨hy, hv, hzy, hyv, hyz, hvz, hy', hz', hv', hσ', hτ'⟩ := h
  obtain ⟨hτy, hτv, hτz⟩ := h₀.opposite_apply
  have hrv {x : ℕ} := h₀.mem_rim_slot_iff (x := x)
  subst hσ' hτ'
  set σ' := takeOut y (takeOut v (takeOut z σ))
  set τ' := swap y z * τ
  have hσy : σ' y = y := takeOut_self
  have hσv : σ' v = v := takeOut_eq_self takeOut_self
  have hσz : σ' z = z := takeOut_eq_self (takeOut_eq_self takeOut_self)
  let off : Set ℕ := {x | x ≠ y ∧ x ≠ v ∧ x ≠ z}
  have hoff {x : ℕ} (h : x ∉ off) : x = y ∨ x = v ∨ x = z := by
    simp only [off, Set.mem_ofPred_eq] at h
    tauto
  have hfix {x : ℕ} (h : x ∉ off) : σ' x = x ∧ τ' x = x := by
    rcases hoff h with rfl | rfl | rfl
    exacts [⟨hσy, hτy⟩, ⟨hσv, hτv⟩, ⟨hσz, hτz⟩]
  have hAoff {s : ℕ} (hs : s ∈ A) : s ∈ off :=
    ⟨fun e => hyz (hy' ▸ e ▸ (hA s hs).symm), fun e => hvA (e ▸ hs),
      fun e => hyz (hz' ▸ e ▸ hA s hs)⟩
  have hrim {s x : ℕ} (hs : s ∈ A) (hx : x ∈ off) : x ∈ rim σ' τ' s ↔ x ∈ rim σ τ s :=
    h₀.mem_rim_iff (hAoff hs) hx
  have hτx {x : ℕ} (hx : x ∈ off) : τ' x = τ x :=
    swap_apply_of_ne_of_ne (fun e => hx.2.2 (τ.injective (e.trans hz'.symm)))
      fun e => hx.1 (τ.injective (e.trans hy'.symm))
  have hmem {f : Perm ℕ} (hf : ∀ x ∉ off, f x = x) (x : ℕ) : f x ∈ off ↔ x ∈ off :=
    ⟨fun h => by_contra fun h' => h' (hf x h' ▸ h), fun h => by_contra fun h' =>
      h' (by rwa [f.injective (hf _ h')])⟩
  have hcz : σ z ∈ off := ⟨hzy, fun h => hyz (σ.injective (hy.trans h.symm)),
    fun h => hvz (σ.injective (hv.trans h.symm))⟩
  constructor
  · refine fun H => .mk' (fun s hs x hx h => ?_) fun S hS h h' => ?_
    · by_cases hx' : x ∈ off
      · exact H.eq_of_opposite s (.inr hs) x ((hrim hs hx').1 hx) ((hτx hx').symm.trans h)
      · refine (SameCycle.eq_of_right hx ?_).symm
        rw [Function.IsFixedPt, Perm.mul_apply, (hfix hx').2, (hfix hx').1]
    · by_contra! hall
      have hS' : S ⊆ off := fun x hx => by
        by_contra hx'
        obtain ⟨s, hs, h⟩ := hall x hx
        refine hx' ((SameCycle.eq_of_right h ?_) ▸ hAoff hs)
        rw [Function.IsFixedPt, Perm.mul_apply, (hfix hx').2, (hfix hx').1]
      let T : Set ℕ := {x | ∃ y ∈ S, σ.SameCycle x y}
      have hT {x : ℕ} (hx : x ∈ off) (h₁ : x ∈ T) : x ∈ S := by
        obtain ⟨y, hy, hxy⟩ := h₁
        refine (mem_iff_of_sameCycle h ?_).2 hy
        rwa [sameCycle_takeOut hx.1 (hS' hy).1, sameCycle_takeOut hx.2.1 (hS' hy).2.1,
          sameCycle_takeOut hx.2.2 (hS' hy).2.2]
      have hT₁ : σ ∈ stabilizer (Perm ℕ) T := mem_stabilizer_set.2 fun x => by
        simp [T, Perm.smul_def, sameCycle_apply_left]
      have hyT : y ∈ T ↔ z ∈ T := by
        rw [← hv, ← hy]
        exact (mem_stabilizer_set.1 hT₁ _).symm.trans (mem_stabilizer_set.1 hT₁ _).symm
      have hT₂ : τ ∈ stabilizer (Perm ℕ) T := mem_stabilizer_set.2 fun x => by
        rw [Perm.smul_def]
        by_cases hx : x ∈ off
        · have e := mem_stabilizer_set.1 h' x
          rw [Perm.smul_def, hτx hx] at e
          have hx' : τ x ∈ off := hτx hx ▸ (hmem (fun x hx => (hfix hx).2) x).2 hx
          exact ⟨fun h => ⟨x, e.1 (hT hx' h), .refl _ _⟩, fun h => ⟨τ x, e.2 (hT hx h), .refl _ _⟩⟩
        · rcases hoff hx with rfl | rfl | rfl
          · rw [hy', hyT]
          · rw [hv']
          · rw [hz', hyT]
      obtain ⟨x, hx, hx'⟩ := H.exists_notMem (S := T) (hS.imp fun x hx => ⟨x, hx, .refl _ _⟩)
        hT₁ hT₂
      have key {x : ℕ} (hx : x ∈ T) (hx' : x ∈ off) : ∃ s ∈ A, x ∈ rim σ τ s := by
        obtain ⟨s, hs, h⟩ := hall x (hT hx' hx)
        exact ⟨s, hs, (hrim hs hx').1 h⟩
      by_cases hx₀ : x ∈ off
      · obtain ⟨s, hs, h⟩ := key hx hx₀
        exact hx' s (.inr hs) h
      rcases hoff hx₀ with rfl | rfl | rfl
      · obtain ⟨s, hs, h⟩ := key ((mem_stabilizer_set.1 hT₁ _).2 (hyT.1 hx)) hcz
        refine hx' s (.inr hs) (next_mem_rim_iff.1 ?_)
        rwa [hy']
      · exact hx' _ (.inl rfl) self_mem_rim
      · exact hx' _ (.inl rfl) (hrv.2 (.inr rfl))
  · refine fun H => .mk' (fun s hs x hx h => ?_) fun S hS h h' => ?_
    · have hxy : x ≠ y := fun e => hyz (by rw [← e, ← h, e, hy'])
      have hxz : x ≠ z := fun e => hyz (by rw [← e, ← h, e, hz'])
      rcases hs with rfl | hs
      · exact (hrv.1 hx).resolve_right hxz
      · have hxv : x ≠ v := fun e => by
          have := hrv.1 (SameCycle.symm (e ▸ hx))
          exact this.elim (hAoff hs).2.1 (hAoff hs).2.2
        exact H.eq_of_opposite s hs x ((hrim hs ⟨hxy, hxv, hxz⟩).2 hx)
          ((hτx ⟨hxy, hxv, hxz⟩).trans h)
    · have key {f : Perm ℕ} (hf : f ∈ stabilizer (Perm ℕ) S) (hf' : ∀ x ∉ off, f x = x) :
          f ∈ stabilizer (Perm ℕ) (S ∩ off) :=
        mem_stabilizer_set.2 fun x => and_congr (mem_stabilizer_set.1 hf x) (hmem hf' x)
      have hS' : (S ∩ off).Nonempty := by
        obtain ⟨x, hx⟩ := hS
        by_cases hx' : x ∈ off
        · exact ⟨x, hx, hx'⟩
        have hz : z ∈ S := by
          rcases hoff hx' with rfl | rfl | rfl
          · exact hy' ▸ (mem_stabilizer_set.1 h' x).2 hx
          · exact hv ▸ (mem_stabilizer_set.1 h x).2 hx
          · exact hx
        exact ⟨σ z, (mem_stabilizer_set.1 h z).2 hz, hcz⟩
      have hw : swap y z ∈ stabilizer (Perm ℕ) S :=
        swap_mem_stabilizer.2 (hy' ▸ (mem_stabilizer_set.1 h' y).symm)
      obtain ⟨x, hx, hx'⟩ := H.exists_notMem hS'
        (key (takeOut_mem_stabilizer (takeOut_mem_stabilizer (takeOut_mem_stabilizer h)))
          fun x hx => (hfix hx).1) (key (mul_mem hw h') fun x hx => (hfix hx).2)
      refine ⟨x, hx.1, ?_⟩
      rintro s (rfl | hs) h
      · exact (hrv.1 h).elim hx.2.2.1 hx.2.2.2
      · exact hx' s hs ((hrim hs hx.2).2 h)

/-- The slots that are not new. -/
theorem ne_of_opposite {s : ℕ} (hs : τ s = s) (hsv : s ≠ v) : s ≠ y ∧ s ≠ v ∧ s ≠ z :=
  ⟨fun e => h.right_ne (by rw [← h.opposite_left, ← e, hs]), hsv,
    fun e => h.right_ne (by rw [← h.opposite_right, ← e, hs])⟩

/-- **The other rims are apart from the new one** if and only if they do not touch the disc. -/
theorem isApart_iff (hA : ∀ s ∈ A, τ s = s) (hvA : v ∉ A) {w : ℕ} (hw : σ.SameCycle v w)
    (hw' : w ≠ y ∧ w ≠ v ∧ w ≠ z) :
    IsApart σ τ A v ↔ ∀ a, σ'.SameCycle w a → ∀ s ∈ A, a ∉ rim σ' τ' s := by
  have hAoff {s : ℕ} (hs : s ∈ A) := h.ne_of_opposite (hA s hs) fun e => hvA (e ▸ hs)
  have hcyc {a b : ℕ} (ha : a ≠ y ∧ a ≠ v ∧ a ≠ z) (hb : b ≠ y ∧ b ≠ v ∧ b ≠ z) :
      σ'.SameCycle a b ↔ σ.SameCycle a b := by
    rw [h.next_eq, sameCycle_takeOut ha.1 hb.1, sameCycle_takeOut ha.2.1 hb.2.1,
      sameCycle_takeOut ha.2.2 hb.2.2]
  constructor
  · intro H a ha s hs hs'
    have ha' : a ≠ y ∧ a ≠ v ∧ a ≠ z := by
      by_contra hn
      have hfix : σ' a = a := by
        obtain rfl | rfl | rfl : a = y ∨ a = v ∨ a = z := by tauto
        · exact h.next_eq ▸ takeOut_self
        · exact h.next_eq ▸ takeOut_eq_self takeOut_self
        · exact h.next_eq ▸ takeOut_eq_self (takeOut_eq_self takeOut_self)
      exact hn (SameCycle.eq_of_right ha hfix ▸ hw')
    exact H v self_mem_rim a (hw.trans ((hcyc hw' ha').1 ha)) s hs
      ((h.mem_rim_iff (hAoff hs) ha').1 hs')
  · intro H x hx a ha s hs hs'
    have hva : σ.SameCycle v a := by
      rcases h.mem_rim_slot_iff.1 hx with rfl | rfl
      · exact ha
      · exact SameCycle.trans ⟨1, by simp [h.next_slot]⟩ ha
    have key {a : ℕ} (ha : a ≠ y ∧ a ≠ v ∧ a ≠ z) (hva : σ.SameCycle v a)
        (hs' : a ∈ rim σ τ s) : False :=
      H a ((hcyc hw' ha).2 (hw.symm.trans hva)) s hs ((h.mem_rim_iff (hAoff hs) ha).2 hs')
    by_cases ha' : a ≠ y ∧ a ≠ v ∧ a ≠ z
    · exact key ha' hva hs'
    by_cases hay : a = y
    · subst hay
      refine key (a := σ z) ⟨h.next_right, fun e => h.right_ne (σ.injective
        (h.next_left.trans e.symm)), fun e => h.ne_right (σ.injective
          (h.next_slot.trans e.symm))⟩ ?_ ?_
      · exact SameCycle.trans ⟨2, by simp [h.next_slot, zpow_ofNat, pow_two]⟩ (.refl _ _)
      · rw [← h.opposite_left]
        exact next_mem_rim_iff.2 hs'
    · have hav : a ∈ rim σ τ v := h.mem_rim_slot_iff.2 (by tauto)
      have := h.mem_rim_slot_iff.1 (hav.trans (SameCycle.symm hs'))
      exact this.elim (hAoff hs).2.1 (hAoff hs).2.2

end IsInsertion

end Ribbon

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList List

/-- The next slots at a corner with three new slots. -/
theorem formPerm_corner {M : List ℕ} {v y z : ℕ} (hn : (z :: (M ++ [y, v])).Nodup) (hM : M ≠ []) :
    formPerm (z :: (M ++ [y, v])) y = v ∧ formPerm (z :: (M ++ [y, v])) v = z ∧
      formPerm (z :: (M ++ [y, v])) z ≠ y ∧
      takeOut y (takeOut v (takeOut z (formPerm (z :: (M ++ [y, v]))))) = formPerm M := by
  have r₁ : z :: (M ++ [y, v]) ~r y :: v :: z :: M := isRotated_append (l := z :: M) (l' := [y, v])
  have r₂ : z :: (M ++ [y, v]) ~r v :: z :: (M ++ [y]) := by
    simpa using isRotated_append (l := z :: (M ++ [y])) (l' := [v])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [formPerm_eq_of_isRotated hn r₁, formPerm_apply_head _ _ _ (r₁.nodup_iff.1 hn)]
  · rw [formPerm_eq_of_isRotated hn r₂, formPerm_apply_head _ _ _ (r₂.nodup_iff.1 hn)]
  · obtain ⟨m, M, rfl⟩ := exists_cons_of_ne_nil hM
    rw [cons_append] at hn ⊢
    rw [formPerm_apply_head _ _ _ hn]
    rintro rfl
    simp at hn
  · have r₃ : M ++ [y, v] ~r v :: (M ++ [y]) := by
      simpa using isRotated_append (l := M ++ [y]) (l' := [v])
    have r₄ : M ++ [y] ~r y :: M := isRotated_append (l := M) (l' := [y])
    have hn₃ := r₃.nodup_iff.1 hn.of_cons
    have hn₄ := r₄.nodup_iff.1 hn₃.of_cons
    rw [takeOut_formPerm hn, formPerm_eq_of_isRotated hn.of_cons r₃, takeOut_formPerm hn₃,
      formPerm_eq_of_isRotated hn₃.of_cons r₄, takeOut_formPerm hn₄]

variable {L : Type u} {α β α' β' : OpenClosedBoundary L} {R : CellList α β} {R' : CellList α' β'}
  {J : Set (Fin β.numOpen)} {J' : Set (Fin β'.numOpen)} {o : Fin β'.numOpen}
  {P B Q : List ℕ} {v w x y x' y' : ℕ}
  {c : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
  {D₁ D₂ : List (ℕ × Option L)}
  (hl : CellList.IsNodal (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R'))
  (h₁ : D₁.map Prod.fst = v :: x :: B ++ [y]) (h₂ : D₂.map Prod.fst = w :: P ++ x' :: y' :: Q)
  (hc : c.word.map Prod.fst = w :: P ++ B ++ Q) (hc' : c.ends = []) (hn : R'.next = R.next)
  (ho : R'.opposite = R.opposite)

include hl h₁ h₂ hc hc' hn ho

/-- **A part of a component that two edges cut off**, with a new outgoing boundary between the
edges. -/
theorem exists_isInsertion : ∃ l : CellList α' β',
    IsContraction (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R') l x x' ∧
      IsInsertion l.next l.opposite (CellList.next (c :: R)) (CellList.opposite (c :: R))
        v y y' := by
  set M := Q ++ w :: P ++ B with hM
  set W := y' :: (M ++ [y, v]) with hW
  have hs := hl.nodup_slots
  have he := hl.nodup_ends
  simp only [map_cons, ends, flatten_cons, nil_append, cons_append, nodup_cons, mem_cons,
    not_or] at he
  obtain ⟨-, -, ⟨hyz, hyv, hyR⟩, ⟨hzv, hzR⟩, hvR, hR⟩ := he
  have hp : (x :: x' :: (W ++ R'.slots)).Perm
      (CellList.slots (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R')) := by
    simp only [slots, flatMap_cons, word, map_append, h₁, h₂, W, M]
    refine perm_iff_count.2 fun a => ?_
    simp only [count_cons, count_append, count_nil, map_nil]
    omega
  have hWn : (W ++ R'.slots).Nodup := (hp.nodup_iff.2 hs).of_cons.of_cons
  have hρ {a : ℕ} (ha : a ∈ W) : R'.next a = a :=
    next_apply_of_notMem fun h => (nodup_append.1 hWn).2.2 a ha a h rfl
  refine ⟨disc (W.map (·, none)) :: edge y y' :: openOut o v :: R',
    isContraction_merge (U := B ++ [y, v]) (V := y' :: Q ++ w :: P) hl ?_ ?_ ?_ rfl rfl rfl, ?_⟩
  · exact (h₁ ▸ by simpa using isRotated_append (l := [v, x]) (l' := B ++ [y]))
  · exact (h₂ ▸ by simpa using isRotated_append (l := w :: P ++ [x']) (l' := y' :: Q))
  · simp [word, W, M, Function.comp_def, IsRotated.refl]
  have e₁ : CellList.next (disc (W.map (·, none)) :: edge y y' :: openOut o v :: R') =
      formPerm W * R'.next := by
    simp [CellList.next, nextSlot, word, Function.comp_def]
  have e₂ : CellList.opposite (disc (W.map (·, none)) :: edge y y' :: openOut o v :: R') =
      Equiv.swap y y' * R'.opposite := by
    simp [CellList.opposite, oppositeEnd, CellItem.flip]
  have e₅ : CellList.next (c :: R) = formPerm (w :: P ++ B ++ Q) * R.next := by
    simp [CellList.next, nextSlot, hc]
  have e₆ : CellList.opposite (c :: R) = R.opposite := by
    simp [CellList.opposite, oppositeEnd, flip_eq_formPerm, hc']
  have hW' := (nodup_append.1 hWn).1
  have hyW : y ∈ W := by simp [W]
  have hvW : v ∈ W := by simp [W]
  have hzW : y' ∈ W := by simp [W]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := formPerm_corner hW' (by simp [M])
  have key {a : ℕ} (ha : a ∈ W) : (formPerm W * R'.next) a = formPerm W a := by
    rw [Perm.mul_apply, hρ ha]
  rw [e₁, e₂, e₅, e₆]
  refine ⟨(key hyW).trans h₁, (key hvW).trans h₂, key hzW ▸ h₃, hyv, hyz, Ne.symm hzv, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [Perm.mul_apply, opposite_eq, prod_formPerm_apply_of_notMem hyR, swap_apply_left]
  · rw [Perm.mul_apply, opposite_eq, prod_formPerm_apply_of_notMem hzR, swap_apply_right]
  · rw [Perm.mul_apply, opposite_eq, prod_formPerm_apply_of_notMem hvR,
      swap_apply_of_ne_of_ne (Ne.symm hyv) (Ne.symm hzv)]
  · rw [takeOut_mul (hρ hzW), takeOut_mul (hρ hvW), takeOut_mul (hρ hyW), h₄, hn]
    refine congrArg (· * _) (formPerm_eq_of_isRotated ?_ ?_)
    · exact ((isRotated_append (l := Q) (l' := w :: P ++ B)).nodup_iff.1 (by
        simpa [M] using hW'.of_cons.sublist (sublist_append_left M [y, v])))
    · simpa [M] using (isRotated_append (l := Q) (l' := w :: P ++ B)).symm
  · rw [← mul_assoc, swap_mul_self, one_mul, ho]

omit h₁ h₂ hc hn ho in
/-- The outgoing boundaries beside the new one. -/
theorem outSlots_insert (hJ : outSlots R' J' = outSlots R J) {l : CellList α' β'}
    (h : IsContraction (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R') l x x') :
    outSlots l (insert o J') = insert v (outSlots (c :: R) J) ∧ v ∉ outSlots (c :: R) J ∧
      (∀ s ∈ outSlots (c :: R) J, l.opposite s = s) ∧
        (o ∉ J' → outSlots l J' = outSlots (c :: R) J) := by
  have e : outSlots (c :: R) J = outSlots R' J' := by
    have h (o s) : openOut o s ≠ c := fun h => by simp [← h, ends] at hc'
    rw [hJ]
    simp [outSlots, h]
  rw [e]
  refine ⟨?_, ?_, ?_, fun hoJ => ?_⟩
  · ext s
    simp only [outSlots, Set.mem_ofPred_eq, Set.mem_insert_iff, h.openOut_mem_iff]
    constructor
    · rintro ⟨o', rfl | ho', hs⟩
      · exact .inl (hl.openOut_inj hs (by simp))
      · simp only [mem_cons, reduceCtorEq, false_or, openOut.injEq] at hs
        exact hs.imp And.right fun hs => ⟨o', ho', hs⟩
    · rintro (rfl | ⟨o', ho', hs⟩)
      · exact ⟨o, .inl rfl, by simp⟩
      · exact ⟨o', .inr ho', by simp [hs]⟩
  · rintro ⟨o', -, hs⟩
    have hn := hl.nodup_ends
    obtain ⟨A, B, rfl⟩ := append_of_mem hs
    simp [ends] at hn
  · rintro s ⟨o', -, hs⟩
    have hs' : openOut o' s ∈
        disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R' := by simp [hs]
    have hne := ne_of_openOut_mem hl h.edge_mem hs'
    rw [h.opposite_eq, Perm.mul_apply, hl.opposite_eq_self hs' rfl,
      swap_apply_of_ne_of_ne hne.1 hne.2]
  · ext s
    simp only [outSlots, Set.mem_ofPred_eq, h.openOut_mem_iff]
    refine exists_congr fun o' => and_congr_right fun ho' => ?_
    have : o' ≠ o := fun e => hoJ (e ▸ ho')
    simp [this]

/-- **The rims with a new one.** -/
theorem hasRims_insert_iff (hJ : outSlots R' J' = outSlots R J) :
    HasRims (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R') (insert o J') ↔
      HasRims (c :: R) J := by
  obtain ⟨l, h, h'⟩ := exists_isInsertion hl h₁ h₂ hc hc' hn ho
  obtain ⟨e₁, e₂, e₃, -⟩ := outSlots_insert hl hc' hJ h
  rw [← hasRims_contract_iff hl h, HasRims, HasRims, e₁]
  exact h'.isRims_iff e₃ e₂

/-- **The rims apart from a new one** are those that do not touch its disc. -/
theorem hasApartRims_insert_iff (hl' : CellList.IsNodal (c :: R))
    (hJ : outSlots R' J' = outSlots R J) (hoJ : o ∉ J') :
    HasApartRims (disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R') o J' ↔
      HasRims (c :: R) J ∧ ∀ a ∈ c.word.map Prod.fst, ∀ s ∈ outSlots (c :: R) J,
        a ∉ rim (CellList.next (c :: R)) (CellList.opposite (c :: R)) s := by
  obtain ⟨l, h, h'⟩ := exists_isInsertion hl h₁ h₂ hc hc' hn ho
  obtain ⟨e₁, e₂, e₃, e₄⟩ := outSlots_insert hl hc' hJ h
  replace e₄ := e₄ hoJ
  set t : CellList α' β' := disc D₁ :: disc D₂ :: edge x x' :: edge y y' :: openOut o v :: R'
  have hvt : openOut o v ∈ t := by simp [t]
  have hvx : t.next v = x := next_of_infix hl.nodup_slots (x := disc D₁) (by simp [t]) (.refl _)
    ⟨[], B ++ [y] ++ D₁.map Prod.fst, by simp [word, h₁]⟩
  have hxw : t.next.SameCycle x' w :=
    (sameCycle_next_iff hl.nodup_slots (x := disc D₂) (by simp [t]) (by simp [word, h₂])).2
      (by simp [word, h₂])
  have hw : w ≠ x ∧ w ≠ x' ∧ w ≠ y ∧ w ≠ v ∧ w ≠ y' := by
    have hn := hl.nodup_slots
    simp only [t, slots, flatMap_cons, word, map_append, h₁, h₂] at hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hn <;>
      simp [nodup_append] at hn
  have e₅ : HasApartRims t o J' ↔ HasApartRims l o J' :=
    ⟨fun H => H.merge hl h (.inl ⟨v, ⟨o, .inl rfl, hvt⟩, by
      have := next_self_mem_rim (σ := t.next) (hl.opposite_eq_self hvt rfl)
      rwa [hvx] at this⟩), fun H => H.cut hl h⟩
  have hvw : l.next.SameCycle v w := by
    have hv := ne_of_openOut_mem hl h.edge_mem hvt
    rw [h.next_eq, sameCycle_takeOut hv.1 hw.1, sameCycle_takeOut hv.2 hw.2.1]
    exact (sameCycle_merge h.sameCycle ⟨1, by rw [zpow_one, hvx]⟩).trans
      (h.sameCycle.trans (sameCycle_merge h.sameCycle hxw))
  have hcw {a : ℕ} : (CellList.next (c :: R)).SameCycle w a ↔ a ∈ c.word.map Prod.fst :=
    sameCycle_next_iff hl'.nodup_slots mem_cons_self (by simp [hc])
  simp only [← hcw]
  rw [e₅, ← h'.isApart_iff e₃ e₂ hvw hw.2.2]
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · rw [HasRims, ← h'.isRims_iff e₃ e₂, ← e₁]
      exact H.hasRims
    · exact e₄ ▸ H.isApart v ((h.openOut_mem_iff o v).2 hvt)
  · rintro ⟨H, H'⟩
    refine ⟨?_, fun v' hv' => ?_⟩
    · rw [HasRims, e₁]
      exact (h'.isRims_iff e₃ e₂).2 H
    · rw [hl.openOut_inj ((h.openOut_mem_iff o v').1 hv') hvt, e₄]
      exact H'

end FurtherNotions.CircleCap

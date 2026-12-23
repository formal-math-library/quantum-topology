import Canon.Lemmas.Tangle.Coloured.NoCircles
import Canon.Lemmas.Tangle.FramedReverse

/-!
# Framed tangles with some components run backwards

A function on the points of space with the values `true` and `false` that is constant on the
components of a framed tangle says which of them are to be run backwards. The tangles obtained in
this way from the factors of a product, or of a tensor product, have as product, or as tensor
product, the one obtained from the whole.

## Main definitions and results

* `FurtherTheory.turn`: the framed tangle with the marked components run backwards.
* `FurtherTheory.isProduct_turn`, `FurtherTheory.isTensor_turn`.
* `FurtherTheory.ptWord_turn`: the coloured words of the lines after the change.
-/

open Set TangleB

namespace FurtherTheory

variable {a c : ℕ}

/-- The framed tangle `T` with the components on which `κ` is true run backwards. -/
noncomputable def turn (T : FramedTangleB a c) (κ : ℝ × ℝ × ℝ → Bool) : FramedTangleB a c :=
  T.reverse (fun i => κ (T.arc i 0)) fun j => κ (T.circle j 0)

/-- The directions of a tangle after some components are run backwards. -/
theorem mem_orientedCarrier_turn {T : FramedTangleB a c} {κ : ℝ × ℝ × ℝ → Bool}
    (hκ : T.toTangleB.IsColouring κ) {p v : ℝ × ℝ × ℝ} :
    (p, v) ∈ (turn T κ).toTangleB.orientedCarrier ↔
      (p, cond (κ p) (-v) v) ∈ T.toTangleB.orientedCarrier := by
  have harc : ∀ i t, deriv ((turn T κ).arc i) t = (if κ (T.arc i 0) then (-1 : ℝ) else 1) •
      deriv (T.arc i) (revParam (κ (T.arc i 0)) t) := fun i t =>
    deriv_comp_revParam _ ((T.arc_contDiff i).differentiable (by simp)) t
  have hcirc : ∀ j t, deriv ((turn T κ).circle j) t = (if κ (T.circle j 0) then (-1 : ℝ) else 1) •
      deriv (T.circle j) (negParam (κ (T.circle j 0)) t) := fun j t =>
    deriv_comp_negParam _ _ t
  constructor
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · rw [harc] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      have e' : (turn T κ).arc i t = T.arc i (revParam (κ (T.arc i 0)) t) := rfl
      have hp : κ ((turn T κ).arc i t) = κ (T.arc i 0) := hκ.1 i _ (revParam_mem_Icc _ ht)
      refine Or.inl ⟨i, _, revParam_mem_Icc (κ (T.arc i 0)) ht, k, hk, Prod.ext e' ?_⟩
      show cond (κ ((turn T κ).arc i t)) _ _ = _
      rw [hp]
      cases κ (T.arc i 0) <;> simp
    · rw [hcirc] at e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      have hp : κ ((turn T κ).circle j t) = κ (T.circle j 0) := hκ.2 j _
      refine Or.inr ⟨j, negParam (κ (T.circle j 0)) t, k, hk, Prod.ext rfl ?_⟩
      show cond (κ ((turn T κ).circle j t)) _ _ = _
      rw [hp]
      cases κ (T.circle j 0) <;> simp
  · rintro (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩)
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      refine Or.inl ⟨i, revParam (κ (T.arc i 0)) t, revParam_mem_Icc _ ht, k, hk, Prod.ext ?_ ?_⟩
      · exact congrArg (T.arc i) (revParam_revParam _ t).symm
      · show v = _
        rw [harc, revParam_revParam]
        rw [show κ (T.arc i t) = κ (T.arc i 0) from hκ.1 i t ht] at e
        cases h : κ (T.arc i 0)
        · simpa [h] using e
        · simpa [h, neg_eq_iff_eq_neg] using e
    · obtain ⟨rfl, e⟩ := Prod.ext_iff.1 e
      refine Or.inr ⟨j, negParam (κ (T.circle j 0)) t, k, hk, Prod.ext ?_ ?_⟩
      · exact congrArg (T.circle j) (negParam_negParam _ t).symm
      · show v = _
        rw [hcirc, negParam_negParam]
        rw [show κ (T.circle j t) = κ (T.circle j 0) from hκ.2 j t] at e
        cases h : κ (T.circle j 0)
        · simpa [h] using e
        · simpa [h, neg_eq_iff_eq_neg] using e

/-- The framing stays when components are run backwards. -/
theorem framing_turn (T : FramedTangleB a c) (κ : ℝ × ℝ × ℝ → Bool) :
    (turn T κ).framing = T.framing :=
  T.pairs_reverse _ _

variable {a₁ c₁ a₂ c₂ : ℕ} {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
  {T : FramedTangleB a c}

/-- **The components of a product run backwards.** -/
theorem isProduct_turn (h : T₁.IsProduct T₂ T) {κ : ℝ × ℝ × ℝ → Bool}
    (hκ : T.toTangleB.IsColouring κ) :
    (turn T₁ fun p => κ (p + (0, 0, T₂.height))).IsProduct (turn T₂ κ) (turn T κ) := by
  have h₁ := h.1.isColouring_upper hκ
  have h₂ := h.1.isColouring_lower hκ
  obtain ⟨⟨hw, hw', hh, hmid, hoc⟩, hf⟩ := h
  refine ⟨⟨hw, hw', hh, fun x v => ?_, ?_⟩, ?_⟩
  · refine (mem_orientedCarrier_turn h₁).trans (Iff.trans ?_ (mem_orientedCarrier_turn h₂).symm)
    rw [hmid]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
    rfl
  · ext ⟨p, v⟩
    rw [mem_orientedCarrier_turn hκ, hoc]
    refine or_congr (mem_orientedCarrier_turn h₂).symm ⟨?_, ?_⟩
    · rintro ⟨⟨q, w⟩, hq, e⟩
      obtain ⟨rfl, e⟩ : q + (0, 0, T₂.height) = p ∧ w = cond (κ p) (-v) v := Prod.ext_iff.1 e
      exact ⟨(q, v), (mem_orientedCarrier_turn h₁).2 (e ▸ hq), rfl⟩
    · rintro ⟨⟨q, w⟩, hq, e⟩
      obtain ⟨rfl, rfl⟩ : q + (0, 0, T₂.height) = p ∧ w = v := Prod.ext_iff.1 e
      exact ⟨_, (mem_orientedCarrier_turn h₁).1 hq, rfl⟩
  · rw [framing_turn, framing_turn, framing_turn]
    exact hf

/-- The components of a tensor product run backwards. -/
theorem isTensor_turn (h : T₁.IsTensor T₂ T) {κ : ℝ × ℝ × ℝ → Bool}
    (hκ : T.toTangleB.IsColouring κ) :
    (turn T₁ κ).IsTensor (turn T₂ fun p => κ (p + (T₁.width, 0, 0))) (turn T κ) := by
  have h₁ := h.1.isColouring_left hκ
  have h₂ := h.1.isColouring_right hκ
  obtain ⟨⟨hh, hh', hw, hoc⟩, hf⟩ := h
  refine ⟨⟨hh, hh', hw, ?_⟩, ?_⟩
  · ext ⟨p, v⟩
    rw [mem_orientedCarrier_turn hκ, hoc]
    refine or_congr (mem_orientedCarrier_turn h₁).symm ⟨?_, ?_⟩
    · rintro ⟨⟨q, w⟩, hq, e⟩
      obtain ⟨rfl, e⟩ : q + (T₁.width, 0, 0) = p ∧ w = cond (κ p) (-v) v := Prod.ext_iff.1 e
      exact ⟨(q, v), (mem_orientedCarrier_turn h₂).2 (e ▸ hq), rfl⟩
    · rintro ⟨⟨q, w⟩, hq, e⟩
      obtain ⟨rfl, rfl⟩ : q + (T₁.width, 0, 0) = p ∧ w = v := Prod.ext_iff.1 e
      exact ⟨_, (mem_orientedCarrier_turn h₂).1 hq, rfl⟩
  · rw [framing_turn, framing_turn, framing_turn]
    exact hf

/-- The points of a tangle stay when components are run backwards. -/
theorem isColouring_turn {S : Type*} {κ : ℝ × ℝ × ℝ → Bool} {κ' : ℝ × ℝ × ℝ → S} :
    (turn T κ).toTangleB.IsColouring κ' ↔ T.toTangleB.IsColouring κ' := by
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have e : (turn T κ).carrier = T.carrier := carrier_reverse _ _ _
  exact ⟨fun h => isColouring_of_continuousOn (e ▸ h.continuousOn),
    fun h => isColouring_of_continuousOn (e.symm ▸ h.continuousOn)⟩

/-- **The coloured words** after some components are run backwards. -/
theorem ptWord_turn {S : Type*} {κ : ℝ × ℝ × ℝ → Bool} (hκ : T.toTangleB.IsColouring κ)
    (κ' : ℝ × ℝ × ℝ → S) (top : Bool) : (turn T κ).toTangleB.ptWord κ' top =
      (T.toTangleB.ptWord (fun p => (κ p, κ' p)) top).map fun q => (q.1.2, xor q.1.1 q.2) := by
  obtain ⟨L, hL, hm, -⟩ := T.toTangleB.exists_list_faceWord_eq_map_snd top
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = if top = true then T.height else 0 := ⟨_, rfl⟩
  rw [T.toTangleB.ptWord_eq_map _ top hL hm, List.map_map,
    (turn T κ).toTangleB.ptWord_eq_map κ' top (L := L.map fun q => (q.1, xor (κ (q.1, 0, z)) q.2))
      (List.pairwise_map.2 hL) ?_, List.map_map]
  · subst hz
    rfl
  · intro x s
    have hrev : ∀ b : Bool, revParam b (if s = top then 0 else 1) =
        if xor b s = top then 0 else 1 := fun b => by
      cases b <;> cases s <;> cases top <;> simp [revParam]
    have hpt : ∀ i, κ (T.arc i 0) = κ (x, 0, z) →
        (turn T κ).arc i (if s = top then 0 else 1) =
          T.arc i (if xor (κ (x, 0, z)) s = top then 0 else 1) := fun i h => by
      rw [← h, ← hrev]
      rfl
    have hκ' : ∀ i (u : ℝ), u ∈ Icc (0 : ℝ) 1 → T.arc i u = (x, 0, z) →
        κ (T.arc i 0) = κ (x, 0, z) := fun i u hu h => by rw [← h, hκ.1 i u hu]
    have hu : ∀ P : Prop, ∀ [Decidable P], (if P then (0 : ℝ) else 1) ∈ Icc (0 : ℝ) 1 :=
      fun P _ => by split_ifs <;> simp
    have key : (x, s) ∈ L.map (fun q => (q.1, xor (κ (q.1, 0, z)) q.2)) ↔
        (x, xor (κ (x, 0, z)) s) ∈ L := by
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x', s'⟩, hq, rfl, rfl⟩
        simpa using hq
      · intro h
        exact ⟨_, h, rfl, by simp⟩
    rw [key, hm]
    show (∃ i, T.arc i _ = (x, 0, _)) ↔
      ∃ i, (turn T κ).arc i _ = (x, 0, if top = true then T.height else 0)
    rw [← hz]
    refine exists_congr fun i => ⟨fun h => ?_, fun h => ?_⟩
    · rw [hpt i (hκ' i _ (hu _) h), h]
    · exact (hpt i (hκ' i _ (revParam_mem_Icc _ (hu (s = top))) h)).symm.trans h

end FurtherTheory

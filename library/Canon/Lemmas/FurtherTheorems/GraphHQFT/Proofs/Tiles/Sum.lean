/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.Pattern

/-!
# Patterns on disjoint unions of surfaces less tiles

Patterns on two surfaces less tiles form one on the disjoint union.  On the surface with the other
orientation the triangles of a pattern have the opposite signs.

## Main definitions

* `FurtherTheorems.GraphHQFT.sumMate`, `sumSide`: the gluing and the sides of two patterns.

## Main results

* `FurtherTheorems.GraphHQFT.IsTilePattern.not`: the other orientation.
* `FurtherTheorems.GraphHQFT.IsTilePattern.rename`: other names of the tiles.
* `FurtherTheorems.GraphHQFT.IsTilePattern.sum`: the pattern on a disjoint union.
-/

open Set Function
open Relation (EqvGen)

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Gluing

variable {ι₀ ι₁ T₀ T₁ : Type} (mate₀ : T₀ × Fin 3 → Option (T₀ × Fin 3))
  (mate₁ : T₁ × Fin 3 → Option (T₁ × Fin 3)) (side₀ : ι₀ × Bool → T₀ × Fin 3)
  (side₁ : ι₁ × Bool → T₁ × Fin 3)

/-- The gluing of two patterns. -/
def sumMate (a : (T₀ ⊕ T₁) × Fin 3) : Option ((T₀ ⊕ T₁) × Fin 3) :=
  a.1.elim (fun t => (mate₀ (t, a.2)).map (Prod.map .inl id))
    fun t => (mate₁ (t, a.2)).map (Prod.map .inr id)

/-- The sides of the tiles of two patterns. -/
def sumSide (a : (ι₀ ⊕ ι₁) × Bool) : (T₀ ⊕ T₁) × Fin 3 :=
  a.1.elim (fun i => Prod.map .inl id (side₀ (i, a.2))) fun i => Prod.map .inr id (side₁ (i, a.2))

end Gluing

namespace IsTilePattern

variable {X ι T : Type} [TopologicalSpace X] {τ : ι → ℝ × ℝ → X} {ε : ι → Bool}
  {tri : T → C(stdSimplex ℝ (Fin 3), X)} {positive : T → Bool}
  {mate : T × Fin 3 → Option (T × Fin 3)} {side : ι × Bool → T × Fin 3}

/-- **The pattern of the other orientation.** -/
theorem not (H : IsTilePattern τ ε tri positive mate side) :
    IsTilePattern τ (fun i => !ε i) tri (fun t => !positive t) mate side :=
  { H with
    direction := fun a b h => by
      have := H.direction a b h
      revert this
      cases positive a.1 <;> cases positive b.1 <;> simp
    direction_side := fun i κ => by
      have := H.direction_side i κ
      revert this
      cases positive (side (i, κ)).1 <;> cases ε i <;> simp }

/-- The pattern with other names of the tiles. -/
theorem rename (H : IsTilePattern τ ε tri positive mate side) {κ : Type} (e : κ ≃ ι) :
    IsTilePattern (τ ∘ e) (ε ∘ e) tri positive mate (side ∘ Prod.map e id) :=
  { H with
    mate_eq_none := fun a => by
      rw [H.mate_eq_none, (e.surjective.prodMap surjective_id).range_comp]
    side_injective := H.side_injective.comp (e.injective.prodMap injective_id)
    iUnion_range := by
      rw [H.iUnion_range]
      exact congrArg _ (e.surjective.iUnion_comp fun i => τ i '' _).symm
    tri_side := fun i => H.tri_side (e i)
    direction_side := fun i => H.direction_side (e i) }

variable {X₁ ι₁ T₁ : Type} [TopologicalSpace X₁] {τ₁ : ι₁ → ℝ × ℝ → X₁} {ε₁ : ι₁ → Bool}
  {tri₁ : T₁ → C(stdSimplex ℝ (Fin 3), X₁)} {positive₁ : T₁ → Bool}
  {mate₁ : T₁ × Fin 3 → Option (T₁ × Fin 3)} {side₁ : ι₁ × Bool → T₁ × Fin 3}

/-- **The pattern on a disjoint union.** -/
theorem sum (H : IsTilePattern τ ε tri positive mate side)
    (H₁ : IsTilePattern τ₁ ε₁ tri₁ positive₁ mate₁ side₁) :
    IsTilePattern (Sum.elim (fun i => .inl ∘ τ i) fun i => .inr ∘ τ₁ i : ι ⊕ ι₁ → ℝ × ℝ → X ⊕ X₁)
      (Sum.elim ε ε₁)
      (Sum.elim (fun t => (⟨.inl, continuous_inl⟩ : C(X, X ⊕ X₁)).comp (tri t))
        fun t => (⟨.inr, continuous_inr⟩ : C(X₁, X ⊕ X₁)).comp (tri₁ t))
      (Sum.elim positive positive₁) (sumMate mate mate₁) (sumSide side side₁) := by
  have hmate : ∀ a b, sumMate mate mate₁ a = some b →
      (∃ a' b', mate a' = some b' ∧ a = Prod.map .inl id a' ∧ b = Prod.map .inl id b') ∨
        ∃ a' b', mate₁ a' = some b' ∧ a = Prod.map .inr id a' ∧ b = Prod.map .inr id b' := by
    rintro ⟨t | t, l⟩ b h
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Or.inl ⟨_, b', hb, rfl, rfl⟩
    · obtain ⟨b', hb, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Or.inr ⟨_, b', hb, rfl, rfl⟩
  have hinl : Injective (Prod.map .inl id : T × Fin 3 → (T ⊕ T₁) × Fin 3) :=
    Sum.inl_injective.prodMap injective_id
  have hinr : Injective (Prod.map .inr id : T₁ × Fin 3 → (T ⊕ T₁) × Fin 3) :=
    Sum.inr_injective.prodMap injective_id
  have hl : ∀ {z z'}, EqvGen (GlueStep mate) z z' →
      EqvGen (GlueStep (sumMate mate mate₁)) (.inl z.1, z.2) (.inl z'.1, z'.2) := fun h => by
    induction h with
    | rel z z' h =>
      obtain ⟨k, k', q, h, h₁, h₂⟩ := h
      exact .rel _ _ ⟨k, k', q, congrArg (Option.map (Prod.map Sum.inl id)) h, h₁, h₂⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hr : ∀ {z z'}, EqvGen (GlueStep mate₁) z z' →
      EqvGen (GlueStep (sumMate mate mate₁)) (.inr z.1, z.2) (.inr z'.1, z'.2) := fun h => by
    induction h with
    | rel z z' h =>
      obtain ⟨k, k', q, h, h₁, h₂⟩ := h
      exact .rel _ _ ⟨k, k', q, congrArg (Option.map (Prod.map Sum.inr id)) h, h₁, h₂⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  constructor
  · intro a b h
    rcases hmate a b h with ⟨a', b', h', rfl, rfl⟩ | ⟨a', b', h', rfl, rfl⟩
    · exact congrArg (Option.map (Prod.map Sum.inl id)) (H.mate_symm _ _ h')
    · exact congrArg (Option.map (Prod.map Sum.inr id)) (H₁.mate_symm _ _ h')
  · intro a h
    rcases hmate a a h with ⟨a', b', h', rfl, e⟩ | ⟨a', b', h', rfl, e⟩
    · exact H.mate_ne a' (hinl e ▸ h')
    · exact H₁.mate_ne a' (hinr e ▸ h')
  · rintro ⟨t | t, l⟩
    · refine Option.map_eq_none_iff.trans ((H.mate_eq_none _).trans
        ⟨fun ⟨i, hi⟩ => ⟨(.inl i.1, i.2), congrArg (Prod.map Sum.inl id) hi⟩, ?_⟩)
      rintro ⟨⟨i | i, κ⟩, h⟩
      · exact ⟨(i, κ), hinl h⟩
      · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
    · refine Option.map_eq_none_iff.trans ((H₁.mate_eq_none _).trans
        ⟨fun ⟨i, hi⟩ => ⟨(.inr i.1, i.2), congrArg (Prod.map Sum.inr id) hi⟩, ?_⟩)
      rintro ⟨⟨i | i, κ⟩, h⟩
      · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
      · exact ⟨(i, κ), hinr h⟩
  · rintro ⟨i | i, κ⟩ ⟨j | j, κ'⟩ h
    · have := H.side_injective (hinl h)
      simp_all
    · exact absurd (congrArg Prod.fst h) Sum.inl_ne_inr
    · exact absurd (congrArg Prod.fst h) Sum.inr_ne_inl
    · have := H₁.side_injective (hinr h)
      simp_all
  · intro a b h q
    rcases hmate a b h with ⟨a', b', h', rfl, rfl⟩ | ⟨a', b', h', rfl, rfl⟩
    · exact congrArg Sum.inl (H.tri_edge _ _ h' q)
    · exact congrArg Sum.inr (H₁.tri_edge _ _ h' q)
  · intro a b h
    rcases hmate a b h with ⟨a', b', h', rfl, rfl⟩ | ⟨a', b', h', rfl, rfl⟩
    · exact H.direction _ _ h'
    · exact H₁.direction _ _ h'
  · rintro ⟨t | t, q⟩ ⟨t' | t', q'⟩ h
    · exact hl (H.glued (t, q) (t', q') (Sum.inl_injective h))
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact hr (H₁.glued (t, q) (t', q') (Sum.inr_injective h))
  · have h₀ := fun p => Set.ext_iff.1 H.iUnion_range p
    have h₁ := fun p => Set.ext_iff.1 H₁.iUnion_range p
    simp only [mem_iUnion, mem_range, mem_compl_iff, mem_image] at h₀ h₁
    ext p
    simp only [mem_iUnion, mem_range, mem_compl_iff, mem_image, Sum.exists, Sum.elim_inl,
      Sum.elim_inr, ContinuousMap.comp_apply, ContinuousMap.coe_mk, comp_apply]
    obtain p | p := p
    · simpa using h₀ p
    · simpa using h₁ p
  · rintro (i | i) κ u
    · exact congrArg Sum.inl (H.tri_side i κ u)
    · exact congrArg Sum.inr (H₁.tri_side i κ u)
  · rintro (i | i) κ
    · exact H.direction_side i κ
    · exact H₁.direction_side i κ

end IsTilePattern

end FurtherTheorems.GraphHQFT

end

/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Frame

/-!
# Patterns on disjoint unions of surfaces

## Main results

* `FurtherTheory.GraphHQFT.exists_pi_of_bijective`: functions on two parts of a set.
* `FurtherTheory.GraphHQFT.IsRimPattern.union`: patterns on two surfaces form one on the disjoint
  union.
-/

open Set
open Function (Bijective Injective)
open FurtherTheorems.GraphHQFT (GlueStep)
open Relation (EqvGen)

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- Functions on two parts of a set form one on the set. -/
theorem exists_pi_of_bijective {A B Z : Type*} {f : A → Z} {g : B → Z}
    (h : Bijective (Sum.elim f g)) {F : Z → Sort*} (u : ∀ a, F (f a)) (v : ∀ b, F (g b)) :
    ∃ w : ∀ z, F z, (∀ a, w (f a) = u a) ∧ ∀ b, w (g b) = v b := by
  let E : A ⊕ B ≃ Z := .ofBijective _ h
  let w : ∀ s, F (E s) := Sum.rec u v
  exact ⟨Equiv.piCongrLeft F E w, fun a => Equiv.piCongrLeft_apply_apply F E w (.inl a),
    fun b => Equiv.piCongrLeft_apply_apply F E w (.inr b)⟩

/-- A map that keeps a relation keeps the equivalence it generates. -/
theorem eqvGen_map {A B : Type*} {r : A → A → Prop} {s : B → B → Prop} {f : A → B}
    (h : ∀ a b, r a b → s (f a) (f b)) {a b : A} (hab : EqvGen r a b) : EqvGen s (f a) (f b) := by
  induction hab with
  | rel a b h' => exact .rel _ _ (h a b h')
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

section Pattern

variable {X X₀ X₁ ι ι₀ ι₁ T₀ T₁ : Type} [TopologicalSpace X] [TopologicalSpace X₀]
  [TopologicalSpace X₁] {i : C(X₀, X)} {j : C(X₁, X)} (hi : Injective i) (hj : Injective j)
  (hij : IsCompl (range i) (range j)) {e₀ : ι₀ → ι} {e₁ : ι₁ → ι} (he : Bijective (Sum.elim e₀ e₁))
  {τ : ι → ℝ × ℝ → X} {ε : ι → Bool} {side : ι × Bool → (T₀ ⊕ T₁) × Fin 3}
  {τ₀ : ι₀ → ℝ × ℝ → X₀} {ε₀ : ι₀ → Bool} {tri₀ : T₀ → C(stdSimplex ℝ (Fin 3), X₀)}
  {positive₀ : T₀ → Bool} {mate₀ : T₀ × Fin 3 → Option (T₀ × Fin 3)}
  {side₀ : ι₀ × Bool → T₀ × Fin 3} (H₀ : IsRimPattern τ₀ ε₀ tri₀ positive₀ mate₀ side₀)
  {τ₁ : ι₁ → ℝ × ℝ → X₁} {ε₁ : ι₁ → Bool} {tri₁ : T₁ → C(stdSimplex ℝ (Fin 3), X₁)}
  {positive₁ : T₁ → Bool} {mate₁ : T₁ × Fin 3 → Option (T₁ × Fin 3)}
  {side₁ : ι₁ × Bool → T₁ × Fin 3} (H₁ : IsRimPattern τ₁ ε₁ tri₁ positive₁ mate₁ side₁)
  (hτ₀ : ∀ m q, τ (e₀ m) q = i (τ₀ m q)) (hτ₁ : ∀ m q, τ (e₁ m) q = j (τ₁ m q))
  (hε₀ : ∀ m, ε (e₀ m) = ε₀ m) (hε₁ : ∀ m, ε (e₁ m) = ε₁ m)
  (hs₀ : ∀ m κ, side (e₀ m, κ) = Prod.map .inl id (side₀ (m, κ)))
  (hs₁ : ∀ m κ, side (e₁ m, κ) = Prod.map .inr id (side₁ (m, κ)))

include hi hj hij he H₀ H₁ hτ₀ hτ₁ hε₀ hε₁ hs₀ hs₁

/-- **Patterns on two surfaces** form one on the disjoint union. -/
theorem IsRimPattern.union : IsRimPattern τ ε
    (Sum.elim (fun t => i.comp (tri₀ t)) fun t => j.comp (tri₁ t)) (Sum.elim positive₀ positive₁)
    (fun z => z.1.elim (fun t => (mate₀ (t, z.2)).map (Prod.map .inl id))
      fun t => (mate₁ (t, z.2)).map (Prod.map .inr id)) side := by
  have hc : ∀ c, (∃ m, e₀ m = c) ∨ ∃ m, e₁ m = c := fun c => by
    obtain ⟨m | m, h⟩ := he.2 c
    exacts [.inl ⟨m, h⟩, .inr ⟨m, h⟩]
  have hd : ∀ p q, i p ≠ j q := fun p q => hij.disjoint.ne_of_mem ⟨p, rfl⟩ ⟨q, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t | t, m⟩ ⟨s | s, n⟩ h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.map_eq_some_iff, Prod.exists, Prod.map_apply,
        id_eq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and, and_false,
        exists_false] at h ⊢
    · obtain ⟨s, n, h, rfl, rfl⟩ := h
      exact ⟨_, _, H₀.mate_symm _ _ h, rfl, rfl⟩
    · obtain ⟨s, n, h, rfl, rfl⟩ := h
      exact ⟨_, _, H₁.mate_symm _ _ h, rfl, rfl⟩
  · rintro ⟨t | t, m⟩ h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.map_eq_some_iff, Prod.exists, Prod.map_apply,
        id_eq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    · obtain ⟨s, n, h, rfl, rfl⟩ := h
      exact H₀.mate_ne _ h
    · obtain ⟨s, n, h, rfl, rfl⟩ := h
      exact H₁.mate_ne _ h
  · rintro ⟨t | t, m⟩ <;> simp only [Sum.elim_inl, Sum.elim_inr, Option.map_eq_none_iff]
    · refine (H₀.mate_eq_none _).trans ⟨?_, ?_⟩
      · rintro ⟨⟨c, κ⟩, h⟩
        exact ⟨(e₀ c, κ), by rw [hs₀, h]; rfl⟩
      · rintro ⟨⟨c, κ⟩, h⟩
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
        · rw [hs₀] at h
          exact ⟨(c, κ), Prod.ext (Sum.inl_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2⟩
        · rw [hs₁] at h
          cases (Prod.ext_iff.1 h).1
    · refine (H₁.mate_eq_none _).trans ⟨?_, ?_⟩
      · rintro ⟨⟨c, κ⟩, h⟩
        exact ⟨(e₁ c, κ), by rw [hs₁, h]; rfl⟩
      · rintro ⟨⟨c, κ⟩, h⟩
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
        · rw [hs₀] at h
          cases (Prod.ext_iff.1 h).1
        · rw [hs₁] at h
          exact ⟨(c, κ), Prod.ext (Sum.inr_injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2⟩
  · rintro ⟨c, κ⟩ ⟨c', κ'⟩ h
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c <;> obtain ⟨c', rfl⟩ | ⟨c', rfl⟩ := hc c' <;>
      simp only [hs₀, hs₁] at h
    · cases H₀.side_injective (Function.Injective.prodMap Sum.inl_injective Function.injective_id h)
      rfl
    · cases (Prod.ext_iff.1 h).1
    · cases (Prod.ext_iff.1 h).1
    · cases H₁.side_injective (Function.Injective.prodMap Sum.inr_injective Function.injective_id h)
      rfl
  · rintro ⟨t | t, m⟩ b h q <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.map_eq_some_iff] at h <;>
        obtain ⟨b, h, rfl⟩ := h
    · exact congrArg i (H₀.tri_edge _ _ h q)
    · exact congrArg j (H₁.tri_edge _ _ h q)
  · rintro ⟨t | t, m⟩ b h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Option.map_eq_some_iff] at h <;>
        obtain ⟨b, h, rfl⟩ := h
    · exact H₀.direction _ _ h
    · exact H₁.direction _ _ h
  · rintro ⟨t | t, p⟩ ⟨s | s, q⟩ h
    · refine eqvGen_map (f := Prod.map Sum.inl id) ?_ (H₀.glued (t, p) (s, q) (hi h))
      rintro a b ⟨m, n, q, h, h'⟩
      exact ⟨m, n, q, Option.map_eq_some_iff.2 ⟨_, h, rfl⟩, h'⟩
    · exact (hd _ _ h).elim
    · exact (hd _ _ h.symm).elim
    · refine eqvGen_map (f := Prod.map Sum.inr id) ?_ (H₁.glued (t, p) (s, q) (hj h))
      rintro a b ⟨m, n, q, h, h'⟩
      exact ⟨m, n, q, Option.map_eq_some_iff.2 ⟨_, h, rfl⟩, h'⟩
  · ext p
    have h₀ := fun p => Set.ext_iff.1 H₀.iUnion_range p
    have h₁ := fun p => Set.ext_iff.1 H₁.iUnion_range p
    simp only [mem_iUnion, mem_range, mem_compl_iff, mem_image, Sum.exists, Sum.elim_inl,
      Sum.elim_inr, ContinuousMap.comp_apply] at h₀ h₁ ⊢
    rcases hij.codisjoint.top_le (mem_univ p) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [or_iff_left fun ⟨t, q, h⟩ => hd _ _ h.symm]
      simp only [hi.eq_iff, h₀, not_iff_not]
      constructor
      · rintro ⟨m, q, hq, rfl⟩
        exact ⟨e₀ m, q, hq, hτ₀ m q⟩
      · rintro ⟨c, q, hq, h⟩
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
        · exact ⟨c, q, hq, hi ((hτ₀ c q).symm.trans h)⟩
        · exact (hd _ _ (h.symm.trans (hτ₁ c q))).elim
    · rw [or_iff_right fun ⟨t, q, h⟩ => hd _ _ h]
      simp only [hj.eq_iff, h₁, not_iff_not]
      constructor
      · rintro ⟨m, q, hq, rfl⟩
        exact ⟨e₁ m, q, hq, hτ₁ m q⟩
      · rintro ⟨c, q, hq, h⟩
        obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
        · exact (hd _ _ ((hτ₀ c q).symm.trans h)).elim
        · exact ⟨c, q, hq, hj ((hτ₁ c q).symm.trans h)⟩
  · intro c κ u
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
    · rw [hs₀, hτ₀]
      exact congrArg i (H₀.tri_side c κ u)
    · rw [hs₁, hτ₁]
      exact congrArg j (H₁.tri_side c κ u)
  · intro c κ
    obtain ⟨c, rfl⟩ | ⟨c, rfl⟩ := hc c
    · rw [hs₀, hε₀]
      exact H₀.direction_side c κ
    · rw [hs₁, hε₁]
      exact H₁.direction_side c κ

end Pattern

end FurtherTheory.GraphHQFT

end

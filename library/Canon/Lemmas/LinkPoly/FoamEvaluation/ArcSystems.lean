/-
Directed arcs that form circles, and the parity of their number under gluing.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SuccessorParity
import Mathlib.Logic.Equiv.Sum

/-!
# Gluing systems of arcs into circles

A finite family of directed arcs forms circles when every end is the start of one arc.  Two
families of open arcs that meet in finitely many points of a middle level are closed up by the
same reference arcs between these points, taken in the two directions.  Then the circles of the
two closed families and those of the glued family are together as many as the reference arcs,
modulo two.

* `GlFoam.IsArcSystem`, `GlFoam.arcCircleCount`: families that form circles and their number.
* `GlFoam.IsArcSystem.even_count_glue`: the parity under gluing.
-/

namespace GlFoam

variable {V E E₁ E₂ R : Type*}

/-- The arcs with starts `s` and ends `t` form circles: no two start at one point or end at one
point, and an arc starts wherever one ends. -/
structure IsArcSystem (s t : E → V) : Prop where
  start_injective : Function.Injective s
  end_injective : Function.Injective t
  exists_next : ∀ e, ∃ e', s e' = t e

/-- The number of circles of a family of arcs: its classes under following one another. -/
noncomputable def arcCircleCount (s t : E → V) : ℕ :=
  Nat.card (Quot fun e e' => t e = s e')

namespace IsArcSystem

variable [Finite E] {s t : E → V}

/-- An arc system has a successor permutation, whose cycles are its circles. -/
theorem exists_perm (h : IsArcSystem s t) :
    ∃ σ : Equiv.Perm E, (∀ e, s (σ e) = t e) ∧
      arcCircleCount s t = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := by
  obtain ⟨σ, hσ⟩ := exists_successor_perm h.end_injective h.exists_next
  exact ⟨σ, hσ, card_quot_meet_eq_card_cycles h.start_injective h.end_injective σ hσ _
    (fun e e' he => ⟨t e, Or.inr rfl, Or.inl he.symm⟩) fun e => (hσ e).symm⟩

/-- Every start is an end. -/
theorem exists_prev (h : IsArcSystem s t) (e : E) : ∃ e', t e' = s e := by
  obtain ⟨σ, hσ, -⟩ := h.exists_perm
  exact ⟨σ.symm e, by rw [← hσ, σ.apply_symm_apply]⟩

end IsArcSystem

/-- Relabelling the arcs and moving the points by an injective map does not change the number of
circles. -/
theorem arcCircleCount_congr {V' E' : Type*} (φ : E ≃ E') {f : V → V'} (hf : Function.Injective f)
    {s t : E → V} {s' t' : E' → V'} (hs : ∀ e, s' (φ e) = f (s e))
    (ht : ∀ e, t' (φ e) = f (t e)) : arcCircleCount s' t' = arcCircleCount s t :=
  (Nat.card_congr (Quot.congr φ fun e e' => by rw [ht, hs, hf.eq_iff])).symm

/-- Relabelling the arcs and moving the points by an injective map keeps circles. -/
theorem IsArcSystem.congr {V' E' : Type*} {s t : E → V} (h : IsArcSystem s t) (φ : E ≃ E')
    {f : V → V'} (hf : Function.Injective f) {s' t' : E' → V'} (hs : ∀ e, s' (φ e) = f (s e))
    (ht : ∀ e, t' (φ e) = f (t e)) : IsArcSystem s' t' := by
  refine ⟨fun a b e => ?_, fun a b e => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    rw [hs, hs] at e
    rw [h.start_injective (hf e)]
  · obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    rw [ht, ht] at e
    rw [h.end_injective (hf e)]
  · obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, hb⟩ := h.exists_next a
    exact ⟨φ b, by rw [hs, ht, hb]⟩

/-- Reference arcs between disjoint points and their reverses form one circle each. -/
theorem arcCircleCount_reversed [Finite R] {u d : R → V} (hu : Function.Injective u)
    (hd : Function.Injective d) (hud : ∀ r r', u r ≠ d r') :
    IsArcSystem (Sum.elim u d) (Sum.elim d u) ∧
      arcCircleCount (Sum.elim u d) (Sum.elim d u) = Nat.card R := by
  refine ⟨⟨hu.sumElim hd hud, hd.sumElim hu fun r r' => (hud r' r).symm, ?_⟩,
    Nat.card_congr
      { toFun := Quot.lift (Sum.elim id id) ?_
        invFun := fun r => Quot.mk _ (Sum.inl r)
        left_inv := ?_
        right_inv := fun _ => rfl }⟩
  · rintro (r | r)
    exacts [⟨Sum.inr r, rfl⟩, ⟨Sum.inl r, rfl⟩]
  · rintro (r | r) (r' | r') h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    exacts [absurd h.symm (hud r' r), hd h, hu h, absurd h (hud r r')]
  · intro q
    induction q using Quot.inductionOn with
    | h x =>
      rcases x with r | r
      · rfl
      · exact Quot.sound (show d r = d r from rfl)

/-- **Parity of gluing.**  Arcs closed up at a middle level by reference arcs from the points `u`
to the points `d`, and arcs closed up there by the reversed ones: their circles, those of the
glued arcs and the reference arcs are even in number together. -/
theorem IsArcSystem.even_count_glue [Finite E₁] [Finite E₂] [Finite R] {s₁ t₁ : E₁ → V}
    {s₂ t₂ : E₂ → V} {u d : R → V} (h₁ : IsArcSystem (Sum.elim s₁ u) (Sum.elim t₁ d))
    (h₂ : IsArcSystem (Sum.elim s₂ d) (Sum.elim t₂ u))
    (h : IsArcSystem (Sum.elim s₁ s₂) (Sum.elim t₁ t₂)) (hud : ∀ r r', u r ≠ d r') :
    Even (arcCircleCount (Sum.elim s₁ u) (Sum.elim t₁ d) +
      arcCircleCount (Sum.elim s₂ d) (Sum.elim t₂ u) +
      arcCircleCount (Sum.elim s₁ s₂) (Sum.elim t₁ t₂) + Nat.card R) := by
  have hu : Function.Injective u := fun r r' e =>
    Sum.inr_injective (h₁.start_injective (a₁ := Sum.inr r) (a₂ := Sum.inr r') e)
  have hd : Function.Injective d := fun r r' e =>
    Sum.inr_injective (h₂.start_injective (a₁ := Sum.inr r) (a₂ := Sum.inr r') e)
  obtain ⟨hR, hcR⟩ := arcCircleCount_reversed hu hd hud
  obtain ⟨σ₁, hσ₁, hc₁⟩ := h₁.exists_perm
  obtain ⟨σ₂, hσ₂, hc₂⟩ := h₂.exists_perm
  obtain ⟨σ, hσ, hc⟩ := h.exists_perm
  obtain ⟨σR, hσR, hcR'⟩ := hR.exists_perm
  have key := even_card_cycles_of_sum_equiv σ σR σ₁ σ₂ (Sum.elim t₁ t₂) (Sum.elim s₁ s₂)
    (Sum.elim d u) (Sum.elim u d) (Sum.elim t₁ d) (Sum.elim s₁ u) (Sum.elim t₂ u) (Sum.elim s₂ d)
    h.end_injective hR.end_injective h₁.end_injective h₂.end_injective hσ hσR hσ₁ hσ₂
    (Equiv.sumSumSumComm E₁ E₂ R R) (by rintro ((x | x) | (x | x)) <;> rfl)
    (by rintro ((x | x) | (x | x)) <;> rfl)
  rw [← hc, ← hcR', hcR, ← hc₁, ← hc₂] at key
  obtain ⟨m, hm⟩ := key
  exact ⟨m, by omega⟩

end GlFoam

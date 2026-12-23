/-
Gradings of type D structures carried over to homotopy equivalent structures.
-/
import Canon.Lemmas.BorderedFloer.CurveUniqueness.Relations

/-!
# Gradings and relations

A grading of a type D structure gives each generator a degree on each of its sides, and the
structure matrix changes the degrees by a constant.  So the part of one degree of a vector keeps
the relations between the sides.  Carried over to a homotopy equivalent structure, where the
generators need not have degrees, these parts keep the relations as well.

## Main definitions

* `FurtherProofs.GraphManifold.IsGraded`: gradings.
* `FurtherProofs.GraphManifold.carried`: the part of one degree, carried over.

## Main results

* `FurtherProofs.GraphManifold.linked_carried`: it keeps the relation of two sides.
* `FurtherProofs.GraphManifold.exists_chain_carried`: it keeps the relations along paths.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.TorusAlgebra
  BorderedFloer.CurveClassification

variable {Γ : Type*} [DecidableEq Γ] {G G' : Type*} [Fintype G] [Fintype G']

/-- The part of degree `γ` of a vector on the side `s`. -/
def level (σ : Fin 4 → G → Γ) (γ : Γ) (s : Fin 4) (x : G → ZMod 2) : G → ZMod 2 :=
  fun a => if σ s a = γ then x a else 0

variable [DecidableEq G] [DecidableEq G'] {N : TypeD G} {W : TypeD G'} {σ : Fin 4 → G → Γ}

/-- The parts of a vector on a side are on that side. -/
theorem isOnSide_level {s : Fin 4} {x : G → ZMod 2} (hx : IsOnSide N.idem s x) (γ : Γ)
    (t : Fin 4) : IsOnSide N.idem s (level σ γ t x) := fun a ha => hx a fun h => ha (by
  simp [level, h])

variable [AddCommGroup Γ] {c : Γ} {η : Fin 4 → Γ}

/-- The generators of `N` have degrees `σ` on their sides: the structure matrix changes them by
`c`, where `2 c = 0`, and the degrees on opposite sides differ by a constant. -/
structure IsGraded (N : TypeD G) (σ : Fin 4 → G → Γ) (c : Γ) (η : Fin 4 → Γ) : Prop where
  /-- The change of the degree does not depend on the direction. -/
  add_self : c + c = 0
  /-- The structure matrix changes the degree. -/
  arrow : ∀ a z k l, (N.δ a z).1 k l ≠ 0 → σ l z = σ k a + c
  /-- The degrees on opposite sides. -/
  opposite : ∀ k a, N.idem a = sideIdem k → σ (k + 2) a = σ k a + η k

/-- The structure matrix carries the part of one degree to that of the next. -/
theorem push_level (h : IsGraded N σ c η) (γ : Γ) (v : Fin 4 → G → ZMod 2) (l : Fin 4) :
    push N.δ (fun k => level σ γ k (v k)) l = level σ (γ + c) l (push N.δ v l) := by
  have key : ∀ k a z, (N.δ a z).1 k l = 0 ∨ (σ k a = γ ↔ σ l z = γ + c) := fun k a z => by
    by_cases h0 : (N.δ a z).1 k l = 0
    · exact Or.inl h0
    · rw [h.arrow a z k l h0, add_left_inj]
      exact Or.inr Iff.rfl
  funext z
  simp only [push, level]
  split_ifs with hz
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    rcases key k a z with h0 | h0
    · rw [h0, mul_zero, mul_zero]
    · rw [if_pos (h0.2 hz)]
  · refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
    rcases key k a z with h0 | h0
    · rw [h0, mul_zero]
    · rw [if_neg (mt h0.1 hz), zero_mul]

/-- **The parts of one degree keep the relation of two sides.** -/
theorem linked_level (h : IsGraded N σ c η) {s t : Fin 4} {x y : G → ZMod 2} (hl : Linked N s t x y)
    (γ : Γ) : Linked N s t (level σ γ s x) (level σ (γ + c) t y) := by
  have up : ∀ {s t x y} (γ : Γ), LinkedUp N s t x y →
      LinkedUp N s t (level σ γ s x) (level σ (γ + c) t y) := by
    rintro s t x y γ ⟨v, hv, rfl, hw, rfl⟩
    have h0 : ∀ (γ : Γ) k, level σ γ k (0 : G → ZMod 2) = 0 := fun γ k => by
      funext a; simp [level]
    exact ⟨fun k => level σ γ k (v k), fun k hk => by simp only [hv k hk, h0], rfl,
      fun l hl => by rw [push_level h, hw l hl, h0], push_level h γ v t⟩
  refine ⟨isOnSide_level hl.1 γ s, isOnSide_level hl.2.1 _ t, ?_⟩
  have h' := hl.2.2
  split_ifs at h' ⊢
  · exact up γ h'
  · have := up (γ + c) h'
    rwa [add_assoc, h.add_self, add_zero] at this

/-- The part of degree `γ` of a vector on the side `s` of `W`, taken in `N`. -/
def carried (f : Matrix G G' torusSubalgebra) (g : Matrix G' G torusSubalgebra)
    (σ : Fin 4 → G → Γ) (γ : Γ) (s : Fin 4) (x : G' → ZMod 2) : G' → ZMod 2 :=
  lead f s (level σ γ s (lead g s x))

variable {f : Matrix G G' torusSubalgebra} {g : Matrix G' G torusSubalgebra}
  (h : IsGraded N σ c η) (hf : N.IsCompatible W f) (hg : W.IsCompatible N g)
  (hdf : N.δ * f + f * W.δ = 0) (hdg : W.δ * g + g * N.δ = 0)

include h hf hg hdf hdg in
/-- **The parts carried over keep the relation of two sides.** -/
theorem linked_carried {s t : Fin 4} {x y : G' → ZMod 2} (hl : Linked W s t x y) (γ : Γ) :
    Linked W s t (carried f g σ γ s x) (carried f g σ (γ + c) t y) :=
  linked_lead hf hdf (linked_level h (linked_lead hg hdg hl) γ)

include h hg in
/-- On the opposite side the degrees are shifted. -/
theorem carried_add_two (γ : Γ) (s : Fin 4) (x : G' → ZMod 2) :
    carried f g σ (γ + η s) (s + 2) x = carried f g σ γ s x := by
  rw [carried, carried, lead_add_two, lead_add_two]
  refine congrArg (lead f s) (funext fun a => ?_)
  by_cases h0 : lead g s x a = 0
  · simp [level, h0]
  · simp only [level, h.opposite s a (isOnSide_lead hg s x a h0), add_left_inj]

include h hf hg hdf hdg in
/-- **The parts carried over keep the relations along paths.** -/
theorem exists_chain_carried : ∀ {n : ℕ} {s : Fin 4} {p : ℕ → Fin 4} {x y : G' → ZMod 2} (γ : Γ),
    Chain W n s p x y → ∃ z, Chain W n s p (carried f g σ γ s x) z := by
  intro n
  induction n with
  | zero => exact fun γ _ => ⟨_, isOnSide_lead hf _ _, rfl⟩
  | succ n ih =>
    rintro s p x y γ ⟨z, hz, hc⟩
    obtain ⟨u, hu⟩ := ih (γ + c + η (p 0)) hc
    rw [carried_add_two h hg] at hu
    exact ⟨u, _, linked_carried h hf hg hdf hdg hz γ, hu⟩

end FurtherProofs.GraphManifold

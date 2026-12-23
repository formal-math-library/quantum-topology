/-
Chains of surgeries that fill spheres.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryComposites

/-!
# Chains of surgeries

Surgeries lead from the pair of a connected sum with copies of `S¹ × S²` to the pair without them,
and as many other surgeries to a pair on which closed curves act by zero.  Then the object of the
first of these two pairs is a retract of that of the second one, by morphisms which are what remains
of the surgeries of the second kind when those of the first kind are cancelled.

## Main definitions

* `FurtherProofs.FloerNaturality.SurgeryTheory.IsChain`: chains of surgeries.
* `FurtherProofs.FloerNaturality.SurgeryTheory.IsNeckChain`: chains that take necks away.
* `FurtherProofs.FloerNaturality.SurgeryTheory.IsQuotient`: composites of surgeries after which
  others are cancelled.

## Main results

* `FurtherProofs.FloerNaturality.SurgeryTheory.IsQuotient.natural`: such morphisms commute with
  the families of endomorphisms that commute with surgeries.
* `FurtherProofs.FloerNaturality.LoopAction.exists_retract`: the retract.
-/

noncomputable section

open CategoryTheory Set Canon Bruschlinsky FloerAnalysis.BDC
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface} {C : Type u} [Category.{v} C]

/-- Surgeries in `r` there and back, `k` of them, lead from one pair to another. -/
inductive SurgeryTheory.IsChain (T : SurgeryTheory C) (r : T.Pair F → T.Pair F → Prop) :
    ℕ → T.Pair F → T.Pair F → Prop
  /-- No surgery. -/
  | refl (P : T.Pair F) : IsChain T r 0 P P
  /-- One more surgery. -/
  | cons {k : ℕ} {P Q R : T.Pair F} {γ : SimpleClosedCurve (𝓡 2) F} (h : T.IsStep P Q γ)
      (hr : r P Q) (h' : IsChain T r k Q R) : IsChain T r (k + 1) P R

/-- Surgeries in `r` that take away necks, `k` of them, lead from one pair to another. -/
inductive SurgeryTheory.IsNeckChain (T : SurgeryTheory C) (r : T.Pair F → T.Pair F → Prop) :
    ℕ → T.Pair F → T.Pair F → Prop
  /-- No neck. -/
  | refl (P : T.Pair F) : IsNeckChain T r 0 P P
  /-- One more neck. -/
  | cons {k : ℕ} {K : Cut F} {e : K.Dual} {P : T.Pair K.base} {R : T.Pair F}
      {γ : SimpleClosedCurve (𝓡 2) F} (h : T.IsStep (T.sum K P) (T.bend K e P) γ)
      (hr : r (T.sum K P) (T.bend K e P)) (h' : IsNeckChain T r k (T.bend K e P) R) :
      IsNeckChain T r (k + 1) (T.sum K P) R

variable {T : SurgeryTheory C} {k : ℕ} {P Q M : T.Pair F} {r : T.Pair F → T.Pair F → Prop}

/-- The composites of a chain of surgeries. -/
theorem SurgeryTheory.IsChain.exists_isComposite (h : T.IsChain r k P Q) :
    ∃ l φ ψ, l.length = k ∧ T.IsComposite r (P := P) (R := Q) l φ ψ := by
  induction h with
  | refl P => exact ⟨[], _, _, rfl, .nil⟩
  | cons h hr _ ih =>
    obtain ⟨l, φ, ψ, rfl, h'⟩ := ih
    exact ⟨_, _, _, rfl, h'.cons h hr⟩

variable (T r) in
/-- The morphisms `G` and `G'` are what remains of composites of surgeries there and back when
composites of as many surgeries are cancelled. -/
def SurgeryTheory.IsQuotient (G : T.obj Q ⟶ T.obj M) (G' : T.obj M ⟶ T.obj Q) : Prop :=
  ∃ (P : T.Pair F) (l l' : List (H1 F →ₗ[ℤ] ℤ)) (φ : T.obj P ⟶ T.obj Q) (ψ : T.obj Q ⟶ T.obj P),
    l.length = l'.length ∧ Epi φ ∧ Mono ψ ∧ T.IsComposite r l φ ψ ∧
      T.IsComposite r l' (φ ≫ G) (G' ≫ ψ)

/-- Quotients of composites of surgeries commute with the isomorphisms that commute with surgeries
up to other endomorphisms. -/
theorem SurgeryTheory.IsQuotient.natural {G : T.obj Q ⟶ T.obj M} {G' : T.obj M ⟶ T.obj Q}
    (h : T.IsQuotient r G G') {τ κ : ∀ P : T.Pair F, End (T.obj P)} (hτ : T.IsNaturalForSteps r 1 τ)
    (hκ : T.IsNaturalForSteps r τ κ) (hi : ∀ P, IsIso (κ P)) :
    κ Q ≫ G = G ≫ κ M ∧ κ M ≫ G' = G' ≫ κ Q := by
  obtain ⟨P, l, l', φ, ψ, hl, hφ, hψ, hn, hs⟩ := h
  obtain ⟨h₁, h₂⟩ := hn.natural hτ hκ
  obtain ⟨h₃, h₄⟩ := hs.natural hτ hκ
  rw [← hl] at h₃ h₄
  constructor
  · have h₅ := (hn.natural_one (hτ.pow l.length)).1
    have h₆ := (hs.natural_one (hτ.pow l.length)).1
    rw [reassoc_of% h₅, Category.assoc, cancel_epi] at h₆
    rw [← cancel_epi φ, ← reassoc_of% h₁, h₆]
    simpa only [Category.assoc] using h₃
  · have hψ' : Mono (ψ ≫ (τ ^ l.length) P) := by
      rw [← IsIso.inv_hom_id_assoc (κ Q) (ψ ≫ _), h₂]
      infer_instance
    rw [← cancel_mono (ψ ≫ (τ ^ l.length) P), Category.assoc, Category.assoc, h₂]
    simpa only [Category.assoc] using h₄

variable [Preadditive C] (A : LoopAction T)
include A

/-- The composites of a chain that takes necks away. -/
theorem SurgeryTheory.IsNeckChain.exists_isNeckComposite (h : T.IsNeckChain r k P Q) :
    ∃ l φ ψ, l.length = k ∧ A.IsNeckComposite r (P := P) (Q := Q) l φ ψ := by
  induction h with
  | refl P => exact ⟨[], _, _, rfl, A.isNeckComposite_nil P⟩
  | cons h hr _ ih =>
    obtain ⟨l, φ, ψ, rfl, h'⟩ := ih
    exact ⟨_, _, _, rfl, h'.cons h hr (A.isNeck _ _ _ _)⟩

/-- **Surgeries that fill as many spheres as there are make a retract**, by quotients of composites
of surgeries. -/
theorem LoopAction.exists_retract (h : T.IsNeckChain r k P Q) (h' : T.IsChain r k P M)
    (h2 : ∀ {X Y : C} (χ : X ⟶ Y), χ + χ = 0)
    (hM : ∀ L, ∃ L₁ ∈ (T.lower M).windings, ∃ L₂ ∈ (T.upper M).windings, ∃ N,
      L₁ + L₂ + (N + N) = L) :
    ∃ (G : T.obj Q ⟶ T.obj M) (G' : T.obj M ⟶ T.obj Q), G ≫ G' = 𝟙 (T.obj Q) ∧
      T.IsQuotient r G G' := by
  obtain ⟨l, φ, ψ, rfl, hn⟩ := h.exists_isNeckComposite A
  obtain ⟨l', Φ, Ψ, hl', hs⟩ := h'.exists_isComposite
  obtain ⟨G, G', rfl, rfl, hG⟩ := hn.exists_comp_eq_id hs hl'.symm h2 hM
  obtain ⟨e, he⟩ := hn.exists_section
  obtain ⟨p, hp⟩ := hn.exists_retraction
  exact ⟨G, G', hG, P, l, l', φ, ψ, hl'.symm, (SplitEpi.mk e he).epi, (SplitMono.mk p hp).mono,
    hn.isComposite, hs⟩

end FurtherProofs.FloerNaturality

end

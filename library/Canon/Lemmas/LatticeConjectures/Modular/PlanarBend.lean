import Canon.Lemmas.LatticeConjectures.Modular.PlanarAppend

/-!
# Words and junctions seen from the other end of a bundle

The other end of a bundle has the partners of its points in the reversed order and shows each
junction flipped. A chain is determined by its junctions.

## Main definitions

* `LatticeConjectures.Modular.mirrorWord`: the partners in the reversed order.
* `LatticeConjectures.Modular.stepFlipAt`: a junction seen at the partner of its point.

## Main results

* `LatticeConjectures.Modular.chain_ext`: chains with the same junctions are equal.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

/-- The partners of the points of a word in the reversed order. -/
def mirrorWord {α : Type*} (σ : α → α) : List α → List α
  | [] => []
  | a :: l => mirrorWord σ l ++ [σ a]

/-- The comparison of a concatenation with the product of the words is unitary. -/
theorem adjointHom_appendIso_inv {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    {α : Type*} (obj : α → T.Obj) : ∀ l₁ l₂ : List α,
    adjointHom (appendIso obj l₁ l₂).inv = (appendIso obj l₁ l₂).hom
  | [], l₂ => adjointHom_leftUnitor (wordObj obj l₂)
  | a :: l₁, l₂ => by
    rw [appendIso_cons_inv, appendIso_cons_hom, adjointHom_comp, adjointHom_whiskerLeft,
      adjointHom_appendIso_inv obj l₁ l₂]
    exact congrArg (_ ≫ ·) (isUnitaryIso_associator _ _ _)

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- A junction seen at the partner of its point. -/
def stepFlipAt (a : α) {g k : M} : Step T (pt a) g k ≃ Step T (pt (σ a)) k g :=
  stepFlip.trans (Equiv.cast (congrArg (fun p => Step T p k g) (hσ a).symm))

/-- A junction seen at the partner of its point is the flipped junction. -/
theorem junction_stepFlipAt (a : α) {g k : M} (φ : Step T (pt a) g k) :
    (⟨pt (σ a), k, g, stepFlipAt hσ a φ⟩ : Junction T) = Junction.flip ⟨pt a, g, k, φ⟩ := by
  have key : ∀ (q : M × Bool) (e : opposite (pt a) = q) (ψ : Step T (opposite (pt a)) k g),
      (⟨q, k, g, Equiv.cast (congrArg (fun p => Step T p k g) e) ψ⟩ : Junction T) =
        ⟨opposite (pt a), k, g, ψ⟩ := by
    rintro q rfl ψ
    rfl
  exact key _ (hσ a).symm (stepFlip φ)

variable [DecidableEq α]

/-- Chains with the same junctions are equal. -/
theorem chain_ext : ∀ {l : List α} {g h : M} (c c' : Chain T pt l g h), l.Nodup →
    (∀ x ∈ l, junctionAt c x = junctionAt c' x) → c = c'
  | [], _, _, _, _, _, _ => Subtype.ext rfl
  | a :: l, g, h, ⟨k, φ, c⟩, ⟨k', φ', c'⟩, hl, hj => by
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have h₁ := hj a List.mem_cons_self
    simp only [junctionAt, if_true] at h₁
    cases Option.some.inj h₁
    obtain rfl := chain_ext c c' hl' fun x hx => by
      have hne : x ≠ a := fun e => ha (e ▸ hx)
      have := hj x (List.mem_cons_of_mem _ hx)
      simpa [junctionAt, hne] using this
    rfl

end LatticeConjectures.Modular

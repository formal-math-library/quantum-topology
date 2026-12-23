import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsSpectral.HK.Family.LoweredParts

/-!
# Backward lifts along the arrows of the parts of an operator

The spaces over the operations may lift backwards only along some arrows of operations, for
instance those between the parts of a chain of operators.  This property passes to restrictions of
the chain, gives backward lifts of each of these arrows, and is implied by dependence on the
outputs alone for the arrows that lower parts.

See more: Lurie, *Higher topos theory*, 2.1.2.

## Main definitions and results

* `LanglandsTheory.LiftsBackwardsAlong`: backward lifts along arrows with a property.
* `LanglandsTheory.LiftsAlongParts`: along the arrows between the parts of a chain.
* `LanglandsTheory.liftsAlongLowering_of_outputs`, `LanglandsTheory.LiftsAlongParts.lowering`.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (lowerArrows lowerHom LiftsAlongOutputs)

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B W : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {n m : ℕ}

/-- Families of arrows of operations with a property lift backwards from their ends, constant in
the base and relative to any part where they are constant. -/
def LiftsBackwardsAlong (P : Arrow (Operation π) → Prop) : Prop :=
  ∀ ⦃C : SSet.{w}⦄ (θ : C ⟶ nerve (Arrow (Operation π))),
    (∀ c : C _⦋0⦌, P (nerveEquiv (θ.app _ c))) →
    ∀ (A : C.Subcomplex) (w : C ⟶ W), w ≫ ω = θ ≫ nerveMap Arrow.rightFunc →
      A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ = fst _ _ ≫ A.ι ≫ w ≫ ω →
        ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
          l ≫ ω = nerveArrowCylinder θ ∧ l ≫ β = fst _ _ ≫ w ≫ β

/-- The arrows of operations between the parts of a chain. -/
def IsPartArrow (σ : ComposableArrows O n) (a : Arrow (Operation π)) : Prop :=
  ∃ (x y : SubOperation π σ) (h : x ⟶ y), a = Arrow.mk ((SubOperation.toOperation σ).map h)

/-- The spaces over the operations lift backwards along the arrows between the parts of a
chain. -/
def LiftsAlongParts (σ : ComposableArrows O n) : Prop :=
  LiftsBackwardsAlong ω β (IsPartArrow σ)

variable {ω β} {σ : ComposableArrows O n}

/-- Lifts along fewer arrows. -/
theorem LiftsBackwardsAlong.mono {P Q : Arrow (Operation π) → Prop} (h : LiftsBackwardsAlong ω β P)
    (hPQ : ∀ a, Q a → P a) : LiftsBackwardsAlong ω β Q :=
  fun _ θ hθ => h θ fun c => hPQ _ (hθ c)

/-- Lifts along parts pass to restrictions of the chain. -/
theorem LiftsAlongParts.restrict (h : LiftsAlongParts ω β σ) (t : Fin (m + 1) →o Fin (n + 1)) :
    LiftsAlongParts ω β (σ.whiskerLeft t.monotone.functor) :=
  h.mono fun _ ⟨x, y, f, e⟩ => ⟨(SubOperation.restrict σ t).obj x,
    (SubOperation.restrict σ t).obj y, (SubOperation.restrict σ t).map f, e⟩

/-- Lifts along parts include lifts along the lowering of parts. -/
theorem LiftsAlongParts.lowering (h : LiftsAlongParts ω β σ) {g : Fin (n + 1) →o Fin (n + 1)}
    (hg : ∀ l, g l ≤ l) :
    LiftsBackwardsAlong ω β fun a => ∃ x : SubOperation π σ, a = (lowerArrows hg).obj x :=
  h.mono fun _ ⟨x, e⟩ => ⟨_, x, lowerHom hg x, e⟩

/-- Spaces that depend only on the outputs lift along the lowering of parts. -/
theorem liftsAlongLowering_of_outputs (h : LiftsAlongOutputs ω β)
    {g : Fin (n + 1) →o Fin (n + 1)} (hg : ∀ l, g l ≤ l) :
    LiftsBackwardsAlong ω β fun a => ∃ x : SubOperation π σ, a = (lowerArrows hg).obj x :=
  fun _ θ hθ => h θ fun c => by
    obtain ⟨x, hx⟩ := hθ c
    rw [hx]
    exact ⟨rfl, σ.map_id _⟩

/-- Lifts along parts give backward lifts of each arrow between parts. -/
theorem LiftsAlongParts.hasBackwardLifts (h : LiftsAlongParts ω β σ) {x y : SubOperation π σ}
    (f : x ⟶ y) : HasBackwardLifts ω β ((SubOperation.toOperation σ).map f) := by
  refine fun C u A v hv hA => h (u ≫ toArrow ((SubOperation.toOperation σ).map f)) (fun c => ?_)
    A v hv hA
  obtain ⟨i, hi⟩ : ∃ i, u.app _ c = SSet.stdSimplex.obj₀Equiv.symm i :=
    ⟨_, (SSet.stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
  change IsPartArrow σ (nerveEquiv ((toArrow ((SubOperation.toOperation σ).map f)).app _
    (u.app _ c)))
  rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl <;> rw [hi]
  · exact ⟨x, x, 𝟙 x, ((congrArg nerveEquiv (yonedaEquiv_symm_app_zero _)).trans rfl).trans
      (congrArg Arrow.mk ((SubOperation.toOperation σ).map_id x)).symm⟩
  · exact ⟨x, y, f, (congrArg nerveEquiv (yonedaEquiv_symm_app_one _)).trans rfl⟩

end LanglandsTheory

end

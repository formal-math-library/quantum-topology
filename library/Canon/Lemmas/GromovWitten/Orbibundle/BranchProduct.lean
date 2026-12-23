/-
Branch divisors of two equivariant maps, for an action by a scalar and its inverse.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.BranchEuler
import Canon.Lemmas.GromovWitten.Orbibundle.ProductEuler

/-!
# Branch divisors for a scalar and its inverse

Let two equivariant maps of orbibundles have branch divisors of their zeros.  The multiplicative
group acts on pairs of vectors: a scalar multiplies the first one by itself and the second one by
its inverse.  The Euler class of the two maps and the branch divisors, for this action, is the
product of the two Euler classes, the second one with the opposite parameter.

## Main definitions

* `GromovWitten.Orbibundle.IsInverseBranchEuler`: the Euler class for this action.

## Main results

* `GromovWitten.Orbibundle.isInverseBranchEuler_iff`: there is exactly one, the product.
-/

open AlgebraicTopology Polynomial Set StableMappingClass.Moduli StableMappingClass.Recon Topology

noncomputable section

namespace GromovWitten.Orbibundle

variable {B₀ B₁ : Type} [TopologicalSpace B₀] [TopologicalSpace B₁] [CompactSpace B₀] [Nonempty B₀]
  [CompactSpace B₁] [Nonempty B₁] {D₀ D₀' D₁ D₁' v₀ v₁ f₀ f₁ m r₀ r₁ : ℕ}
  {chart₀ : B₀ → OrbifoldChart D₀ B₀} {chart₀' : B₀ → OrbifoldChart D₀' B₀}
  {chart₁ : B₁ → OrbifoldChart D₁ B₁} {chart₁' : B₁ → OrbifoldChart D₁' B₁} {w₀ : Fin v₀ → ℕ}
  {w₀' : Fin f₀ → ℕ} {w₁ : Fin v₁ → ℕ} {w₁' : Fin f₁ → ℕ} {E₀ : Orbibundle chart₀ w₀}
  {F₀ : Orbibundle chart₀' w₀'} {E₁ : Orbibundle chart₁ w₁} {F₁ : Orbibundle chart₁' w₁'}
  {s₀ : C(E₀.Total, F₀.Total)} {s₁ : C(E₁.Total, F₁.Total)} {br₀ : E₀.Total → Multiset ℂ}
  {br₁ : E₁.Total → Multiset ℂ} (hm : 0 < m)

/-- The polynomial `c` is the **Euler class** of two equivariant maps and the branch divisors of
their zeros, when a scalar acts by itself on the vectors of the first orbibundle and by its inverse
on those of the second one: it is the Euler class of the two maps and any homogeneous functions `q₀`
and `q₁` which on the zeros are the power sums of the branch points. -/
def IsInverseBranchEuler (s₀ : C(E₀.Total, F₀.Total)) (s₁ : C(E₁.Total, F₁.Total)) (r₀ r₁ : ℕ)
    (br₀ : E₀.Total → Multiset ℂ) (br₁ : E₁.Total → Multiset ℂ)
    (c : (ComplexCohomology (B₀ × B₁))[X]) : Prop :=
  ∀ (q₀ : C(E₀.Total, Fin r₀ → ℂ)) (q₁ : C(E₁.Total, Fin r₁ → ℂ)),
    (∀ x, s₀ x ∈ range F₀.zero → ∀ l, q₀ x l = powerSum (l + 1) (br₀ x)) →
    (∀ x, s₁ x ∈ range F₁.zero → ∀ l, q₁ x l = powerSum (l + 1) (br₁ x)) →
    (∀ t x, q₀ (E₀.scale t x) = weightScale (branchWeight m r₀) t (q₀ x)) →
    (∀ t x, q₁ (E₁.scale t x) = weightScale (branchWeight m r₁) t (q₁ x)) →
      IsActionEuler (inverseAction E₀ E₁)
        (inverseAction (F₀.addTrivial (branchWeight m r₀) (branchWeight_pos hm))
          (F₁.addTrivial (branchWeight m r₁) (branchWeight_pos hm)))
        ((s₀.prodMk q₀).prodMap (s₁.prodMk q₁)) c

/-- **The Euler class for a scalar and its inverse** is the product of the Euler classes of the two
maps and their branch divisors, the second one with the opposite parameter. -/
theorem isInverseBranchEuler_iff [T2Space B₀] [T2Space B₁] (h₀ : IsBranchDivisor s₀ m r₀ br₀)
    (h₁ : IsBranchDivisor s₁ m r₁ br₁) {a₀ : (ComplexCohomology B₀)[X]}
    {a₁ : (ComplexCohomology B₁)[X]} (ha₀ : IsBranchEuler s₀ hm r₀ br₀ a₀)
    (ha₁ : IsBranchEuler s₁ hm r₁ br₁ a₁) {c : (ComplexCohomology (B₀ × B₁))[X]} :
    IsInverseBranchEuler hm s₀ s₁ r₀ r₁ br₀ br₁ c ↔
      c = a₀.map (ComplexCohomology.pullback .fst).toRingHom *
        (stretch B₁ (-1) a₁).map (ComplexCohomology.pullback .snd).toRingHom := by
  have key {q₀ : C(E₀.Total, Fin r₀ → ℂ)} {q₁ : C(E₁.Total, Fin r₁ → ℂ)} (hq₀) (hq₁) (hs₀) (hs₁) :=
    (ha₀ q₀ hq₀ hs₀).prod_inverse (ha₁ q₁ hq₁ hs₁) (fun _ => h₀.mem_range_zero hm hq₀)
      fun _ => h₁.mem_range_zero hm hq₁
  constructor
  · intro h
    obtain ⟨q₀, hq₀, hs₀⟩ := h₀.exists_extension hm
    obtain ⟨q₁, hq₁, hs₁⟩ := h₁.exists_extension hm
    exact (h q₀ q₁ hq₀ hq₁ hs₀ hs₁).unique (key hq₀ hq₁ hs₀ hs₁)
  · rintro rfl q₀ q₁ hq₀ hq₁ hs₀ hs₁
    exact key hq₀ hq₁ hs₀ hs₁

end GromovWitten.Orbibundle

/-
The Euler class of a product of two equivariant maps.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ActionProduct

/-!
# The Euler class of a product of maps

Let `H₀` and `H₁` be equivariant maps of orbibundles, each zero on the zero section alone.  The
multiplicative group also acts on pairs of vectors: a scalar `t` multiplies the first one by `t` and
the second one by its inverse.  For this action the Euler class of `H₀` and `H₁` together is the
product of the Euler class of `H₀` and that of `H₁` with the opposite parameter.

## Main definitions

* `GromovWitten.Orbibundle.inverseAction`: the action by a scalar and its inverse.

## Main results

* `GromovWitten.Orbibundle.IsActionEuler.prod`: the Euler class of a product of maps.
* `GromovWitten.Orbibundle.IsMapEuler.prod_inverse`: the Euler class for a scalar and its inverse.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {B₀ B₁ : Type} [TopologicalSpace B₀] [TopologicalSpace B₁] [CompactSpace B₀] [Nonempty B₀]
  [CompactSpace B₁] [Nonempty B₁] {D₀ D₀' D₁ D₁' v₀ v₁ f₀ f₁ : ℕ}
  {chart₀ : B₀ → OrbifoldChart D₀ B₀} {chart₀' : B₀ → OrbifoldChart D₀' B₀}
  {chart₁ : B₁ → OrbifoldChart D₁ B₁} {chart₁' : B₁ → OrbifoldChart D₁' B₁} {w₀ : Fin v₀ → ℕ}
  {w₀' : Fin f₀ → ℕ} {w₁ : Fin v₁ → ℕ} {w₁' : Fin f₁ → ℕ} {E₀ : Orbibundle chart₀ w₀}
  {F₀ : Orbibundle chart₀' w₀'} {E₁ : Orbibundle chart₁ w₁} {F₁ : Orbibundle chart₁' w₁'}
  {ρ₀ : LinearAction E₀} {σ₀ : LinearAction F₀} {ρ₁ : LinearAction E₁} {σ₁ : LinearAction F₁}
  {H₀ : C(E₀.Total, F₀.Total)} {H₁ : C(E₁.Total, F₁.Total)} {a₀ : (ComplexCohomology B₀)[X]}
  {a₁ : (ComplexCohomology B₁)[X]}

/-- **The Euler class of a product of maps** is the product of the Euler classes. -/
theorem IsActionEuler.prod (h₀ : IsActionEuler ρ₀ σ₀ H₀ a₀) (h₁ : IsActionEuler ρ₁ σ₁ H₁ a₁) :
    IsActionEuler (ρ₀.prod ρ₁) (σ₀.prod σ₁) (H₀.prodMap H₁)
      (a₀.map (ComplexCohomology.pullback .fst).toRingHom *
        a₁.map (ComplexCohomology.pullback .snd).toRingHom) := by
  obtain ⟨z₀, s₀, m₀⟩ := h₀
  obtain ⟨z₁, s₁, m₁⟩ := h₁
  have hz : ∀ x : E₀.Total × E₁.Total, H₀.prodMap H₁ x ∈ range (F₀.prod F₁).zero →
      x ∈ range (E₀.prod E₁).zero := by
    rintro x ⟨c, hc⟩
    obtain ⟨a, ha⟩ := z₀ x.1 ⟨c.1, congrArg Prod.fst hc⟩
    obtain ⟨b, hb⟩ := z₁ x.2 ⟨c.2, congrArg Prod.snd hc⟩
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hs : ∀ t x, H₀.prodMap H₁ ((ρ₀.prod ρ₁).act t x) = (σ₀.prod σ₁).act t (H₀.prodMap H₁ x) :=
    fun t x => Prod.ext (s₀ t x.1) (s₁ t x.2)
  refine ⟨hz, hs, ?_⟩
  let G := homotopyQuotientMap (P := (ρ₀.prod ρ₁).Space) (P' := (σ₀.prod σ₁).Space) id
    (H₀.prodMap H₁) fun t x => hs (t ()) x
  have M₀ := m₀.map (ρ₀.fstMap ρ₁) (mapsTo_preimage _ _) (π' := (ρ₀.prod ρ₁).borelProj)
    (g := stillMap .fst) (homotopyQuotient_ext fun _ => rfl)
  have M₁ := m₁.map (ρ₀.sndMap ρ₁) (mapsTo_preimage _ _) (π' := (ρ₀.prod ρ₁).borelProj)
    (g := stillMap .snd) (homotopyQuotient_ext fun _ => rfl)
  rw [toPolynomial_pullback_stillMap] at M₀ M₁
  have hG₀ : MapsTo G (ρ₀.fstNonzero ρ₁) (σ₀.fstNonzero σ₁) := fun z hz => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact mapsTo_compl_borelZero z₀ s₀ hz
  have hG₁ : MapsTo G (ρ₀.sndNonzero ρ₁) (σ₀.sndNonzero σ₁) := fun z hz => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact mapsTo_compl_borelZero z₁ s₁ hz
  have hcup := (σ₀.isCup_thomCochain σ₁).map G hG₀ hG₁
  rw [singularCochainMap_comm (f' := ρ₀.fstMap ρ₁) (g' := homotopyQuotientMap (P := ρ₀.Space)
      (P' := σ₀.Space) id H₀ fun t x => s₀ (t ()) x)
        (by exact homotopyQuotient_ext fun _ => rfl),
    singularCochainMap_comm (f' := ρ₀.sndMap ρ₁) (g' := homotopyQuotientMap (P := ρ₁.Space)
      (P' := σ₁.Space) id H₁ fun t x => s₁ (t ()) x)
        (by exact homotopyQuotient_ext fun _ => rfl)] at hcup
  exact M₀.mul M₁ (ρ₀.isOpen_compl_borelZero.preimage (map_continuous _))
    (ρ₁.isOpen_compl_borelZero.preimage (map_continuous _)) (ρ₀.union_nonzero ρ₁)
    (map_mem_relativeCocycles (mapsTo_preimage _ _) ρ₀.thomCochain_mem)
    (map_mem_relativeCocycles (mapsTo_preimage _ _) ρ₁.thomCochain_mem)
    (map_mem_relativeCocycles (mapsTo_preimage _ _)
      (map_mem_relativeCocycles (mapsTo_compl_borelZero z₁ s₁) σ₁.thomCochain_mem)) rfl rfl
    (ρ₀.prod ρ₁).thomCochain_mem.1
    (map_mem_relativeCocycles (mapsTo_compl_borelZero hz hs) (σ₀.prod σ₁).thomCochain_mem).1
    (ρ₀.isCup_thomCochain ρ₁) hcup

/-- The action on pairs of vectors by **a scalar and its inverse**. -/
def inverseAction (E₀ : Orbibundle chart₀ w₀) (E₁ : Orbibundle chart₁ w₁) :
    LinearAction (E₀.prod E₁) :=
  E₀.scaleAction.prod (E₁.scaleAction.pow (-1))

/-- **The Euler class for a scalar and its inverse** is the product of the Euler class of the first
map and that of the second one with the opposite parameter. -/
theorem IsMapEuler.prod_inverse (h₀ : IsMapEuler E₀ F₀ H₀ a₀) (h₁ : IsMapEuler E₁ F₁ H₁ a₁)
    (z₀ : ∀ x, H₀ x ∈ range F₀.zero → x ∈ range E₀.zero)
    (z₁ : ∀ x, H₁ x ∈ range F₁.zero → x ∈ range E₁.zero) :
    IsActionEuler (inverseAction E₀ E₁) (inverseAction F₀ F₁) (H₀.prodMap H₁)
      (a₀.map (ComplexCohomology.pullback .fst).toRingHom *
        (stretch B₁ (-1) a₁).map (ComplexCohomology.pullback .snd).toRingHom) := by
  have h := (h₀.isActionEuler z₀).prod ((h₁.isActionEuler z₁).pow (-1))
  rwa [Int.cast_neg, Int.cast_one] at h

end GromovWitten.Orbibundle

import Canon.Lemmas.HQFT.Cover.Finite
import Canon.Lemmas.HQFT.Cover.Isotopy
import Canon.Lemmas.HQFT.Cover.Tensor
import Canon.Lemmas.HQFT.Cover.Natural
import Canon.Lemmas.HQFT.Cover.Disjoint
import Canon.Lemmas.HQFT.Cover.Gluing
import Canon.Lemmas.HQFT.Cover.Cylinder
import Canon.Lemmas.HQFT.Cover.Homotopy

/-!
# The homotopy quantum field theory that counts lifts through a covering map

For a covering map `p : E → X` with finite fibres, the free modules on the lifts of the
characteristic maps of X-manifolds through `p` form a homotopy quantum field theory with target
`X`: an X-homeomorphism transports lifts, and an X-cobordism `W` sends a lift on its incoming base
to the sum of the outgoing restrictions of the lifts on `W` that extend it.

For the double cover of the circle the module of a circle depends on the class of its loop
(`Canon.Lemmas.HQFT.Cover.Double`).

## Main definitions

* `HQFT.Model.coverHQFT p hp hfin K`: the theory of lifts through `p`.
-/

open scoped TensorProduct

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- The homotopy quantum field theory with target `X` that counts the lifts through a covering map
`p : E → X` with finite fibres: the module of an X-manifold is the free module on the lifts of its
characteristic map, and the homomorphism of an X-cobordism `W` sends the basis vector of a lift on
the incoming base to the sum of the basis vectors of the outgoing restrictions of the lifts on `W`
that extend it. -/
def coverHQFT (p : C(E, X)) (hp : IsCoveringMap p) (hfin : ∀ y, Finite (p ⁻¹' {y})) (K : Type w)
    [CommRing K] : HQFT.{0} X x n K where
  space M := ModuleCat.of K (CoverSpace p K M)
  act f := coverAct p K f
  τ W := coverTau p K W
  projective M := inferInstanceAs (Module.Projective K (CoverSpace p K M))
  finite M :=
    haveI := finite_lifts_manifold hp hfin M
    inferInstanceAs (Module.Finite K (CoverSpace p K M))
  act_comp f g h hfg := coverAct_trans p K f g h hfg
  act_isotopic f g h := coverAct_eq_of_isotopic hp K f g h
  tensorIso D := coverTensorIso p K D
  tensorIso_natural D D' f g h hi hj := coverTensorIso_natural D D' f g h hi hj
  tensorIso_swap D D' hi hj := coverTensorIso_swap D D' hi hj
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ := coverTensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃
  unitIso M h := coverUnitIso p K M h
  tensorIso_unit_right D hN e he := coverTensorIso_unit_right D hN e he
  tensorIso_unit_left D hM e he := coverTensorIso_unit_left D hM e he
  τ_natural F := coverTau_natural K F
  τ_disjointUnion {W₁ W₂ _} D :=
    haveI := finite_lifts_cobordism hp hfin W₁
    haveI := finite_lifts_cobordism hp hfin W₂
    coverTau_disjointUnion K D
  τ_gluing {W₀ W₁ _} f G :=
    haveI := finite_lifts_cobordism hp hfin W₀
    haveI := finite_lifts_cobordism hp hfin W₁
    coverTau_gluing K f G
  τ_cylinder C := coverTau_cylinder hp K C
  τ_homotopy W g h₀ h₁ hrel e₀ e₁ he₀ he₁ := coverTau_homotopy hp K W g h₀ h₁ hrel e₀ e₁ he₀ he₁

end HQFT.Model

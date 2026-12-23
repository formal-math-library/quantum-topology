/-
Charts of an obstruction theory at fixed points, and their virtual classes.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ActionProduct
import Canon.Lemmas.GromovWitten.Orbibundle.PowerQuotient
import Canon.Lemmas.GromovWitten.VirtualClass.FixedForm

/-!
# Charts of an obstruction theory

Let the multiplicative group act on a space `M` of objects with finite groups of automorphisms, and
let the orbifold `B` parametrise fixed points of `M`.  A chart of an obstruction theory at `B`
consists of a bundle `E` of deformations, a bundle `O` of obstructions and an equivariant section
`s` of `O` over the total space of `E`.  The objects near `B` are the zeros of `s`.  The virtual
class of the chart is the localised top Chern class of `s`: the cap product of the fundamental class
of `E` with the pull-back of the Thom class of `O` by `s`.

## Main definitions

* `GromovWitten.ObstructionChart`: the charts.
* `GromovWitten.ObstructionChart.HasClass`: the virtual class of a chart.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {M B : Type} [TopologicalSpace M] [MulAction (Unit → ℂˣ) M] [TopologicalSpace B] {D : ℕ}

/-- A **chart of an obstruction theory** at the points `i b` of the space `M`, where `b` runs
through the orbifold `B`.  The object that belongs to a point `x` of `M` has `aut x` automorphisms.

The objects near these points are the zeros of a section of a bundle of obstructions over the total
space of a bundle of deformations.  The multiplicative group acts on both bundles, by linear maps of
the fibres, the section is equivariant, and the unit circle fixes only the zero vectors.  The zeros
are an étale cover of an open part of `M`: every object has as many preimages as the cover has
sheets, when objects and preimages are counted with one over the number of their automorphisms.

The section is a part of the chart and gives the zeros their multiplicities.  The space `M` alone
does not determine them: the same space has charts of several obstruction theories. -/
structure ObstructionChart (aut : M → ℕ) (chart : B → OrbifoldChart D B) (i : C(B, M)) where
  /-- The dimension of the spaces of deformations. -/
  rank : ℕ
  /-- The weights of the coordinates of the deformations. -/
  weight : Fin rank → ℕ
  /-- The deformations. -/
  deformations : Orbibundle chart weight
  /-- The action on the deformations. -/
  action : deformations.LinearAction
  eq_zero_of_act : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → action.act t x = x) → x ∈ range deformations.zero
  /-- The dimension of the spaces of obstructions. -/
  obstructionRank : ℕ
  /-- The weights of the coordinates of the obstructions. -/
  obstructionWeight : Fin obstructionRank → ℕ
  /-- The obstructions. -/
  obstructions : Orbibundle chart obstructionWeight
  /-- The action on the obstructions. -/
  obstructionAction : obstructions.LinearAction
  /-- The section of the obstructions. -/
  toFun : C(deformations.Total, obstructions.Total)
  proj_toFun : ∀ x, obstructions.proj (toFun x) = deformations.proj x
  toFun_act : ∀ t x, toFun (action.act t x) = obstructionAction.act t (toFun x)
  /-- The zeros of the section near the zero vectors. -/
  domain : SubMulAction (Unit → ℂˣ) action.Space
  zero_mem : ∀ b, deformations.zero b ∈ domain
  exists_isOpen : ∃ U : Set deformations.Total, IsOpen U ∧
    ∀ x, x ∈ domain ↔ x ∈ U ∧ toFun x ∈ range obstructions.zero
  /-- The object of a zero. -/
  toSpace : C(domain, M)
  isOpenMap_toSpace : IsOpenMap toSpace
  toSpace_zero : ∀ b, toSpace ⟨deformations.zero b, zero_mem b⟩ = i b
  /-- The scalars act on the objects by this power. -/
  power : ℕ
  power_pos : 0 < power
  toSpace_smul : ∀ (t : Unit → ℂˣ) x, toSpace (t • x) = t ^ power • toSpace x
  /-- The number of sheets. -/
  degree : ℕ
  degree_pos : 0 < degree
  finsum_div_stabilizerCard : ∀ x, ∑ᶠ y ∈ toSpace ⁻¹' {toSpace x},
    (aut (toSpace x) : ℚ) / deformations.stabilizerCard y.1 = degree

namespace ObstructionChart

variable {aut : M → ℕ} {chart : B → OrbifoldChart D B} {i : C(B, M)}
  (K : ObstructionChart aut chart i)

/-- The section on the homotopy quotients. -/
def borelMap : C(HomotopyQuotient Unit K.action.Space, HomotopyQuotient Unit
    K.obstructionAction.Space) :=
  homotopyQuotientMap (P := K.action.Space) (P' := K.obstructionAction.Space) id K.toFun
    fun t x => K.toFun_act (t ()) x

/-- The part of the homotopy quotient where the section is not zero. -/
def nonzeros : Set (HomotopyQuotient Unit K.action.Space) :=
  K.borelMap ⁻¹' (range K.obstructionAction.borelZero)ᶜ

/-- The zeros of the section as deformations, on the homotopy quotients. -/
def borelInclusion : C(HomotopyQuotient Unit K.domain, HomotopyQuotient Unit K.action.Space) :=
  homotopyQuotientMap id (subInclusion K.domain) (subInclusion_smul K.domain)

/-- The zeros of the section as objects, on the homotopy quotients. -/
def borelToSpace : C(HomotopyQuotient Unit K.domain, HomotopyQuotient Unit M) :=
  powerQuotientMap K.power K.toSpace K.toSpace_smul

variable [CompactSpace B] [T2Space B] [Nonempty B] {weight : B → ℕ}

/-- The linear form `c` on the equivariant cohomology of `M` **is the virtual class of the chart**
on the open part of `M` that the chart describes: the cap product of the fundamental class of the
deformations with the pull-back of the Thom class of the obstructions.

Let `x` be a class with closed support in this part of `M`: it vanishes on an open set `U` which
covers the rest of `M`.  Let a class `w` of the deformations agree with it on the zeros of the
section, where the support of `w` consists of the points over the support of `x`.  The product of
`w` with the pull-back of the Thom class of the obstructions has its support at these points.  When
it is the product of a class `b` of the base with the Thom class of the deformations, its integral
over the deformations is the integral of `b` over the base, and the value of `c` at `x` is this
integral divided by the number of sheets. -/
def HasClass (hB : IsOrbifoldAtlas weight chart)
    (c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[T;T⁻¹]) : Prop :=
  ∀ {k l : ℕ} (x : singularCocyclesB ℂ (HomotopyQuotient Unit M) ℂ k)
    (w : singularCochain (HomotopyQuotient Unit K.action.Space) ℂ k)
    (b : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ l)
    (U : Set (HomotopyQuotient Unit M)) (S : Set (HomotopyQuotient Unit K.action.Space)),
    k + 2 * K.obstructionRank = l + 2 * K.rank →
    IsOpen U → U ∪ range K.borelToSpace = univ → x.1 ∈ relativeCochains ℂ _ ℂ U k →
    IsOpen S → (S ∪ K.nonzeros)ᶜ = K.borelInclusion '' (K.borelToSpace ⁻¹' U)ᶜ →
    w ∈ relativeCocycles ℂ _ ℂ S k →
    singularCochainMap ℂ ℂ k K.borelInclusion w - singularCochainMap ℂ ℂ k K.borelToSpace x.1 ∈
      relativeCoboundaries ℂ _ ℂ (K.borelToSpace ⁻¹' U) k →
    IsCup S K.nonzeros w (singularCochainMap ℂ ℂ (2 * K.obstructionRank) K.borelMap
        K.obstructionAction.thomCochain)
      (cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * K.rank) (k + 2 * K.obstructionRank)
        (singularCochainMap ℂ ℂ l K.action.borelProj b.1) K.action.thomCochain) →
    ∃ p : ℂ[X], c (ComplexCohomology.of k (Submodule.Quotient.mk x)) = p.toLaurent ∧
      p.comp (C (K.power : ℂ) * X) = (K.degree : ℂ)⁻¹ • coeffForm hB.integral
        (toPolynomial B (ComplexCohomology.of l (Submodule.Quotient.mk b)))

end ObstructionChart

end GromovWitten

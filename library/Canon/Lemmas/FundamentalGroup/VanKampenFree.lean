/-
The Seifert-van Kampen theorem for a simply connected intersection: a free product.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The fundamental group of a union over a simply connected intersection

Let a space `X` be the union of two open path-connected subsets `U` and `V` whose intersection is
path-connected with trivial fundamental group.  The Seifert-van Kampen theorem
(`FundamentalGroup.existsUnique_monoidHom_of_isOpen_union`) then has no compatibility condition:
every pair of homomorphisms from the groups of `U` and of `V` extends in exactly one way to the
group of `X`.  So the group of `X` is the free product of the groups of `U` and `V`.

## Main results

* `FundamentalGroup.existsUnique_monoidHom_of_isOpen_union_of_subsingleton`: the universal
  property without compatibility condition.
* `FundamentalGroup.exists_coprod_mulEquiv_of_isOpen_union`: an isomorphism of the free product
  of the groups of `U` and `V` onto the group of `X` that restricts to the maps induced by the
  inclusions.
* `Monoid.Coprod.card_monoidHom`: a free product `M ∗ N` has as many homomorphisms to a monoid as
  there are pairs of homomorphisms from `M` and from `N`.
-/

open Set

namespace Monoid.Coprod

/-- The number of homomorphisms from a free product `M ∗ N` to a monoid `P` is the product of
the numbers of homomorphisms from `M` and from `N`; this holds for the natural numbers given by
`Nat.card`, which are zero for infinite sets. -/
theorem card_monoidHom (M N P : Type*) [Monoid M] [Monoid N] [Monoid P] :
    Nat.card (Monoid.Coprod M N →* P) = Nat.card (M →* P) * Nat.card (N →* P) := by
  rw [← Nat.card_prod]
  exact Nat.card_congr liftEquiv.symm

end Monoid.Coprod

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {U V : Set X} {x₀ : X}

/-- **The Seifert-van Kampen theorem over a simply connected intersection.**  Let the space `X`
be the union of two open path-connected subsets `U` and `V` whose intersection is path-connected
and has trivial fundamental group at a point `x₀`.  Two homomorphisms from the fundamental groups
of `U` and of `V` at `x₀` to a group `H` extend in exactly one way to a homomorphism from the
fundamental group of `X`. -/
theorem existsUnique_monoidHom_of_isOpen_union_of_subsingleton {H : Type*} [Group H]
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    (h1 : Subsingleton (FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀U, hx₀V⟩))
    (f : FundamentalGroup U ⟨x₀, hx₀U⟩ →* H) (g : FundamentalGroup V ⟨x₀, hx₀V⟩ →* H) :
    ∃! h : FundamentalGroup X x₀ →* H,
      h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩) = f ∧
        h.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀V⟩) = g :=
  existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc hx₀U hx₀V f g fun c => by
    have hc : c = 1 := Subsingleton.elim c 1
    subst hc
    exact ((congrArg f (map_one _)).trans (map_one f)).trans
      ((congrArg g (map_one _)).trans (map_one g)).symm

/-- **The group of a union over a simply connected intersection is a free product.**  Let the
space `X` be the union of two open path-connected subsets `U` and `V` whose intersection is
path-connected and has trivial fundamental group at a point `x₀`.  There is an isomorphism of the
free product of the fundamental groups of `U` and `V` at `x₀` onto the fundamental group of `X`
which on the two factors is the map induced by the inclusion. -/
theorem exists_coprod_mulEquiv_of_isOpen_union
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) (hUc : IsPathConnected U)
    (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V)) (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    (h1 : Subsingleton (FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀U, hx₀V⟩)) :
    ∃ e : Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀U⟩) (FundamentalGroup V ⟨x₀, hx₀V⟩) ≃*
        FundamentalGroup X x₀,
      e.toMonoidHom.comp Monoid.Coprod.inl =
          FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩ ∧
        e.toMonoidHom.comp Monoid.Coprod.inr =
          FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀V⟩ := by
  set iU : FundamentalGroup U ⟨x₀, hx₀U⟩ →* FundamentalGroup X x₀ :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀U⟩ with hiU
  set iV : FundamentalGroup V ⟨x₀, hx₀V⟩ →* FundamentalGroup X x₀ :=
    FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hx₀V⟩ with hiV
  obtain ⟨k, ⟨hkU, hkV⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union_of_subsingleton
    (H := Monoid.Coprod (FundamentalGroup U ⟨x₀, hx₀U⟩) (FundamentalGroup V ⟨x₀, hx₀V⟩))
    hU hV hUV hUc hVc hUVc hx₀U hx₀V h1 Monoid.Coprod.inl Monoid.Coprod.inr
  obtain ⟨h₀, -, huniq⟩ := existsUnique_monoidHom_of_isOpen_union_of_subsingleton hU hV hUV
    hUc hVc hUVc hx₀U hx₀V h1 iU iV
  have h₁ : k.comp (Monoid.Coprod.lift iU iV) = MonoidHom.id _ := by
    refine Monoid.Coprod.hom_ext ?_ ?_
    · rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inl, MonoidHom.id_comp]
      exact hkU
    · rw [MonoidHom.comp_assoc, Monoid.Coprod.lift_comp_inr, MonoidHom.id_comp]
      exact hkV
  have h₂ : (Monoid.Coprod.lift iU iV).comp k = MonoidHom.id _ := by
    have e1 := huniq ((Monoid.Coprod.lift iU iV).comp k) ⟨by
      rw [MonoidHom.comp_assoc, hkU]
      exact Monoid.Coprod.lift_comp_inl iU iV, by
      rw [MonoidHom.comp_assoc, hkV]
      exact Monoid.Coprod.lift_comp_inr iU iV⟩
    have e2 := huniq (MonoidHom.id _) ⟨MonoidHom.id_comp _, MonoidHom.id_comp _⟩
    rw [e1, e2]
  exact ⟨MonoidHom.toMulEquiv (Monoid.Coprod.lift iU iV) k h₁ h₂, rfl, rfl⟩

end FundamentalGroup

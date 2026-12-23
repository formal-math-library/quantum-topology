import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Lemmas.Bicategory.CounitUnique
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction

/-!
# The adjunction of a braiding

In a symmetric monoidal bicategory each component of the braiding is left adjoint to that of the
inverse braiding. Carried along the syllepsis this is the adjunction between a braiding and the
opposite one whose unit is the syllepsis.

## Main results

* `Published3.Links.BraidingAdjunction.ofIsoRight_bAdjunction`
-/

universe w v u

open CategoryTheory Bicategory

namespace Published3.Links.BraidingAdjunction

variable {B : Type*} [Bicategory B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- An adjunction between given 1-cells is determined by its counit. -/
theorem adjunction_ext {adj adj' : f ⊣ g} (h : adj.counit = adj'.counit) : adj = adj' := by
  refine Adjunction.ext (adj.homEquiv₁.injective ?_) h
  have e : ∀ t : f ⊣ g, t.counit = adj.counit →
      adj.homEquiv₁ t.unit = (ρ_ g).hom := fun t ht => by
    have := t.right_triangle
    rw [ht] at this
    simpa [rightZigzag, bicategoricalComp, Adjunction.homEquiv₁_apply] using
      congrArg (· ≫ (λ_ g).hom) this
  rw [e adj rfl, e adj' h.symm]

variable (M : SymMonBicat.{w, v, u})

/-- The adjunction between two components of the braiding and of its inverse, carried along the
syllepsis, is the adjunction between opposite braidings. -/
theorem ofIsoRight_bAdjunction (a b : M.carrier) :
    letI := Canon.Bridge.symMonData M
    Canon.BicatAdjunction.ofIsoRight (M.symmetric.braiding.bAdjunction a b)
      (M.symmetric.syllepsis.app b a).symm = Canon.BicatAdjunction.braiding a b := by
  have e : M.symmetric.syllepsis.fullTwistIso b a =
      adjointifyCounit (M.symmetric.syllepsis.fullTwistIso a b).symm
        (M.symmetric.syllepsis.fullTwistIso b a) :=
    counit_eq_of_leftZigzagIso_eq (M.symmetric.syllepsis.fullTwistIso a b).symm
      (Iso.ext (M.symmetric.symmetric a b))
      (Bicategory.Equivalence.mkOfAdjointifyCounit _ _).left_triangle
  exact adjunction_ext (congrArg Iso.hom e)

end Published3.Links.BraidingAdjunction

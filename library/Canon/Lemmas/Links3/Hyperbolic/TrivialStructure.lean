/-
Hyperbolic 3-space as the quotient of itself by the trivial group.
-/
import Canon.Hyperbolic.Manifold
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Hyperbolic 3-space as a hyperbolic manifold

Hyperbolic 3-space is its own orbit space under the trivial group, with the identity as the covering
projection.

## Main definition

* `Hyperbolic.trivialStructure`: this complete hyperbolic structure.
-/

open MeasureTheory

namespace Hyperbolic

/-- Hyperbolic 3-space with the complete hyperbolic structure of the trivial group. -/
noncomputable def trivialStructure : CompleteStructure UpperHalfSpace where
  Γ := ⊥
  free _ hg _ _ := Subgroup.mem_bot.1 hg
  properlyDiscontinuous _ _ := (Set.finite_singleton 1).subset fun _ hg => Subgroup.mem_bot.1 hg.1
  homeomorph :=
    { toFun := Quotient.mk _
      invFun := Quotient.lift id fun a b h => by
        obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 h
        exact DFunLike.congr_fun (Subgroup.mem_bot.1 g.2) b
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨p⟩
        rfl
      continuous_toFun := continuous_quotient_mk'
      continuous_invFun := continuous_id.quotient_lift _ }

/-- The covering projection is the identity. -/
theorem trivialStructure_proj (p : UpperHalfSpace) : trivialStructure.proj p = p := rfl

/-- All of hyperbolic space is a fundamental domain of the trivial group. -/
theorem isFundamentalDomain_trivialStructure :
    IsFundamentalDomain trivialStructure.Γ (Set.univ : Set UpperHalfSpace) :=
  ⟨nullMeasurableSet_univ, ae_of_all _ fun _ => ⟨1, trivial⟩, fun a b hab => absurd (Subtype.ext
    ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)) hab⟩

end Hyperbolic

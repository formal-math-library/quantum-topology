/-
Representatives of the points of the covering space attached to an action of the loops.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths

/-!
# Points of the covering space attached to an action of the loops

The library's `ActionCover X x₀ F` is the quotient of the product of the universal cover of `X`
with a set `F`, on which the loops at `x₀` act, by the diagonal action.

* `Published2.ActionCover.mk_eq_mk_iff`: two pairs have the same class exactly when a loop carries
  one to the other.
-/

universe u v

namespace Published2.ActionCover

variable {X : Type u} [TopologicalSpace X] {x₀ : X} {F : Type v}
  [MulAction (FundamentalGroup.Concat X x₀) F]

/-- Two pairs of a point of the universal cover and an element of `F` have the same class in the
covering space attached to the action on `F` exactly when a loop carries one pair to the other. -/
theorem mk_eq_mk_iff (a b : UniversalCover X x₀ × F) :
    Quot.mk (_root_.ActionCover.Rel X x₀ F) a = Quot.mk (_root_.ActionCover.Rel X x₀ F) b ↔
      ∃ c : FundamentalGroup.Concat X x₀, b = (UniversalCover.loopTrans c a.1, c • a.2) := by
  let _ := UniversalCover.mulAction x₀
  refine ⟨fun h => ?_, fun h => Quot.sound h⟩
  have heq : Equivalence (_root_.ActionCover.Rel X x₀ F) := by
    refine ⟨fun a => ⟨1, (one_smul (FundamentalGroup.Concat X x₀) a).symm⟩, ?_, ?_⟩
    · rintro a _ ⟨c, rfl⟩
      exact ⟨c⁻¹, (inv_smul_smul c a).symm⟩
    · rintro a _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨d * c, (mul_smul d c a).symm⟩
  exact heq.eqvGen_iff.mp (Quot.eqvGen_exact h)

end Published2.ActionCover

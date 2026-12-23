import Canon.Lemmas.FundamentalGroup.Circle
import Mathlib.Analysis.Convex.Contractible

/-!
# A loop in the circle that is not null-homotopic

A path in the circle is freely homotopic to every constant path, but a loop need not be so with
fixed end points.
-/

open unitInterval

namespace Published2.RelativeLifting

/-- There is a loop in the circle that is not null-homotopic. -/
theorem exists_loop_not_homotopic_refl :
    ∃ p : Path (1 : Circle) 1, ¬ p.Homotopic (.refl 1) := by
  by_contra! h
  have h1 (x : FundamentalGroup Circle 1) : x = 1 := by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
    exact Path.Homotopic.Quotient.eq.2 (h p)
  exact absurd ((Circle.fundamentalGroupEquiv 1).symm.injective
    ((h1 _).trans (h1 ((Circle.fundamentalGroupEquiv 1).symm 1)).symm) :
      Multiplicative.ofAdd (1 : ℤ) = 1) (by decide)

/-- Every map from the interval to a path connected space is homotopic to every constant map. -/
theorem homotopic_const {Z : Type*} [TopologicalSpace Z] [PathConnectedSpace Z] (f : C(I, Z)) (z : Z) :
    f.Homotopic (.const I z) := by
  have : ContractibleSpace I := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨y, hy⟩ := (id_nullhomotopic I).comp_right f
  exact hy.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y z))

end Published2.RelativeLifting

import Canon.Lemmas.RelativeCohomology.Basic

/-!
# Points and pairs of points

The relative cohomology of a pair `(X, S)` vanishes when `S` is all of `X`.  For a discrete
space `X` with two points `a ≠ b`, the zero-dimensional sphere, the cohomology relative to `a`
is the coefficient module in degree `0`, by evaluation at `b`, and vanishes in the other
degrees, by excision of `a` and the cohomology of a point.  Relative to the empty subset the
cohomology of a nonempty space in degree `0` is not zero.

## Main results

*
  `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.subsingleton_empty_of_subsingleton`.
  -/

universe u v w

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The cohomology of a space with at most one point, relative to the empty set, vanishes in
positive degrees. -/
theorem relativeCohomology.subsingleton_empty_of_subsingleton [Subsingleton X] {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (relativeCohomology R X A ∅ n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := TopCat.subsingleton_toSSet_obj (X := X) (op ⦋m + 1⦌)
  refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
  have hc : singularCoboundary R X A (m + 1) φ = 0 := hφ.2
  rw [mem_relativeCoboundaries_succ_iff]
  by_cases hm : Even m
  · refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext τ
    have := congrFun hc ((TopCat.toSSet.obj (TopCat.of X)).σ 0 τ)
    rw [singularCoboundary_apply_of_subsingleton, if_neg (by simpa [Nat.even_add_one] using hm)]
      at this
    rw [Pi.zero_apply] at this ⊢
    rw [← this]
    exact congrArg _ (Subsingleton.elim _ _)
  · refine ⟨fun ρ => φ ((TopCat.toSSet.obj (TopCat.of X)).σ 0 ρ),
      LinearMap.mem_ker.2 (singularCochainMap_restrict_empty R m _), ?_⟩
    funext τ
    rw [singularCoboundary_apply_of_subsingleton, if_neg hm]
    exact congrArg _ (Subsingleton.elim _ _)

end FurtherProofs.DInvariant.AlgebraicTopology

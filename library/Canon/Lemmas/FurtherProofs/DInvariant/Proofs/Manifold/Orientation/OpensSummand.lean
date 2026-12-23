import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# The summands of a disjoint union as open subsets

The image of `M` in the disjoint union `M ⊕ M'` of two manifolds is an open subset, and with
its structure of an open subset it is diffeomorphic to `M`; the diffeomorphism carries an
orientation `o` of `M` to the restriction of `o.sum o'`.  The same holds for `M'`.

## Main definitions

* `Manifold.opensRangeInl M M'`, `Manifold.opensRangeInr M M'`: the two summands, as open
  subsets of `M ⊕ M'`.
* `Manifold.diffeomorphOpensRangeInl I M M'`, `Manifold.diffeomorphOpensRangeInr I M M'`:
  the smooth diffeomorphisms from `M` and from `M'` onto them.

## Main results

* `FurtherProofs.DInvariant.Manifold.Orientation.Preserves.of_subtype_val_comp`: a map to an open
  subset preserves orientation for the restricted orientation when its composition with the
  inclusion does. -/

open scoped Manifold Topology ContDiff

open Module

namespace FurtherProofs.DInvariant.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N]

/-- A differentiable map `f` to an open subset `U` of `M` preserves orientation, for the
restriction to `U` of an orientation of `M`, when its composition with the inclusion of `U`
preserves orientation. -/
theorem Orientation.Preserves.of_subtype_val_comp [IsManifold I 1 M] [IsManifold I 1 N]
    {oN : Manifold.Orientation I N} {o : Manifold.Orientation I M} {U : TopologicalSpace.Opens M} {f
        : N → U}
    (hf : MDifferentiable I I f) (h : oN.Preserves o (Subtype.val ∘ f)) :
    oN.Preserves (o.restrictOpens U) f := by
  rw [Orientation.preserves_iff] at h ⊢
  intro x
  obtain ⟨A, hA, hAo⟩ := h x
  refine ⟨A, fun v => ?_, hAo⟩
  have hval : MDifferentiableAt I I (Subtype.val : U → M) (f x) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hc : mfderiv I I (Subtype.val ∘ f) x = mfderiv I I f x := by
    rw [mfderiv_comp x hval (hf x), mfderiv_opens_subtype_val]
    exact ContinuousLinearMap.id_comp _
  exact (hA v).trans (congrArg (fun L => L v) hc)

end FurtherProofs.DInvariant.Manifold

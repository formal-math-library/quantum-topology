import Canon.Bridge.Proofs.BHMV.Maslov
import Canon.Bridge.Proofs.BHMV.SumCopy
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Other.Proofs.TQFT.BordismReversal

/-!
# Weighted bordisms are extended bordisms

`Canon.WeightedBordism S T` and the official `BordismB.ExtendedBordismB M N` are both an oriented
bordism of two surfaces with Lagrangian subspaces, with collars of its ends, and an integer. They
differ in the model of a 3-manifold with boundary, `ℝ² × [0, ∞)` or the half-space of dimension
three, and in the order of the two factors of a collar. Changing the model twice gives the charts
back, so the two types are in bijection, with the same points, collars and weights; the bijection
respects gluings, disjoint unions and reversals.

## Main results

* `Published2.Links.ExtendedBordism.bordismEquiv`: bordisms of closed oriented surfaces.
* `Published2.Links.ExtendedBordism.weightedEquiv`: `Canon.WeightedBordism` is the official
  notion.
* `Published2.Links.ExtendedBordism.weightedEquiv_isGluing`: the composite is the gluing.
* `Published2.Links.ExtendedBordism.weightedEquiv_sum`: `Canon.WeightedBordism.sum` is the official
  disjoint union.
* `Published2.Links.ExtendedBordism.weightedEquiv_reverse`: `Canon.WeightedBordism.reverse` is the
  official reversal.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace Published2.Links.ExtendedBordism

/-- Changing the model space of a manifold along a homeomorphism and back gives the same charts. -/
theorem chartedSpace_symm {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] (e : H ≃ₜ H')
    (M : Type*) [TopologicalSpace M] [c : ChartedSpace H M]
    (h : ∀ x : M, chartAt H x x ∈ e.toOpenPartialHomeomorph.source)
    (h' : ∀ x : Manifold.ModelChange e.toOpenPartialHomeomorph M h,
      chartAt H' x x ∈ e.symm.toOpenPartialHomeomorph.source) :
    (Manifold.ModelChange.instChartedSpace e.symm.toOpenPartialHomeomorph
      (Manifold.ModelChange e.toOpenPartialHomeomorph M h) h' : ChartedSpace H M) = c := by
  have key : ∀ f : OpenPartialHomeomorph M H,
      (f ≫ₕ e.toOpenPartialHomeomorph) ≫ₕ e.symm.toOpenPartialHomeomorph = f := fun f => by
    rw [OpenPartialHomeomorph.trans_assoc, ← Homeomorph.trans_toOpenPartialHomeomorph]
    simp
  refine ChartedSpace.ext ?_ (funext fun x => key _)
  show (fun f => f ≫ₕ e.symm.toOpenPartialHomeomorph) ''
      ((fun f : OpenPartialHomeomorph M H => f ≫ₕ e.toOpenPartialHomeomorph) '' atlas H M) =
      atlas H M
  rw [← image_comp]
  exact (image_congr fun f _ => key f).trans (image_id' _)

section Bordism

variable {S T : ClosedOrientedManifold 2}

/-- Two official bordisms are equal when their spaces, charts and collars are and the identity
preserves the orientations. -/
theorem bordismB_eq {W W' : BordismB S T} (h : W.carrier = W'.carrier)
    (ht : W.topologicalSpace ≍ W'.topologicalSpace) (hc : W.chartedSpace ≍ W'.chartedSpace)
    (ho : W.orientation.Preserves W'.orientation (cast h)) (hi : W.inCollar ≍ W'.inCollar)
    (he : W.outCollar ≍ W'.outCollar) : W = W' := by
  cases W with | mk C o i e _ _ _ _ _ _ _ _ =>
  cases W' with | mk C' o' i' e' _ _ _ _ _ _ _ _ =>
  dsimp only at h ht hc hi he ho
  subst h
  cases ht
  cases hc
  cases hi
  cases he
  obtain rfl : o = o' := Manifold.Orientation.eq_of_preserves_id ho
  rfl

/-- Two bordisms are equal when their spaces, charts and collars are and the identity preserves the
orientations. -/
theorem bordism_eq {X Y : Canon.ClosedOrientedManifold 2} {W W' : Canon.Bordism X Y}
    (h : W.carrier = W'.carrier) (ht : W.topologicalSpace ≍ W'.topologicalSpace)
    (hc : W.chartedSpace ≍ W'.chartedSpace)
    (ho : Canon.IsOrientationPreserving W.orientation W'.orientation (cast h))
    (hi : W.inCollar ≍ W'.inCollar) (he : W.outCollar ≍ W'.outCollar) : W = W' := by
  cases W with | mk C o i e _ _ _ _ _ _ _ _ =>
  cases W' with | mk C' o' i' e' _ _ _ _ _ _ _ _ =>
  dsimp only at h ht hc hi he ho
  subst h
  cases ht
  cases hc
  cases hi
  cases he
  obtain rfl : o = o' := Manifold.Orientation.otherEquiv.symm.injective
    (Manifold.Orientation.eq_of_preserves_id
      ((Manifold.Orientation.preserves_ofOther_iff o o' id).2 ho))
  rfl

/-- An official bordism, changed into the other model and back, is the same. -/
theorem ofOther_toOther (W : BordismB S T) : BordismB.ofOther W.toOther = W :=
  bordismB_eq rfl HEq.rfl (heq_of_eq (chartedSpace_symm collarHomeomorph.symm W.carrier _ _))
    (fun x => ((Manifold.ModelChange.preserves_equiv_symm (contMDiffOn_collarHomeomorph_symm 1)
        (contMDiffOn_collarHomeomorph_symm_symm 1) W.orientation) _).comp
      ((Manifold.ModelChange.preserves_equiv_symm
        (Manifold.contMDiffOn_euclideanProdHalfSpace collarCoords collarCoords_inr_zero 1 _)
        (Manifold.contMDiffOn_euclideanProdHalfSpace_symm collarCoords collarCoords_inr_zero 1 _)
        (Manifold.Orientation.ofOther W.toOther.orientation)) x)
      (W.toOtherDiffeomorph.symm.mdifferentiable (by simp) _)
      ((ofOtherDiffeomorph W.toOther).symm.mdifferentiable (by simp) _)) HEq.rfl HEq.rfl

/-- A bordism, changed into the official model and back, is the same. -/
theorem toOther_ofOther (W : Canon.Bordism S.toOther T.toOther) :
    (BordismB.ofOther W).toOther = W :=
  (bordism_eq (W := W) (W' := (BordismB.ofOther W).toOther) rfl HEq.rfl
    (heq_of_eq (chartedSpace_symm collarHomeomorph W.carrier _ _).symm)
    (isOrientationPreserving_roundTrip W) HEq.rfl HEq.rfl).symm

variable (S T) in
/-- Bordisms of closed oriented surfaces, over the half-space of dimension three and over
`ℝ² × [0, ∞)`, are the same: same points, same collars. -/
def bordismEquiv : BordismB S T ≃ Canon.Bordism S.toOther T.toOther where
  toFun := BordismB.toOther
  invFun := BordismB.ofOther
  left_inv := ofOther_toOther
  right_inv := toOther_ofOther

/-- The reversed bordism is the same in both models. -/
theorem toOther_reverse (W : BordismB S T) : W.reverse.toOther = W.toOther.reverse := by
  refine bordism_eq (W := W.reverse.toOther) (W' := W.toOther.reverse) rfl HEq.rfl HEq.rfl ?_
    HEq.rfl HEq.rfl
  have ho : (OverCollarModel.orientation W.carrier (-W.orientation)).toOther =
      -(OverCollarModel.orientation W.carrier W.orientation).toOther := by
    rw [OverCollarModel.orientation, Manifold.ModelChange.orientation_neg,
      Manifold.Orientation.toOther_neg]
  show Canon.IsOrientationPreserving
    (OverCollarModel.orientation W.carrier (-W.orientation)).toOther
    (-(OverCollarModel.orientation W.carrier W.orientation).toOther) id
  rw [ho]
  exact Canon.isOrientationPreserving_id _

end Bordism

variable {M N P M' N' : BordismB.ExtendedSurface}

variable (M N) in
/-- **Weighted bordisms are extended bordisms**: `Canon.WeightedBordism` between two surfaces with
Lagrangian subspaces is the official `BordismB.ExtendedBordismB`, with the same points, collars and
weight. Every surface with a Lagrangian subspace of the other kind is `M.toOther` for one official
extended surface `M`. -/
def weightedEquiv : ExtendedBordismB M N ≃ Canon.WeightedBordism M.toOther N.toOther where
  toFun W := W.toOtherWeighted
  invFun W := ⟨BordismB.ofOther W.bordism, W.weight⟩
  left_inv W := congrArg (ExtendedBordismB.mk · W.weight) (ofOther_toOther W.toBordismB)
  right_inv W := congrArg (Canon.WeightedBordism.mk · W.weight) (toOther_ofOther W.bordism)

/-- The composite of two weighted bordisms is the official gluing: the weights are equal and the
bordisms are equivalent. -/
theorem weightedEquiv_isGluing {W₁ : ExtendedBordismB M N} {W₂ : ExtendedBordismB N P}
    {X : ExtendedBordismB M P} {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    ((weightedEquiv M N W₁).comp (weightedEquiv N P W₂)).weight = (weightedEquiv M P X).weight ∧
      ((weightedEquiv M N W₁).comp (weightedEquiv N P W₂)).bordism.IsEquivalent
        (weightedEquiv M P X).bordism := by
  obtain ⟨φ, hφ, hin, hout, -, -⟩ := h.1.exists_toOtherDiffeomorph
  exact ⟨h.weight_eq_other.symm, φ, hφ, hin, hout⟩

/-- **The disjoint union of two weighted bordisms** is the official one: the weights are equal, and
an orientation-preserving diffeomorphism carries each collar to the collar. -/
theorem weightedEquiv_sum (W : ExtendedBordismB M N) (W' : ExtendedBordismB M' N') :
    (weightedEquiv _ _ (W.sum W')).weight =
        ((weightedEquiv M N W).sum (weightedEquiv M' N' W')).weight ∧
      ∃ φ : (weightedEquiv _ _ (W.sum W')).bordism.carrier
          ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯
            ((weightedEquiv M N W).sum (weightedEquiv M' N' W')).bordism.carrier,
        Canon.IsOrientationPreserving (weightedEquiv _ _ (W.sum W')).bordism.orientation
          ((weightedEquiv M N W).sum (weightedEquiv M' N' W')).bordism.orientation φ ∧
        (∀ p, φ ((weightedEquiv _ _ (W.sum W')).bordism.inCollar p) =
          ((weightedEquiv M N W).sum (weightedEquiv M' N' W')).bordism.inCollar p) ∧
        ∀ p, φ ((weightedEquiv _ _ (W.sum W')).bordism.outCollar p) =
          ((weightedEquiv M N W).sum (weightedEquiv M' N' W')).bordism.outCollar p :=
  ⟨rfl, W.toBordismB.sumCopyDiffeomorph W'.toBordismB,
    W.toBordismB.isOrientationPreserving_sumCopyDiffeomorph W'.toBordismB,
    W.toBordismB.sumCopyDiffeomorph_inCollar W'.toBordismB,
    W.toBordismB.sumCopyDiffeomorph_outCollar W'.toBordismB⟩

/-- **The reversed weighted bordism** is the official one. -/
theorem weightedEquiv_reverse (W : ExtendedBordismB M N) :
    weightedEquiv N M W.reverse = (weightedEquiv M N W).reverse :=
  congrArg (Canon.WeightedBordism.mk · (-W.weight)) (toOther_reverse W.toBordismB)

end Published2.Links.ExtendedBordism

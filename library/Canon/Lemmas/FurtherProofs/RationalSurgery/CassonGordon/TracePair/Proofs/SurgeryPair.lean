/-
Two surgeries on one belt with a diffeomorphism between them.
-/
import Canon.Lemmas.CassonGordon.TracePair.DeckLift
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.OrientedEnd
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.TwoFillingsSignature

/-!
# Two diffeomorphic surgeries on one belt

Let two surgeries of slopes `p / q` and `p / q'` on one belt have first homology of order `p`.  A
diffeomorphism between them lifts to the cover surfaces; if it preserves the orientations which
come from the exterior, the two fillings glue to a closed oriented manifold without defect, so
`s(q, p) = s(q', p)`.

## Main results

* `Knot.CassonGordon.Belt.Coordinates.exists_matching`.
* `Knot.CassonGordon.Collar.dedekindSum_eq_of_coordinates`.
-/

open Set Function Topology Manifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.Knot.CassonGordon.SquareSurface (coordOrientation)

namespace Belt

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {p : ℕ} [NeZero p] {β : Belt N}

/-- The projection of the cover of the exterior. -/
def coverProj (y : ↥(β.coverExterior p)) : ↥β.exterior := ⟨y.1.proj, y.2⟩

/-- It is a local diffeomorphism. -/
theorem isLocalDiffeomorph_coverProj :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (coverProj (p := p) (β := β)) := fun y =>
  Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val β.exterior _)
    (IsLocalDiffeomorphAt.comp (𝓡 3) N (g := RootSpace.proj)
      (Manifold.isLocalDiffeomorph_subtype_val (β.coverExterior p) y)
      (RootSpace.isLocalDiffeomorph_proj _))
    ((RootSpace.continuous_proj.comp continuous_subtype_val).subtype_mk _).continuousAt

namespace Coordinates

variable [CompactSpace N] [PreconnectedSpace ↥β.exterior] {q q' : ℤ} {M M' : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']

/-- **A diffeomorphism of two surgeries lifts to a matching of the cover surfaces.** -/
theorem exists_matching (D : β.Coordinates p q M) (D' : β.Coordinates p q' M')
    (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M')
    (hM : ∀ x : M, Nat.card (Abelianization (FundamentalGroup M x)) = p)
    (hM' : ∀ x : M', Nat.card (Abelianization (FundamentalGroup M' x)) = p) :
    ∃ μ : Collar.Matching p q q' β, ∀ y, D'.coverMap (μ.homeo y) = g (D.coverMap y) := by
  have hpc : ∀ r : ℤ, PathConnectedSpace (β.Surface p r) := fun r => by
    have := β.preconnectedSpace_surface p r
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (β.Surface p r)
    exact pathConnectedSpace_iff_connectedSpace.2 ⟨inferInstance⟩
  have := hpc q
  have := hpc q'
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (β.Surface p q)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) (β.Surface p q')
  have hG : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  obtain ⟨H, a, ha, hH, hsmul⟩ := exists_deckLift D.isQuotientCoveringMap_coverMap
    D'.isQuotientCoveringMap_coverMap g.toHomeomorph (fun x => (hM x).trans hG.symm)
    (fun x => (hM' x).trans hG.symm)
  refine ⟨⟨H, fun y => ?_, a, ha, hsmul⟩, hH⟩
  exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (D'.isLocalDiffeomorph_coverMap (H y))
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      ((D.isLocalDiffeomorph_coverMap y).comp (𝓡 3) M' (g.isLocalDiffeomorph _))
      (Filter.Eventually.of_forall fun z => (hH z).symm))
    H.continuous.continuousAt

end Coordinates

end Belt

namespace Collar

open FurtherProofs.RationalSurgery.Knot.CassonGordon.Belt (coverProj isLocalDiffeomorph_coverProj)
open FurtherProofs.RationalSurgery.CassonGordon (Twist)

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [IsManifold (𝓡 4) 1 W] {p : ℕ} [NeZero p] {β : Belt N}
  [PreconnectedSpace ↥β.exterior] {q q' : ℤ} {M M' : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']

/-- **Equal Dedekind sums from two diffeomorphic surgeries on one belt.** -/
theorem dedekindSum_eq_of_coordinates [Fact (1 < p)] (col : Collar β W)
    (oW : Manifold.Orientation (𝓡 4) W)
    (D : β.Coordinates p q M) (D' : β.Coordinates p q' M')
    {oExt : Manifold.Orientation (𝓡 3) ↥β.exterior} {oM : Manifold.Orientation (𝓡 3) M}
    {oM' : Manifold.Orientation (𝓡 3) M'} (ho : oExt.Preserves oM D.outer)
    (ho' : oExt.Preserves oM' D'.outer) (g : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (hg : oM.Preserves oM' g)
    (hM : ∀ x : M, Nat.card (Abelianization (FundamentalGroup M x)) = p)
    (hM' : ∀ x : M', Nat.card (Abelianization (FundamentalGroup M' x)) = p) :
    dedekindSum q p = dedekindSum q' p := by
  obtain ⟨μ, hμ⟩ := D.exists_matching D' g hM hM'
  have hp := isLocalDiffeomorph_coverProj (p := p) (β := β)
  have hpb : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) (coverProj (p := p) (β := β)) y) := fun y =>
    ((hp y).mfderivToContinuousLinearEquiv (by simp)).bijective
  let oE := oExt.comap (coverProj (p := p)) (hp.contMDiff.of_le (by simp)) hpb
  have hb : ∀ {r : ℤ} {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
      [IsManifold (𝓡 3) 1 P] (E : β.Coordinates p r P) (oP : Manifold.Orientation (𝓡 3) P),
      oExt.Preserves oP E.outer → ∃ oL : Manifold.Orientation (𝓡 3) (β.Surface p r),
        oL.Preserves oP E.coverMap ∧ oE.Preserves oL (β.turning p r).inr := by
    intro r P _ _ _ E oP hE
    have hl := E.isLocalDiffeomorph_coverMap
    refine ⟨oP.comap E.coverMap (hl.contMDiff.of_le (by simp))
      (fun y => ((hl y).mfderivToContinuousLinearEquiv (by simp)).bijective),
      Orientation.preserves_comap oP _ _ _, fun y => ?_⟩
    refine Orientation.PreservesAt.of_comp_left (Orientation.preserves_comap oP _ _ _ _)
      ((Orientation.PreservesAt.comp (g := E.outer) (f := coverProj) (hE _)
        (Orientation.preserves_comap oExt _ _ _ y)
        ((E.isLocalDiffeomorph_outer _).contMDiffAt.mdifferentiableAt (by simp))
        ((hp y).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z => (E.coverMap_inr z).symm))
      ((hl _).contMDiffAt.mdifferentiableAt (by simp))
      ((OpenGluing.contMDiff_inr (β.isSmooth_turning p r)).mdifferentiable (by simp) y)
  obtain ⟨oL, hoL, hL⟩ := hb D oM ho
  obtain ⟨oL', hoL', hL'⟩ := hb D' oM' ho'
  have hH : oL.Preserves oL' μ.homeo := fun y =>
    Orientation.PreservesAt.of_comp_left (hoL' _)
      ((Orientation.PreservesAt.comp (g := g) (f := D.coverMap) (hg _) (hoL y)
        ((g.mdifferentiable (by simp)) _)
        ((D.isLocalDiffeomorph_coverMap y).contMDiffAt.mdifferentiableAt (by simp))
        ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => (hμ z).symm))
      ((D'.isLocalDiffeomorph_coverMap _).contMDiffAt.mdifferentiableAt (by simp))
      ((μ.isLocalDiffeomorph y).contMDiffAt.mdifferentiableAt (by simp))
  obtain ⟨oC, hC, hG⟩ := col.exists_coverOrientation p oW
  obtain ⟨oF, hl, hr, hgF⟩ := col.exists_filledOrientation p q (hC q) hG
  obtain ⟨oF', hl', hr', hgF'⟩ := col.exists_filledOrientation p q' (hC q') hG
  have key : ∀ (c : Manifold.Orientation (𝓡 4) (RootSpace p col.angle))
      (f : Manifold.Orientation (𝓡 4) (col.Filled p q))
      (f' : Manifold.Orientation (𝓡 4) (col.Filled p q')),
      c.Preserves f (col.handle p q).inr → c.Preserves f' (col.handle p q').inr →
      (oE.prod lineOrientation).Preserves c (col.shiftedLift p) →
      ∃ o : Manifold.Orientation (𝓡 4) (μ.Glued col), f.Preserves o (μ.gluing col).inl ∧
        (-(show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from f')).Preserves o
          (μ.gluing col).inr := by
    intro c f f' hf hf' hS
    have : IsManifold (𝓡 4) 1 (CassonGordon.glueEnds
        (col.isCylinderEnd_coverEnd p q).isOpenEmbedding
        (μ.isCylinderEnd_secondEnd col).isOpenEmbedding).Space :=
      (inferInstance : IsManifold (𝓡 4) 1 (μ.Glued col))
    refine exists_orientation_glueEnds (ha := (col.isCylinderEnd_coverEnd p q).isOpenEmbedding)
      (hb := (μ.isCylinderEnd_secondEnd col).isOpenEmbedding) (oL := oL)
      (col.isLocalDiffeomorph_coverEnd p q)
      (μ.isLocalDiffeomorph_secondEnd col) (col.preserves_coverEnd p q hL hf hS) ?_
    intro x
    exact Orientation.PreservesAt.comp (o'' := f') (g := col.coverEnd p q')
      (f := Prod.map μ.homeo (id : ℝ → ℝ)) (col.preserves_coverEnd p q' hL' hf' hS _)
      (Orientation.PreservesAt.prodMap (hH x.1) (Orientation.preservesAt_id _ x.2)
        ((μ.isLocalDiffeomorph x.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      ((col.isLocalDiffeomorph_coverEnd p q' _).contMDiffAt.mdifferentiableAt (by simp))
      (((μ.isLocalDiffeomorph x.1).contMDiffAt.mdifferentiableAt (by simp)).prodMap
        mdifferentiableAt_id)
  obtain ⟨o, hol, hor⟩ : ∃ o : Manifold.Orientation (𝓡 4) (μ.Glued col),
      oF.Preserves o (μ.gluing col).inl ∧
        (-(show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from oF')).Preserves o
          (μ.gluing col).inr := by
    rcases col.preserves_shiftedLift_or_neg p oE oC with hS | hS
    · exact key oC oF oF' hr hr' hS
    · obtain ⟨o, h₁, h₂⟩ := key (-oC) (-oF) (-oF') (Orientation.preserves_neg_neg_iff.2 hr)
        (Orientation.preserves_neg_neg_iff.2 hr') hS
      refine ⟨-o, ?_, ?_⟩
      · have h := Orientation.preserves_neg_neg_iff.2 h₁
        rwa [Orientation.neg_neg] at h
      · exact Orientation.preserves_neg_neg_iff.1 (by rw [Orientation.neg_neg o]; exact h₂)
  have hor' : (show Manifold.Orientation (𝓡 4) (Twist μ.twist (col.Filled p q')) from oF').Preserves
      (-o) (μ.gluing col).inr := by
    have h := Orientation.preserves_neg_neg_iff.2 hor
    rwa [Orientation.neg_neg] at h
  have hsmul := μ.preserves_smul_glued col hol hor hgF hgF'
  have hdl := (OpenGluing.contMDiff_inl (μ.isSmooth_gluing col)).mdifferentiable (by simp)
  have hdr := (OpenGluing.contMDiff_inr (μ.isSmooth_gluing col)).mdifferentiable (by simp)
  have h₁ : oC.Preserves o (μ.coverCopy col true) := fun y =>
    Orientation.PreservesAt.comp (g := (μ.gluing col).inl) (f := (col.handle p q).inr)
      (hol _) (hr y) (hdl _)
      ((OpenGluing.contMDiff_inr (col.isSmooth_handle p q)).mdifferentiable (by simp) y)
  have h₂ : oC.Preserves (-o) (μ.coverCopy col false) := fun y =>
    Orientation.PreservesAt.comp (o' := oF') (g := fun z : col.Filled p q' => (μ.gluing col).inr z)
      (f := (col.handle p q').inr)
      (hor' _) (hr' y) (hdr _)
      ((OpenGluing.contMDiff_inr (col.isSmooth_handle p q')).mdifferentiable (by simp) y)
  have hct : (Orientation.ofModel (𝓡 4) coordOrientation).PreservesAt o (μ.cornerMap col true) 0 :=
    Orientation.PreservesAt.comp (g := (μ.gluing col).inl) (f := (col.handle p q).inl)
      (hol _) (hl 0) (hdl _)
      ((OpenGluing.contMDiff_inl (col.isSmooth_handle p q)).mdifferentiable (by simp) 0)
  have hcf : (Orientation.ofModel (𝓡 4) (-coordOrientation)).PreservesAt o
      (μ.cornerMap col false) 0 := by
    rw [← Orientation.neg_ofModel, Orientation.preservesAt_neg_left_iff]
    exact Orientation.PreservesAt.comp (o' := oF')
      (g := fun z : col.Filled p q' => (μ.gluing col).inr z)
      (f := (col.handle p q').inl)
      (hor' _) (hl' 0) (hdr _)
      ((OpenGluing.contMDiff_inl (col.isSmooth_handle p q')).mdifferentiable (by simp) 0)
  have hO : IsOrientation fun (z : singularChain (μ.Glued col) 4) x => IsLocalCycleAt o z x :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have := Fintype.ofFinite (⊤ : Subgroup (Multiplicative (ZMod p)))
  obtain ⟨hs, hf⟩ := μ.signatureOn_glued_eq_zero col hO hsmul h₁ h₂
  have hq : IsUnit (((-q : ℤ)) : ZMod p) := by
    rw [Int.cast_neg]
    exact D.isUnit_cast.neg
  have hq' : IsUnit (((-q' : ℤ)) : ZMod p) := by
    rw [Int.cast_neg]
    exact D'.isUnit_cast.neg
  have h := dedekindSum_eq_of_corners hq hq' μ.bijective (μ.corners col)
    (μ.isCornerAction_corners col D.isUnit_cast D'.isUnit_cast) (μ.contMDiff_smul_glued col)
    hsmul (μ.preservesAt_cornerChart col true hct) (μ.preservesAt_cornerChart col false hcf)
    hO hs hf
  rw [dedekindSum_neg, dedekindSum_neg] at h
  exact neg_injective h

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon

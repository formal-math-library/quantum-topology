/-
The orientation of a diffeomorphism of starts that keeps a parametrisation positive.
-/
import Canon.Lemmas.Bordism.EndsBoundary
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CentreOrientation
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.HomeomorphDifferential
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves

/-!
# Orientation of a diffeomorphism of starts

Let two bordisms have empty ends and let `q` be a diffeomorphism of their starts.  If a
parametrisation of the first start and its composite with `q` both parametrise the boundary
preserving orientation, then `q` preserves orientation.

## Main results

* `FloerTheory.BorderedSides.preservesOrientationAt_of_isBoundary`: the parametrisation preserves
  the orientation of a surface which is the oriented boundary.
* `FloerTheory.BorderedSides.preserves_of_preservesBoundaryOrientation`: `q` preserves orientation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric Module BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

/-- A map from the plane to a surface does not preserve an orientation and its opposite. -/
private theorem not_preservesOrientationAt_neg {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {φ : ℂ → S} {z : ℂ}
    (h : Surface.PreservesOrientationAt o φ z) : ¬ Surface.PreservesOrientationAt (-o) φ z := by
  intro h'
  refine BordismPresentation.not_preservesOrientationAt_conj h ?_
  obtain ⟨B, hB, hd⟩ := h'
  suffices ∀ p, p = φ z → ∃ A : ℂ ≃ₗ[ℝ] TangentSpace (𝓡 2) p,
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) p)
          ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
          (_root_.Orientation.map (Fin 2) A Complex.orientation) = o.toFun p ∧
        IsOrientationPreservingAt
          (fun w => A.symm (extChartAt (𝓡 2) p (φ (conj w)))) (conj z) from
    this _ (congrArg φ (Complex.conj_conj z))
  rintro _ rfl
  refine ⟨Complex.conjAe.toLinearEquiv.trans B, ?_, ?_⟩
  · have hc : _root_.Orientation.map (Fin 2) Complex.conjAe.toLinearEquiv Complex.orientation =
        -Complex.orientation :=
      (_root_.Orientation.map_eq_neg_iff_det_neg _ _
        (by simp [Complex.finrank_real_complex])).2
        (show LinearMap.det Complex.conjAe.toLinearMap < 0 by
          rw [Complex.det_conjAe]; norm_num)
    have ht : _root_.Orientation.map (Fin 2) (Complex.conjAe.toLinearEquiv.trans B)
          Complex.orientation =
        _root_.Orientation.map (Fin 2) B
          (_root_.Orientation.map (Fin 2) Complex.conjAe.toLinearEquiv Complex.orientation) := by
      induction Complex.orientation using Module.Ray.ind with | h v hv =>
      rfl
    rw [ht, hc, _root_.Orientation.map_neg, _root_.Orientation.reindex_neg, hB]
    exact _root_.neg_neg (o.toFun (φ z))
  · refine (hd.conj Complex.conjCLE).congr (Eventually.of_forall fun w => ?_)
    simp [show Complex.conjCLE.symm w = conj w from rfl]
    rfl

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A parametrisation of a surface which is the oriented boundary preserves the orientation of
the surface at the centre, if it preserves the boundary orientation. -/
theorem preservesOrientationAt_of_isBoundary {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanHalfSpace 3) Y]
    [IsManifold (𝓡∂ 3) ∞ Y] {oS : Manifold.Orientation (𝓡 2) S}
    {o : Manifold.Orientation (𝓡∂ 3) Y} {i : S → Y} (ho : oS.IsBoundary i o)
    (hi : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ i) (ψ : Z.Surface ≃ₜ S)
    (h : PreservesBoundaryOrientation Z o fun x => i (ψ x)) :
    Surface.PreservesOrientationAt oS (fun z => ψ (Z.planePoint z)) 0 := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 Y
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 Y
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.isManifold_boundary 3 Y
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs o
  let β : S ≃ₜ (𝓡∂ 3).boundary Y := ho.2.1.toHomeomorph.trans (Homeomorph.setCongr ho.2.2.1)
  have hβ : ∀ x, (β x : Y) = i x := fun _ => rfl
  have hβs : ContMDiff (𝓡 2) (𝓡 2) ∞ β := fun x =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) hcs).2 (hi x)
  have hp : oS.HomeomorphPreserves oB β :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => (hβs x).mdifferentiableAt (by simp)) fun x _ =>
      ho.preservesAt_of_comp_eventuallyEq hoB (π := id) mdifferentiableAt_id
        (o.preservesAt_id _) ((hβs x).mdifferentiableAt (by simp))
        (Eventually.of_forall fun _ => rfl)
  have hsign : Surface.PreservesOrientationAt oB (fun z => β (ψ (Z.planePoint z))) 0 :=
    (preservesBoundaryOrientation_iff hcs hoB (ψ.trans β)).1 h
  have h' := hsign.comp_homeomorph ((β.continuous.comp ψ.continuous).continuousAt.comp
      (Z.continuousOn_planePoint.continuousAt (closedBall_mem_nhds 0 one_pos)))
    (hp.symm_of_isInteriorPoint fun _ _ => BoundarylessManifold.isInteriorPoint)
  exact h'.congr (Eventually.of_forall fun z => β.symm_apply_apply _)

/-- The start with the opposite orientation is the boundary, when the end is empty. -/
private theorem isBoundary_inEnd_neg {M N : BordismB.ClosedOrientedManifold 2} [IsEmpty N.carrier]
    (W : BordismB M N) : (-M.orientation).IsBoundary W.inEnd W.orientation :=
  W.isBoundary_sumElim_ends.comp_of_preserves ContMDiff.inl Topology.IsEmbedding.inl
    (Sum.forall.2 ⟨fun x => ⟨x, rfl⟩, isEmptyElim⟩)
    (Manifold.Orientation.preserves_inl _ _)

/-- **A diffeomorphism of starts which keeps a parametrisation of the boundary positive preserves
orientation.** -/
theorem preserves_of_preservesBoundaryOrientation {M₀ N₀ M N : BordismB.ClosedOrientedManifold 2}
    {W₀ : BordismB M₀ N₀} {W : BordismB M N} [IsEmpty N₀.carrier] [IsEmpty N.carrier]
    [PreconnectedSpace M₀.carrier] (ψ : Z.Surface ≃ₜ M₀.carrier)
    (q : M₀.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M.carrier)
    (h₀ : PreservesBoundaryOrientation Z W₀.orientation
      fun x => W₀.inCollar (Manifold.halfLineMk 0, ψ x))
    (h : PreservesBoundaryOrientation Z W.orientation
      fun x => W.inCollar (Manifold.halfLineMk 0, q (ψ x))) :
    M₀.orientation.Preserves M.orientation q := by
  refine (M₀.orientation.preserves_or_neg_of_diffeomorph M.orientation q).resolve_right
    fun hrev => ?_
  have hneg := preservesOrientationAt_of_isBoundary (isBoundary_inEnd_neg W₀)
    W₀.contMDiff_inEnd ψ h₀
  have hpos := preservesOrientationAt_of_isBoundary
    ((isBoundary_inEnd_neg W).comp_of_preserves (q.contMDiff.of_le (by simp))
      q.toHomeomorph.isEmbedding q.surjective hrev)
    (W.contMDiff_inEnd.comp q.contMDiff) ψ h
  exact not_preservesOrientationAt_neg hpos hneg

end FloerTheory.BorderedSides

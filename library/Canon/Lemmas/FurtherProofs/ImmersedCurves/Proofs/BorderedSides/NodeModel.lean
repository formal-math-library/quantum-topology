/-
The node of a diagram: a height on a bordism with the diagram at its middle level.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.CoreDisc
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.LandedWitness
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodeExact
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodeOrientation
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodePlaced
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SpokeParam
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.BorderedSides.NodeHeight
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.BorderedSides.NodeRepresents
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.BorderedSides.ShadowTorus
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.Existence

/-!
# The node of a diagram

Every diagram over a pointed matched circle of genus one, with its arcs leaving at the middle
angles, is the middle level of a height on a bordism with a parametrised start which it
represents, and at that level it is placed exactly.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedSides.Proofs.NodeModel`, over fewer files.

## Main results

* `FloerTheory.BorderedSides.exists_node`.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric BorderedFloer Canon
open FloerTheory.BorderedSides

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- The inverse of the chart at the puncture is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_endChart_symm (H : AnalyticBorderedDiagram Z) {z : ℂ}
    (hz : z ∈ H.endChart.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ H.endChart.symm z :=
  ⟨{ toPartialEquiv := H.endChart.symm.toPartialEquiv
     open_source := H.endChart.open_target
     open_target := H.endChart.open_source
     contMDiffOn_toFun :=
       StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_target
         H.endChart_spec.2.2.2.2
     contMDiffOn_invFun :=
       StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_source
         H.endChart_spec.2.2.2.1 }, hz, fun _ _ => rfl⟩

/-- **The node.**  A diagram with arcs at the middle angles is the middle level of a height on a
bordism to nothing, represents it with a parametrised start and is placed exactly below it. -/
theorem exists_node {Z : PointedMatchedCircle 1} (H : AnalyticBorderedDiagram Z)
    (hang : ∀ q, H.angle q = -PointedMatchedCircle.midAngle q) :
    ∃ (M N : BordismB.ClosedOrientedManifold 2) (W : BordismB M N) (_ : IsEmpty N.carrier)
      (f : W.carrier → ℝ) (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ low high c : ℝ)
      (top : W.carrier) (ψ : Z.Surface ≃ₜ M.carrier),
      IsTopHeight W f v δ low high top ∧ c ∈ Ioo low high ∧
      H.Represents W.orientation (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) ∧
      ∀ (P : Type) [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
        [IsManifold (𝓡 3) ∞ P] (ι : P → W.carrier), Sutured.EndFlow.IsInteriorModel (n := 3) ι →
        ∃ e' : H.Surface → P,
          IsPlaced H W.orientation (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) ι
            {y | f (ι y) < c} e' ∧
          IsExact H ι {y | f (ι y) < c} e' := by
  obtain ⟨M, N, W, hN, f, v, v', δ, low, high, c, top, Θ, e, hWc, hMc, F, he, hes, hei, hr,
    hframe, ha, hb⟩ := exists_nodeHeight H
  obtain ⟨sh, hsh⟩ := exists_isShadow F hr ha he.injective
  set S := (⋃ i, range (H.alpha i))ᶜ
  have hS : IsOpen S := (isClosed_alphas H).isOpen_compl
  have hloc : ∀ x ∈ S, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ sh x := fun x hx =>
    hsh.isLocalDiffeomorphAt F hes hei hx
  have hcont : ContinuousOn sh S := fun x hx =>
    (hloc x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hfin := F.finite_columnFeet
  obtain ⟨E⟩ := nonempty_homeomorph_torus_of_shadow H hfin hcont (hsh.injOn he.injective)
    (hsh.image_eq F hr ha)
  have hopen : Topology.IsOpenEmbedding (S.domRestrict sh) := by
    refine .of_continuous_injective_isOpenMap
      (continuousOn_iff_continuous_domRestrict.1 hcont) (hsh.injOn he.injective).injective ?_
    refine isOpenMap_iff_nhds_le.2 fun x => ?_
    obtain ⟨Φ, hx, hΦ⟩ := hloc x x.2
    rw [show S.domRestrict sh = sh ∘ Subtype.val from rfl, ← Filter.map_map,
      hS.isOpenEmbedding_subtypeVal.map_nhds_eq,
      Filter.map_congr (eventually_of_mem (Φ.open_source.mem_nhds hx) hΦ)]
    rw [comp_apply, hΦ hx]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hx).ge
  obtain ⟨ε, hε, ψ, hψ, hψcore⟩ := exists_spokeParametrisation H hang hopen E
  -- the disc
  have htgt : ∀ z : ℂ, ‖z‖ < 1 → z ∈ H.endChart.target := fun z hz => by
    rwa [H.endChart_spec.2.2.1, mem_ball_zero_iff]
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 → ‖(ε : ℂ) * conj z‖ < 1 := fun z hz => by
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg hε.1.le]
    nlinarith [hε.2, norm_nonneg z]
  have hoff : ∀ w : ℂ, ‖w‖ < 1 → H.endChart.symm w ∈ S := fun w hw h => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi (H.endChart.map_target (htgt w hw))
  have hd : ∀ z : ℂ, ‖z‖ < 9 / 10 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z := fun z hz => by
    have hu : IsUnit ε := isUnit_iff_ne_zero.2 hε.1.ne'
    let L : ℂ ≃L[ℝ] ℂ := Complex.conjCLE.trans (ContinuousLinearEquiv.smulLeft hu.unit)
    have hL : ∀ w : ℂ, L w = (ε : ℂ) * conj w := fun w => by
      show (hu.unit : ℝ) • conj w = _
      rw [hu.unit_spec, Complex.real_smul]
    have hw := hsmall z hz.le
    have h2 := (L.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓘(ℝ, ℂ)) (P := H.Surface)
      (isLocalDiffeomorphAt_endChart_symm H (htgt _ (show ‖L z‖ < 1 by rwa [hL])))
    have h3 := h2.comp (K := 𝓡 2) (P := M.carrier)
      (hloc _ (show H.endChart.symm (L z) ∈ S from hoff _ (by rwa [hL])))
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h3 ?_
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
    rw [mem_ball_zero_iff] at hw
    simp only [comp_apply, hψ w hw.le]
    exact congrArg (fun u => sh (H.endChart.symm u)) (hL w).symm
  have hlow : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ := fun z hz => by
    rw [hψ z (by linarith)]
    exact (hsh _ (hoff _ (hsmall z (by linarith)))).1
  have hhigh : ∀ z : ℂ, ‖z‖ ≤ 3 / 4 → ∀ p, Canon.IsCriticalPoint (𝓡∂ 3) f p → f p = high →
      ¬Tendsto (fun t => Θ t (column W f δ c Θ c (ψ (Z.planePoint z)))) atTop (𝓝 p) := by
    intro z hz p hp hph hlim
    have hw := hsmall z (by linarith)
    rw [hψ z (by linarith), (hsh _ (hoff _ hw)).2] at hlim
    obtain ⟨y, hy, hye⟩ := hb.ge ⟨hr.le (mem_range_self _), p, hp, hph, hlim⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (he.injective hye ▸ hy)
    exact disjoint_left.1 (H.circle_spec.1 j).2 hj (H.endChart.map_target (htgt _ hw))
  -- the cores
  have hcorefeet : ∀ p, ∀ s : ℝ, |s| ≤ Real.log 2 →
      ψ (Z.sideMap p s) ∉ columnFeet W f δ low Θ := by
    intro p s hs
    have hbox : (s : ℂ) ∈ PointedMatchedCircle.sideBox 1 := by
      refine ⟨?_, ?_⟩
      · rw [Complex.ofReal_re]
        linarith [Real.log_two_lt_d9]
      · rw [Complex.ofReal_im, abs_zero]
        positivity
    have hmem : ψ (Z.sideMap p s) ∈ ψ '' PointedMatchedCircle.Surface.handleCore Z (Z.matching p) :=
      mem_image_of_mem ψ (by
        rw [Z.handleCore_eq rfl]
        exact ⟨⟨s, hbox⟩, ⟨by simp, by simpa using hs⟩, rfl⟩)
    rw [hψcore] at hmem
    obtain ⟨⟨x, hx, hxs⟩, -⟩ := hmem
    rw [← hxs]
    refine (hsh x fun hA => ?_).1
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact disjoint_left.1 ((H.arc_spec.1 _).2.2.2 j) hx hj
  -- the orientation and the landed companion
  obtain ⟨hpos, hor⟩ := orientation_of_chartGerm F hsh hes hframe ψ hε hψ hd
  obtain ⟨ψ₁, hland, hagree⟩ := exists_landed_companion ψ hfin hd hlow hhigh hcorefeet hpos
  have hcol : (fun x => column W f δ c Θ 0 (ψ x)) =
      fun x => W.inCollar (Manifold.halfLineMk 0, ψ x) := funext fun x => by
    simp [column, F.height.pos]
  have hφ : IsBorderedManifold Z W.orientation fun x => column W f δ c Θ 0 (ψ x) := by
    rw [hcol]
    obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
    refine ⟨inferInstance, hWc, ⟨?_, ?_⟩, hor⟩
    · have := Topology.IsEmbedding.subtypeVal.comp (ψ.trans β).isEmbedding
      simpa only [comp_def, Homeomorph.trans_apply, hβ] using this
    · have := (ψ.trans β).surjective.range_comp
        (Subtype.val : (𝓡∂ 3).boundary W.carrier → W.carrier)
      simpa only [comp_def, Homeomorph.trans_apply, hβ, Subtype.range_coe_subtype,
        Set.ofPred_mem_eq] using this
  have hrep := represents_middle F hsh he hes hr hframe ha hb hang hε hland hagree hψ hψcore
    (exists_coreDisc F ψ hlow hcorefeet) hφ
  rw [hcol] at hrep
  refine ⟨M, N, W, hN, f, v, δ, low, high, c, top, ψ, F.height, F.mem, hrep,
    fun P _ _ _ ι hι => ?_⟩
  have hint : ∀ x, e x ∈ range ι := fun x =>
    hι.range_eq.ge (F.middle_mem_interior (hr.le (mem_range_self x)))
  choose e' he' using hint
  refine ⟨e', ?_, isExact_middle H F he hr ha hb hι he'⟩
  rw [← hcol]
  exact isPlaced_middle F hsh he hes hei hr hframe ha hb hang hι he' ψ hε hψ hψcore

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves

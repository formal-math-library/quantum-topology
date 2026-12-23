/-
The genus of the boundary of the compression body without the tube.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingLower
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingSurface
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.DiagramExistence.LowerFace

/-!
# The face of the compression body without the tube

The surface of the splitting is the surface of the diagram less a disc and the boundary outside
the marked disc is the torus less a disc; they meet in the rim of the marked disc.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingFace`, over
fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.isOfType_lowerFace`: **the face** is a closed
  surface of genus `g + 2`.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FurtherProofs.ImmersedCurves FurtherProofs.ImmersedCurves.BorderedFloer
  FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.SplittingSetup

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

/-- The surface of the splitting meets the boundary in the rim of the marked disc. -/
theorem inter_markedComplement :
    d.lowerPiece ∩ d.upperPiece ∩ torusParametrisation φ '' Surface.markedComplement torusCircle =
      d.discRim := by
  refine Subset.antisymm ?_ fun x hx => ⟨d.discRim_subset hx, ?_⟩
  · rintro x ⟨hx, hc⟩
    rw [d.markedComplement_eq] at hc
    obtain ⟨z, hz, rfl⟩ := hc
    have hd := d.upperPiece_inter_boundary.le
      ⟨hx.2, (d.point_mem_boundary_iff ⟨le_rfl, zero_le_one⟩).2 rfl⟩
    rw [d.markedDisc_eq] at hd
    obtain ⟨w, hw, e⟩ := hd
    rw [mem_closedBall_zero_iff] at hw
    obtain rfl := (d.eq_of_point_eq ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by linarith)
      hz.2 e).1
    exact ⟨w, mem_sphere_zero_iff_norm.2 (hw.antisymm hz.1), rfl⟩
  · rw [d.markedComplement_eq]
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hz
    exact ⟨z, by rw [mem_ofPred_eq, hz]; norm_num, rfl⟩

section Hausdorff

variable [T2Space M]

/-- **The face of the compression body without the tube** has genus `g + 2`. -/
theorem isOfType_lowerFace :
    Surface.IsOfType ↥(d.lowerPiece ∩ d.upperPiece ∪
      torusParametrisation φ '' Surface.markedComplement torusCircle) (g + 2) 0 0 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨D, hD, hDn, hDs⟩ := exists_discScale
  -- the disc about the crossing
  have hsc : IsOpenEmbedding fun v => d.σ • D v :=
    (Homeomorph.smulOfNeZero d.σ d.σ_pos.ne').isOpenEmbedding.comp hD
  have hnorm : ∀ v, ‖d.σ • D v‖ = d.σ * ‖D v‖ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg d.σ_pos.le]
  have hlt : ∀ v, ‖d.σ • D v‖ < 4 * d.σ := fun v => by
    rw [hnorm]; nlinarith [(hDn v).1, d.σ_pos]
  have ht : ∀ v, d.σ • D v ∈ d.chart.target := fun v =>
    d.chart_target (mem_ball_zero_iff.2 (hlt v))
  let f : E2 → ↥(C ∩ U) := fun v => d.chart.symm (d.σ • D v)
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap
      (d.chart.continuousOn_symm.comp_continuous hsc.continuous ht)
      (fun v w e => hsc.injective (d.chart.symm.injOn (ht v) (ht w) e)) fun V hV => ?_
    rw [show f '' V = d.chart.symm '' ((fun v => d.σ • D v) '' V) by rw [image_image]]
    exact d.chart.isOpen_image_symm_of_subset_target (hsc.isOpenMap V hV)
      (image_subset_iff.2 fun v _ => ht v)
  have hfM : ∀ v, (f v : M) = d.point (d.σ • D v) 1 := fun v => (d.point_one (hlt v)).symm
  have hball : ∀ y : ↥(C ∩ U), y ∈ (f '' ball 0 1)ᶜ ↔
      (y : M) ∉ (fun z => d.point z 1) '' ball 0 (d.σ / 2) := fun y => not_congr <| by
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨d.σ • D v, mem_ball_zero_iff.2 ?_, (hfM v).symm⟩
      rw [hnorm]
      nlinarith [(hDn v).2.1.2 (mem_ball_zero_iff.1 hv), d.σ_pos]
    · rintro ⟨z, hz, e⟩
      rw [mem_ball_zero_iff] at hz
      have hz' : ‖d.σ⁻¹ • z‖ < 1 / 2 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg d.σ_pos.le, inv_mul_lt_iff₀ d.σ_pos]
        linarith
      obtain ⟨v, hv⟩ := hDs (d.σ⁻¹ • z) (hz'.trans (by norm_num))
      refine ⟨v, mem_ball_zero_iff.2 ((hDn v).2.1.1 (hv ▸ hz')), Subtype.ext ?_⟩
      rw [hfM, hv, smul_inv_smul₀ d.σ_pos.ne']
      exact e
  have hS := d.isOfType_surface
  obtain ⟨H, hH⟩ := d.exists_homeomorph_inter
  let e₁ : ↥((f '' ball 0 1)ᶜ) ≃ₜ ↥((C ∩ U) \ (fun z => d.point z 1) '' ball 0 (d.σ / 2)) :=
    { toFun := fun y => ⟨(y.1 : M), y.1.2, (hball y.1).1 y.2⟩
      invFun := fun y => ⟨⟨y, y.2.1⟩, (hball _).2 y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eA := e₁.trans H.symm
  have hA : Surface.IsOfType ↥(d.lowerPiece ∩ d.upperPiece) (g + 1) (0 + 1) 0 :=
    (hS.compl_image_ball hf fun v => hS.isPlanarAt_of_closed _).of_homeomorph eA
  -- the torus less the marked disc
  have hemb := isEmbedding_torusParametrisation d.isBorderedStructure
  let eB := hemb.homeomorphImage (Surface.markedComplement torusCircle)
  have hB : Surface.IsOfType ↥(torusParametrisation φ '' Surface.markedComplement torusCircle) 1
      (0 + 1) 0 := torusCircle.isOfType_markedComplement.of_homeomorph eB
  -- the rim
  let γ : Circle → M := fun u => d.point ((1 / 2 : ℝ) • (u : ℂ)) 0
  have hnu : ∀ u : Circle, ‖(1 / 2 : ℝ) • (u : ℂ)‖ = 1 / 2 := fun u => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hγ : Continuous γ := d.continuousOn_point.comp_continuous
    (f := fun u : Circle => ((1 / 2 : ℝ) • (u : ℂ), (0 : ℝ))) (by fun_prop)
    fun _ => ⟨mem_univ _, le_rfl, zero_le_one⟩
  have hγi : Injective γ := fun u w e => Circle.ext (smul_right_injective ℂ (by norm_num)
    (d.eq_of_point_eq ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by rw [hnu]; norm_num)
      (by rw [hnu]; norm_num) e).1)
  have hrange : range γ = d.discRim := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2 (hnu u), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz
      refine ⟨⟨(2 : ℝ) • z, mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩
      · rw [norm_smul, hz, Real.norm_two]; norm_num
      · simp [γ]
  refine hA.union_of_inter_eq_range hB hγ hγi (d.inter_markedComplement.trans hrange.symm)
    (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨y, rfl⟩ := eA.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff eA]
    have he : ((f '' ball 0 1)ᶜ : Set ↥(C ∩ U)) = (⋃ _j : Fin 1, f '' ball 0 1)ᶜ := by
      rw [iUnion_const]
    rw [← Surface.isPlanarAt_homeomorph_iff (Homeomorph.setCongr he),
      Surface.not_isPlanarAt_compl_iUnion_iff (fun y => hS.isPlanarAt_of_closed y)
        fun _ => hf.continuous, iUnion_const]
    rw [hrange] at hx
    obtain ⟨z, hz, hzx⟩ := hx
    rw [mem_sphere_zero_iff_norm] at hz
    have hy : (y : ↥(C ∩ U)).1 = d.point (d.σ • z) 1 := by
      have h := hH (eA y)
      have hyH : ((H (eA y)) : M) = (y : ↥(C ∩ U)).1 := by simp [eA, e₁]
      rw [← hyH, h, ← show d.point z 0 = _ from hzx,
        d.collapse_point (1 / 2) (q := (z, 0)) ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz⟩]
      simp
    obtain ⟨v, hv⟩ := hDs z (by rw [hz]; norm_num)
    refine ⟨v, mem_sphere_zero_iff_norm.2 ((hDn v).2.2.1 (hv ▸ hz)), Subtype.ext ?_⟩
    rw [hfM, hv]
    exact hy.symm
  · obtain ⟨y, rfl⟩ := eB.surjective x
    rw [Surface.isPlanarAt_homeomorph_iff eB, torusCircle.not_isPlanarAt_markedComplement_iff]
    have hy : torusParametrisation φ (y : torusCircle.Surface) ∈
        range fun t => torusParametrisation φ (Surface.markedCircle torusCircle t) := by
      rw [d.range_markedCircle]
      rw [hrange] at hx
      exact hx
    obtain ⟨t, ht⟩ := hy
    rw [← hemb.injective ht]
    exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_ofReal_mul_exp (r := 1 / 2) (by norm_num) _),
      (torusCircle.polar_eq_planePoint (by norm_num) (t := t)).symm⟩

end Hausdorff

end FloerTheory.BorderedUniqueness.SplittingSetup

end FurtherProofs.ImmersedCurves

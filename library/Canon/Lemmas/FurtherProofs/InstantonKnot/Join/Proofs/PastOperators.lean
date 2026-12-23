/-
Surfaces and points in the part of the join with negative times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.CommonDual
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimeCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws

/-!
# Operators and the bordism to the new slices

The part of the join with negative times is a bordism from the old slices to the new ones.  Surfaces
and points off the middles of the collars may be moved through it.  So may the two copies of the
surface along which the slices are cut.

## Main results

* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.IsPast.value_mu`: surfaces.
* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.IsPast.value_mu_dual`: the two copies.
* `FurtherProofs.InstantonKnot.SliceCrossing.TimeCut.IsPast.value_muPoint`: points.
-/

open scoped Manifold ContDiff
open Set Topology Manifold Function InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceCrossing

open InstantonKnot.Join

variable {ι ι' : Type} {N : ι → FloerSlice} {N' : ι' → FloerSlice} {C : SliceCrossing N N'}
  {J : C.Join} {r : TimeCut J}

/-- The slits lie over the middles of the collars. -/
theorem Join.mem_source_left (J : C.Join) (t : ℝ) {x : C.Source}
    (hx : x ∉ range fun p => C.collar (p, 0)) : (t, x) ∈ J.left.source := by
  rw [J.isCylinderJoin.source_left]
  exact fun h => hx (mem_slits_collarTube_iff.1 h).2

/-- The join contains the early ends of the cylinder. -/
theorem Join.mem_source_early (J : C.Join) {i : ι} {p : ℝ × (N i).Space} (hp : p.1 < 0) :
    C.early i p ∈ J.left.source :=
  J.isTimed.mem_source _ (lt_abs.2 (.inr (by
    show far < -(p.1 - far)
    linarith)))

/-- **Surfaces which do not meet the middles of the collars** may be moved from the old slices to
the new ones. -/
theorem TimeCut.IsPast.value_mu (F : Values) [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] {W : Bordism N N'} (hW : r.IsPast W) {θ : C.Source → ℂ} (hθ : IsCircleMap θ)
    {p : C.Surface → ℂ} (hp : ∀ b s x, |x| ≤ far → θ (C.collar (copy b s, x)) = p s) (x ξ) :
    ∑ i, F.value W (update x i ((N i).orientation.muOfMap (fun y => θ (C.slice i y)) (x i))) ξ =
      ∑ k, F.value W x (update ξ k
        (ξ k ∘ₗ (N' k).orientation.muOfMap fun y => θ (C.glue.symm (C.slice' k y)))) := by
  obtain ⟨a, S, hW⟩ := hW
  have h0 : |(0 : ℝ)| ≤ far := abs_zero.trans_le (Real.exp_pos _).le
  obtain ⟨G, hG, hGl, hGr⟩ := J.isCylinderJoin.exists_map C.isCrossing hθ.contMDiff (p := p)
    fun s x hx => ⟨hp true s x hx, hp false s x hx⟩
  refine hW.value_mu F hG.contMDiffOn (fun z _ => ?_) (fun i q hq => ?_) (fun k q hq => ?_) x ξ
  · by_cases hz : z ∈ J.left.target
    · rw [← J.left.right_inv hz, hGl _ (J.left.map_target hz)]
      exact hθ.norm_eq_one _
    · obtain ⟨⟨s, w⟩, hw, rfl⟩ := J.isCylinderJoin.compl_target.subset hz
      have hw : ‖w‖ = 1 := hw
      have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne one_ne_zero)
      rw [hGr s w hw0 (by rwa [((fold_mem_slit_iff hw0).2 hw).1]), ← hp true s 0 h0]
      exact hθ.norm_eq_one _
  · exact hGl _ (J.mem_source_early (hq.trans neg_one_lt_zero))
  · have h1 : 0 < (1 + q.1)⁻¹ := inv_pos.2 (by linarith)
    have h2 : (1 + q.1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    exact r.apply_neck hG.continuous (g := θ ∘ C.glue.symm)
      (C.contMDiff_comp_symm hθ.contMDiff hp).1.continuous (fun t x _ hx => by
        rw [hGl _ (J.mem_source_left t hx), comp_apply, C.glue.symm_apply_apply]) k
      (-(1 + q.1)⁻¹) q.2 (abs_lt.2 ⟨neg_lt_neg h2, by linarith⟩)

/-- **Points** off the middles of the collars may be moved from the old slices to the new ones. -/
theorem TimeCut.IsPast.value_muPoint (F : Values) [Finite ι] [Finite ι'] [DecidableEq ι]
    [DecidableEq ι'] {W : Bordism N N'} (hW : r.IsPast W) {i : ι} {k : ι'} {y : (N i).Space}
    {y' : (N' k).Space} (hy : C.slice i y ∉ range fun p => C.collar (p, 0))
    (hy' : C.slice' k y' = C.glue (C.slice i y)) (x ξ) :
    F.value W (update x i ((N i).orientation.muPoint (x i))) ξ =
      F.value W x (update ξ k (ξ k ∘ₗ (N' k).orientation.muPoint)) := by
  obtain ⟨a, S, hW⟩ := hW
  refine hW.value_muPoint F x ξ (C := (fun t => J.left (t, C.slice i y)) '' Iio 0)
    (isPreconnected_Iio.image _ (J.left.continuousOn.comp (by fun_prop) fun t _ =>
      J.mem_source_left t hy)) ?_ (.inl i) (.inr k) ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact (J.isTimed.time_apply _ (J.mem_source_left t hy)).trans_lt ht
  · exact ⟨_, ⟨-2 - far, (by linarith [Join.one_lt_far] : -2 - far < 0), rfl⟩, (-2, y),
      (by norm_num : (-2 : ℝ) < -1), rfl⟩
  · refine ⟨_, ⟨-(1 + 2)⁻¹, (by norm_num : -(1 + 2 : ℝ)⁻¹ < 0), rfl⟩, (2, y'),
      (by norm_num : (1 : ℝ) < 2), ?_⟩
    exact r.neck_apply k (-(1 + 2)⁻¹) y' _ (by rw [abs_neg, abs_of_pos] <;> norm_num) hy hy'

/-- **The two copies of the surface** may be moved from the old slices to the new ones. -/
theorem TimeCut.IsPast.value_mu_dual (F : Values) (B : OperatorLaws) [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {W : Bordism N N'} (hW : r.IsPast W) {b b' : Bool}
    {D : C.Source → ℂ} (hD : IsCircleMap D)
    (hD' : IsDual D fun p : C.Surface × ℝ => C.collar (copy b p.1, p.2)) {D' : C.Target → ℂ}
    (hD₁ : IsCircleMap D') (hD₁' : IsDual D' fun p : C.Surface × ℝ => C.collar' (copy b' p.1, p.2))
    (x ξ) :
    ∑ i, F.value W (update x i ((N i).orientation.muOfMap (fun y => D (C.slice i y)) (x i))) ξ =
      ∑ k, F.value W x (update ξ k
        (ξ k ∘ₗ (N' k).orientation.muOfMap fun y => D' (C.slice' k y))) := by
  obtain ⟨θ, hθ, hθ1, h1, h2⟩ := C.isCrossing.exists_dual b b'
  have hθ' := (C.contMDiff_comp_symm hθ.contMDiff hθ1).1
  have h3 (i : ι) : (N i).orientation.muOfMap (fun y => θ (C.slice i y)) =
      (N i).orientation.muOfMap fun y => D (C.slice i y) := by
    have h4 := (C.isDivision.isLocalDiffeomorph i).contMDiff
    obtain ⟨f, hf, he⟩ := h1 D hD'
    exact (B.isAdditive_mu (N i).orientation).eq_of_sameClassOn
      ⟨hD.contMDiff.comp h4, fun y => hD.norm_eq_one _⟩
      ⟨hθ.contMDiff.comp h4, fun y => hθ.norm_eq_one _⟩
      ⟨_, hf.comp h4.continuous.continuousOn fun _ _ => mem_univ _, fun y _ => he _ (mem_univ _)⟩
  have h3' (k : ι') : (N' k).orientation.muOfMap (fun y => θ (C.glue.symm (C.slice' k y))) =
      (N' k).orientation.muOfMap fun y => D' (C.slice' k y) := by
    have h4 := (C.isDivision'.isLocalDiffeomorph k).contMDiff
    obtain ⟨f, hf, he⟩ := h2 D' hD₁'
    exact (B.isAdditive_mu (N' k).orientation).eq_of_sameClassOn
      ⟨hD₁.contMDiff.comp h4, fun y => hD₁.norm_eq_one _⟩
      ⟨hθ'.comp h4, fun y => hθ.norm_eq_one _⟩
      ⟨_, hf.comp h4.continuous.continuousOn fun _ _ => mem_univ _, fun y _ => he _ (mem_univ _)⟩
  simp_rw [← h3, ← h3']
  exact hW.value_mu F hθ hθ1 x ξ

end FurtherProofs.InstantonKnot.SliceCrossing

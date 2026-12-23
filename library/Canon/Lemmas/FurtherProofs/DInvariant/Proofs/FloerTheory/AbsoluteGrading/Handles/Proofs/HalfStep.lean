import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.DualCircle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.RegionDisc
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.TranslateTriangle
import Canon.Lemmas.NegativeDefiniteFilling.DegreeShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.OnceCrossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.StabilisedTorsion

/-!
# The degree of a one-handle

A circle in the handle that crosses the new lower circle once makes the diagram of the lower
circles and the small translates a stabilisation, and the class of small triangles to it has the
degree of a two-handle.  So one crossing of the new circles raises the degree by one half, and by
interchanging the families one lowers it by one half.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedHandle.exists_degree_eq_add_half`:
  the upper crossing.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedHandle.exists_degree_eq_sub_half`:
  the lower crossing. -/

open scoped Manifold ContDiff Real

open Set Function Metric FloerAnalysis HeegaardFloer

open FloerAnalysis.Isotopy (IsBand wave IsDiagramFamily isDiagramFamily_lower withCircles)

open FloerAnalysis.HS (orientedBand exists_orientedBand_eq)

open SymmetricProductSpace (points)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {δ : PointedDegree} {E E' : PointedDiagram}
  {f : OpenPartialHomeomorph E.Surface E'.Surface} {P : Set E.Surface} {K : Set E'.Surface}
  {a b : Fin E'.d}

/-- **The crossing above.**  At one crossing of the new circles a generator has degree one half
more than the generator under it. -/
theorem IsPointedHandle.exists_degree_eq_add_half (hδ : IsMoveDegree δ)
    (htwo : HasTwoHandleLaw δ) (h : IsPointedHandle E E' f P K a b) {G : ℝ × ℝ → E'.Surface}
    (hG : IsTranslateBand E' a b G) (x : E.Generator) (hx : IsTorsionAt E x) :
    ∃ θ ∈ range (E'.lower a) ∩ range (E'.upper b), ∀ y : E'.Generator,
      points y.1 = θ ::ₘ (points x.1).map f → IsTorsionAt E' y →
      δ E' y = δ E x + 1 / 2 := by
  have : Subsingleton (Fin E.k) := by rw [h.k_eq]; infer_instance
  let m : Fin E.k := ⟨0, by rw [h.k_eq]; exact Nat.one_pos⟩
  let m' : Fin E'.k := ⟨0, by rw [h.k_eq']; exact Nat.one_pos⟩
  obtain ⟨e, W, he, hes, hes', hPB, hwB, hBW, hwW, hW, hWc, hWC⟩ := h.exists_footDisc m
  have hBball : e '' ball 0 1 ⊆ W := (image_mono ball_subset_closedBall).trans hBW
  obtain ⟨G', c, hG', -, hc, hcB, hoff, hcG⟩ := h.exists_dualCircle hG
    (e.isOpen_image_of_subset_source isOpen_ball (he ▸ subset_univ _))
    ((convex_ball 0 1).isPreconnected.image _ hes.continuous.continuousOn) hPB
    (hWC.mono_left hBball)
  obtain ⟨g, hg, hgx, x', c', hc', hx', x₁, y', θ, ψ, hgW, hxt, hxδ, hrc, hψ, hx₁, hy'⟩ :=
    h.exists_translateTriangle hG' hc hoff hcG hW (hWC.mono_right subset_union_right) x
  obtain ⟨a₀, ε, ha₀, hor⟩ := exists_orientedBand_eq G'
  refine ⟨orientedBand G' (0, 0), ?_, fun y hy hyt => ?_⟩
  · have hwv : wave (1 / 4, 0) a₀ = 0 := by
      rcases ha₀ with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> simp [wave]
    rw [hor, zero_add, mul_zero]
    exact ⟨hG'.range_core ▸ ⟨a₀, rfl⟩,
      hG'.range_wave ▸ ⟨a₀, congrArg (fun t => G' (a₀, t)) hwv⟩⟩
  obtain rfl : x₁ = y := Subtype.ext (SymmetricProductSpace.ext (hx₁.trans hy.symm))
  -- the new circle among the circles of the stabilisation
  obtain ⟨j, hj⟩ : ∃ j, range (c' j) = range c := hrc.ge (mem_insert _ _)
  have hone : range (E'.lower a) ∩ range (c' j) = {G' (π / 2, 0)} := by
    rw [hj]
    refine Subset.antisymm (fun q ⟨hqa, hqc⟩ => ?_) (singleton_subset_iff.2
      ⟨hG'.range_core ▸ ⟨π / 2, rfl⟩, (hcG.ge ⟨(π / 2, 0), ⟨rfl, by norm_num⟩, rfl⟩).1⟩)
    rw [hG'.range_core] at hqa
    obtain ⟨s, rfl⟩ := hqa
    obtain ⟨p, ⟨hp₁, hp₂⟩, hp⟩ :=
      hcG.le ⟨hqc, (s, 0), show |(0 : ℝ)| ≤ 1 / 2 by norm_num, rfl⟩
    have hp2 : |p.2| < 1 := (abs_le.2 hp₂).trans_lt (by norm_num)
    obtain ⟨he₂, -⟩ := hG'.isBand.injective p (s, 0) hp2 (by norm_num) hp
    rw [mem_singleton_iff, ← hp, show p = (π / 2, 0) from Prod.ext hp₁ he₂]
  have htr : ∀ s t, E'.lower a s = c' j t →
      ((starRingEnd ℂ) (velocity (E'.lower a) s) * velocity (c' j) t).im ≠ 0 :=
    fun s t hst => hx' a j s t hst
  have hPc : (e '' ball 0 1)ᶜ ⊆ f.source :=
    h.isCarrier.source_eq ▸ compl_subset_compl.2 hPB
  have havoid : Disjoint (range (E'.lower a) ∪ range (c' j)) (f '' (e '' ball 0 1)ᶜ) := by
    refine disjoint_union_left.2 ⟨disjoint_left.2 fun q hq hq' => ?_,
      disjoint_left.2 fun q hq hq' => hcB (hj ▸ hq) hq'⟩
    obtain ⟨r, hr, rfl⟩ := hq'
    exact (h.isCarrier.target_eq ▸ f.map_source (hPc hr) :) (h.lower_subset hq)
  obtain ⟨p, hp, g₁, hs, ht, hsm, hsm', ho, heq⟩ := exists_sum_map_of_crossOnce h.k_eq h.k_eq'
    h.d_eq he hes hes' (fun m₀ => Subsingleton.elim m m₀ ▸ hwB)
    (fun i => ((hWC.mono_right subset_union_left).mono_left hBW).symm.mono_left
      (subset_iUnion (fun i => range (E.lower i)) i))
    hPc h.isCarrier.contMDiffOn h.isCarrier.contMDiffOn_symm h.isCarrier.orientation
    (E'.lower_isSmoothEmbedding a) (hc'.isSmoothEmbedding j) hone htr havoid
  -- the stabilisation
  have hlW : ∀ i, Disjoint W (range (E.lower i)) := fun i => hWC.mono_right
    ((subset_iUnion (fun i => range (E.lower i)) i).trans subset_union_left)
  have hgW' : ∀ i, Disjoint W (range (g i)) := fun i =>
    hgW.symm.mono_right (subset_iUnion (fun i => range (g i)) i)
  have hcomp : ∀ γ : Circle → E.Surface, Disjoint W (range γ) → g₁ ∘ γ = f ∘ γ :=
    fun γ hγ => funext fun t =>
      heq fun hb => disjoint_left.1 hγ (hBball hb) (mem_range_self t)
  let E₁ := withCircles (isDiagramFamily_lower E) hg hgx
  let E₁' := withCircles (isDiagramFamily_lower E') hc' hx'
  have hwp : ∀ m₀, E.w m₀ ∉ e '' ball 0 1 := fun m₀ hm => hwB <|
    Subsingleton.elim m₀ m ▸ image_mono ball_subset_closedBall hm
  have hst : PointedDiagram.IsStabilisationMap E₁ E₁' p g₁ := by
    refine ⟨a, j, _, ?_, hone, hs, ht, hsm, hsm', ho, ?_, ?_⟩
    · rintro ((hl | hu) | ⟨m₀, hm₀⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hl
        exact disjoint_left.1 (hlW i) (hBball hp) hi
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        exact disjoint_left.1 (hgW' i) (hBball hp) hi
      · exact hwp m₀ (hm₀ ▸ hp)
    · exact h.range_lower.trans (congrArg (insert _) (congrArg range (funext fun i =>
        congrArg range (hcomp _ (hlW i)).symm)))
    · exact hrc.trans ((congrArg (insert (range c)) (congrArg range (funext fun i =>
        congrArg range (hcomp _ (hgW' i)).symm))).trans (congrArg (insert · _) hj.symm))
  have hmap : g₁ '' range E₁.w = range E₁'.w :=
    (heq.mono (range_subset_iff.2 hwp)).image_eq.trans h.map_w
  have hcpt : ∃ m₀, p ∈ connectedComponentIn
      (⋃ i, range (E₁.lower i) ∪ range (E₁.upper i))ᶜ (E₁.w m₀) :=
    ⟨m, hWc.subset_connectedComponentIn hwW (subset_compl_iff_disjoint_right.2
      (disjoint_iUnion_right.2 fun i => (hlW i).union_right (hgW' i))) (hBball hp)⟩
  have hpts : ∀ q ∈ points x'.1, g₁ q ∈ points y'.1 := fun q hq => by
    obtain ⟨r, hr, hxr⟩ := x'.2.1
    rw [← hxr] at hq
    obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
    rw [heq fun hb => disjoint_left.1 (hlW i) (hBball hb) (hr i), hy']
    exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem f (hxr ▸
      SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))
  have hk : E₁.k = 1 := h.k_eq
  have hy't := isTorsionAt_of_isStabilisationMap hk hst hmap hcpt hpts (hxt hx)
  have hstab := (hδ.stabilisation E₁ E₁' p g₁ hk hst hmap hcpt x' y' hpts (hxt hx)).trans
    (hxδ δ hδ hx)
  obtain ⟨htriple, htop, hindex, hshift⟩ := hψ m'
  have hlaw := htwo E' hc' hx' m' 1 x₁ y' θ ψ (-1 / 2) 0 h.k_eq' hyt hy't htriple htop hindex
    (hshift hyt)
  rw [triangleDegree, hstab, Int.cast_zero, sub_zero] at hlaw
  linarith

/-- **The crossing below.**  At one crossing of the new circles a generator has degree one half
less than the generator under it. -/
theorem IsPointedHandle.exists_degree_eq_sub_half (hδ : IsMoveDegree δ)
    (htwo : HasTwoHandleLaw δ) (h : IsPointedHandle E E' f P K a b) {G : ℝ × ℝ → E'.Surface}
    (hG : IsTranslateBand E' a b G) (x : E.Generator) (hx : IsTorsionAt E x) :
    ∃ θ ∈ range (E'.lower a) ∩ range (E'.upper b), ∀ y : E'.Generator,
      points y.1 = θ ::ₘ (points x.1).map f → IsTorsionAt E' y →
      δ E' y = δ E x - 1 / 2 := by
  obtain ⟨G', hG'⟩ := hG.exists_dual
  have htor : ∀ (D : PointedDiagram) (z : D.Generator), IsTorsionAt D z →
      IsTorsionAt (Duality.dual D) ((Duality.dualGenerator D).symm z) := fun D z hz n hn =>
    hz n (by simpa using (Duality.hasDegreeDifference_dual_iff D _ _ n).1 hn)
  have hneg : ∀ (D : PointedDiagram), D.k = 1 → ∀ z : D.Generator, IsTorsionAt D z →
      δ (Duality.dual D) ((Duality.dualGenerator D).symm z) = -δ D z := fun D hD z hz => by
    have := hδ.dual D hD ((Duality.dualGenerator D).symm z) (by simpa using hz)
    simpa using this
  obtain ⟨θ, hθ, hdeg⟩ := h.dual.exists_degree_eq_add_half hδ htwo hG'
    ((Duality.dualGenerator E).symm x) (htor E x hx)
  refine ⟨θ, inter_comm _ _ ▸ hθ, fun y hy hyt => ?_⟩
  have := hdeg ((Duality.dualGenerator E').symm y) hy (htor E' y hyt)
  rw [hneg E' h.k_eq' y hyt, hneg E h.k_eq x hx] at this
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end

/-
Balls around the dots of a foam in the completed cobordism.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.GaugeAnalysis.WebSharpSpace
import Canon.Lemmas.InstantonFloer.Webs.CylinderModel
import Canon.Lemmas.FurtherTheorems.DottedFoams.Dilation

/-!
# Balls around points of facets

At inner times and away from the balls at infinity the completed cobordism of a foam is singular
along the foam alone.  So every point of a facet has a ball around it which the singular set cuts in
a flat disc through the centre.

## Main results

* `FurtherTheorems.DottedFoams.mem_foamSharpSet_iff`: the singular set away from infinity.
* `FurtherTheorems.DottedFoams.exists_dotBall`: the ball.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonWeb.SphereModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {ρ : ℝ → ℝ}

/-- The closed ball at infinity in the coordinates of space. -/
theorem toSphere_mem_closedBall_iff {r : ℝ} (hr : 0 < r) {x : Space} :
    toSphere x ∈ fromInfinity '' Metric.closedBall 0 r ↔ 1 ≤ r * ‖x‖ := by
  constructor
  · rintro ⟨y, hy, e⟩
    have h := norm_mul_norm_eq_one e.symm
    rw [mem_closedBall_zero_iff] at hy
    nlinarith [norm_nonneg x]
  · intro h
    have hx : x ≠ 0 := fun e => by simp [e] at h; linarith
    obtain ⟨y, hy⟩ := GaugeAnalysis.WebSharp.exists_fromInfinity_eq hx
    refine ⟨y, mem_closedBall_zero_iff.2 ?_, hy⟩
    have e := norm_mul_norm_eq_one hy.symm
    nlinarith [norm_pos_iff.2 hx, norm_nonneg y]

/-- At inner times and away from infinity the singular set is the foam. -/
theorem mem_foamSharpSet_iff {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hρ : 0 < ρ t) {x : Space}
    (hx : ρ t * ‖x‖ < 1) : (t, toSphere x) ∈ foamSharpSet F ρ ↔ (t, x) ∈ F.carrier := by
  refine ⟨?_, fun h => Or.inl ⟨x, Or.inl h, rfl⟩⟩
  rintro (⟨y, hy, e⟩ | ⟨y, hy, e⟩)
  · obtain rfl : y = x := signedPoint_injective _ (signedPoint_true ▸ e)
    exact (hy.resolve_right fun h => h.elim (fun h => h0.not_gt h.1) fun h => h1.not_gt h.1)
  · refine absurd ((toSphere_mem_closedBall_iff hρ).1 ⟨y, mem_closedBall_zero_iff.2 ?_, e⟩)
      (not_le.2 hx)
    have := norm_le_of_mem_hopfWeb hρ hy
    linarith

/-- The coordinates of space in the 3-sphere, at all times. -/
def spaceChart : OpenPartialHomeomorph SpaceTime CylinderSpace :=
  (OpenPartialHomeomorph.refl ℝ).prod
    (Topology.IsOpenEmbedding.toOpenPartialHomeomorph toSphere
      (signedPoint_true ▸ isOpenEmbedding_signedPoint (standardSigns true)))

/-- **Every point of a facet has a ball around it**, at times close to its own, which the singular
set cuts in a flat disc through the centre. -/
theorem exists_dotBall {r₀ r₁ : ℝ} (hρ : IsBallPath F r₀ r₁ ρ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    {q : SpaceTime} (h0 : a < q.1) (h1 : q.1 < b) (hq : HasLocalModel F.carrier q facetModel) :
    ∃ B : Set CylinderSpace, IsOpen B ∧ (∀ p ∈ B, a < p.1 ∧ p.1 < b) ∧
      ∃ h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥B,
        (h ⟨0, Metric.mem_ball_self one_pos⟩ : CylinderSpace) = (q.1, toSphere q.2) ∧
          ∀ z, (h z : CylinderSpace) ∈ foamSharpSet F ρ ↔ z.1 2 = 0 ∧ z.1 3 = 0 := by
  obtain ⟨φ, hφ, hφ0, -, -, hm⟩ := hq
  have hqF : q ∈ F.carrier := (hm q hφ).2 (by rw [hφ0]; exact ⟨rfl, rfl⟩)
  -- the part of space-time where the singular set is the foam
  let N : Set SpaceTime := {x | a < x.1 ∧ x.1 < b ∧ ρ x.1 * ‖x.2‖ < 1}
  have hN : IsOpen N := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt
      ((hρ.1.continuous.comp continuous_fst).mul continuous_snd.norm) continuous_const))
  have hqN : q ∈ N := ⟨h0, h1, lt_of_not_ge fun h =>
    hρ.2.2.2.2 q.1 q.2 hqF ((toSphere_mem_closedBall_iff (hρ.2.1 q.1)).2 h)⟩
  have hW := (φ.isOpen_inter_preimage_symm hN).preimage CylinderModel.splitTime.continuous
  obtain ⟨ε, hε, hW'⟩ := Metric.isOpen_iff.1 hW 0 (by
    have h : CylinderModel.splitTime 0 = φ q := hφ0.symm
    rw [mem_preimage, h]
    exact ⟨φ.map_source hφ, by rwa [mem_preimage, φ.left_inv hφ]⟩)
  let L : Coord 4 ≃ₜ SpaceTime :=
    (Homeomorph.smulOfNeZero ε hε.ne').trans CylinderModel.splitTime
  have hL : ∀ z ∈ Metric.ball (0 : Coord 4) 1, L z ∈ φ.target ∧ φ.symm (L z) ∈ N := fun z hz =>
    hW' (show ε • z ∈ Metric.ball 0 ε by
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith)
  let e : OpenPartialHomeomorph (Coord 4) CylinderSpace :=
    (L.toOpenPartialHomeomorph.trans φ.symm).trans spaceChart
  have hs : Metric.ball (0 : Coord 4) 1 ⊆ e.source := fun z hz => by
    simp [e, spaceChart, (hL z hz).1]
  have he : ∀ z, e z = ((φ.symm (L z)).1, toSphere (φ.symm (L z)).2) := fun z => rfl
  refine ⟨e '' Metric.ball 0 1, e.isOpen_image_of_subset_source Metric.isOpen_ball hs, ?_,
    e.homeomorphOfImageSubsetSource hs rfl, ?_, fun z => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hL z hz).2.1, (hL z hz).2.2.1⟩
  · change e 0 = _
    have h : L 0 = φ q := (congrArg CylinderModel.splitTime (smul_zero ε)).trans hφ0.symm
    rw [he, h, φ.left_inv hφ]
  · obtain ⟨hz, h⟩ := hL z.1 z.2
    change e z.1 ∈ _ ↔ _
    rw [he, mem_foamSharpSet_iff (ha.trans_lt h.1) (h.2.1.trans_le hb) (hρ.2.1 _) h.2.2,
      Prod.mk.eta, hm _ (φ.map_target hz), φ.right_inv hz]
    change ε * z.1 2 = 0 ∧ ε * z.1 3 = 0 ↔ _
    rw [mul_eq_zero_iff_left hε.ne', mul_eq_zero_iff_left hε.ne']

end FurtherTheorems.DottedFoams

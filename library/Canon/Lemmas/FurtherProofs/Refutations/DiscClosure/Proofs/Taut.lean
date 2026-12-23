/-
The piece of the flip manifold is taut.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.EdgeSutures
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.OneSuture
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Proofs.Spheres

/-!
# The piece of the flip manifold is taut

Each half of the edge is a copy of the surface with a hole, and their common boundary is the suture.
The first coordinate maps the suture to the boundary of this surface, so no competitor has a greater
Euler characteristic.

## Main results

* `FurtherProofs.DiscClosure.Hole.isTaut_piece`
-/

open Set Metric Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

/-- The point of the curve `cut = 0` depends continuously on its level. -/
theorem continuous_rim (σ : ℝ) : Continuous (rim σ) := by
  have h1 : Continuous rimHeight := by
    unfold rimHeight
    fun_prop
  exact contMDiff_torusPoint.continuous.comp (Real.continuous_arcsin.prodMk
    (continuous_const.mul (Real.continuous_arccos.comp h1)))

namespace Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]

/-- Each half of the edge is a copy of the surface with a hole. -/
def edgeHomeomorph (h : Hole g A) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    {x | h.depth x ≤ 1} ≃ₜ {p : h.flip | h.height p = 0 ∧ 0 ≤ σ * h.sign p} :=
  have hx (x : {x | h.depth x ≤ 1}) : h.depth x ∈ Icc (0 : ℝ) 1 := ⟨h.depth_nonneg x, x.2⟩
  have hp (p : {p : h.flip | h.height p = 0 ∧ 0 ≤ σ * h.sign p}) :=
    rim_bowl (y := p.1.1.2) hσ p.2.1 ((mem_flip_iff.1 p.1.2).symm ▸ h.depth_nonneg _) (by
      have h1 := p.2.2
      rw [sign, mul_left_comm] at h1
      linarith)
  { toFun := fun x => ⟨⟨(x, rim σ (h.depth x)), mem_flip_iff.2 (bowl_rim hσ (hx x)).1.symm⟩,
      (bowl_rim hσ (hx x)).2.1, by
        have h1 := (bowl_rim hσ (hx x)).2.2
        rw [sign, mul_left_comm]
        exact mul_nonneg zero_le_two h1⟩
    invFun := fun p => ⟨p.1.1.1, (mem_flip_iff.1 p.1.2).trans_le (hp p).1⟩
    left_inv := fun x => rfl
    right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext rfl (by
      change rim σ (h.depth p.1.1.1) = _
      rw [mem_flip_iff.1 p.1.2, (hp p).2])))
    continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.prodMk
      ((continuous_rim σ).comp (h.contMDiff_depth.continuous.comp continuous_subtype_val))) _) _
    continuous_invFun := Continuous.subtype_mk (continuous_fst.comp
      (continuous_subtype_val.comp continuous_subtype_val)) _ }

/-- The Euler characteristic of each half of the edge. -/
theorem eulerCharacteristic_edge (h : Hole g A) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Canon.eulerCharacteristic {p : h.flip | h.height p = 0 ∧ 0 ≤ σ * h.sign p} =
      Canon.surfaceEulerChar g 1 :=
  (((Published2.Links.Surface.isSurfaceOfType_iff_isOfType.2
    (h.isOfType 1 (by norm_num))).hasEulerChar one_pos).of_homeomorph
      (h.edgeHomeomorph hσ)).eulerCharacteristic_eq

/-- The place of the suture on the torus. -/
def suturePlace : Circle × Circle := torusPoint (Real.pi / 2, 0)

/-- The suture lies at the level `1`. -/
theorem bowl_suturePlace : bowl suturePlace = 1 := by
  rw [suturePlace, bowl_torusPoint, Real.cos_pi_div_two, Real.cos_zero]
  norm_num

/-- The suture lies over one place of the torus. -/
theorem sutures_iff {h : Hole g A} {p : h.flip} :
    h.height p = 0 ∧ h.sign p = 0 ↔ p.1.2 = suturePlace := by
  constructor
  · rintro ⟨h0, h1⟩
    have h2 : bowl p.1.2 = (p.1.2.1 : ℂ).im := sub_eq_zero.1 h0
    have h3 : (p.1.2.2 : ℂ).im = 0 := by simpa [sign] using h1
    have h4 := (h.depth_nonneg p.1.1).trans_eq (mem_flip_iff.1 p.2)
    have h5 := re_sq_add_im_sq p.1.2.1
    have h6 := re_sq_add_im_sq p.1.2.2
    have h7 : 3 - 2 * (p.1.2.1 : ℂ).re - 2 * (p.1.2.2 : ℂ).re = (p.1.2.1 : ℂ).im := h2
    rw [h3] at h6
    have h8 : (p.1.2.2 : ℂ).re = 1 := by
      have h9 : ((p.1.2.2 : ℂ).re - 1) * ((p.1.2.2 : ℂ).re + 1) = 0 := by linarith
      rcases mul_eq_zero.1 h9 with h9 | h9
      · linarith
      · have h10 := (Complex.re_le_norm _).trans_eq (Circle.norm_coe p.1.2.1)
        have h11 := (abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe p.1.2.1))).2
        linarith
    have h10 : (p.1.2.1 : ℂ).re = 0 := by
      have h9 : (p.1.2.1 : ℂ).re * (5 * (p.1.2.1 : ℂ).re - 4) = 0 := by
        rw [← h7, h8] at h5
        linarith
      rcases mul_eq_zero.1 h9 with h9 | h9
      · exact h9
      · linarith
    refine Prod.ext (Circle.ext (Complex.ext ?_ ?_)) (Circle.ext (Complex.ext ?_ ?_))
    · exact h10.trans ((re_circleExp _).trans Real.cos_pi_div_two).symm
    · refine Eq.trans ?_ ((im_circleExp _).trans Real.sin_pi_div_two).symm
      linarith
    · exact h8.trans ((re_circleExp _).trans Real.cos_zero).symm
    · exact h3.trans ((im_circleExp _).trans Real.sin_zero).symm
  · intro h0
    rw [height, sign, h0, cut, bowl_suturePlace, suturePlace, torusPoint, im_circleExp,
      im_circleExp, Real.sin_pi_div_two, Real.sin_zero]
    norm_num

/-- The suture. -/
def suture (h : Hole g A) : C(Circle, h.flip) :=
  ⟨fun z => ⟨(h.point (z, 1), suturePlace), mem_flip_iff.2
    ((h.depth_point z 1 (by norm_num)).trans bowl_suturePlace.symm)⟩, Continuous.subtype_mk
      ((h.contMDiffOn_point.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
        fun z => by norm_num).prodMk continuous_const) _⟩

/-- The suture is a simple closed curve. -/
theorem injective_suture (h : Hole g A) : Injective h.suture :=
  LeftInverse.injective (g := fun p => h.angle p.1.1) fun z => h.angle_point z 1 (by norm_num)

/-- The suture is the part of the edge on which the sign vanishes. -/
theorem range_suture (h : Hole g A) : range h.suture = {p | h.height p = 0 ∧ h.sign p = 0} := by
  ext p
  rw [mem_ofPred, sutures_iff]
  constructor
  · rintro ⟨z, rfl⟩
    rfl
  · intro hp
    have h0 : h.depth p.1.1 = 1 := (mem_flip_iff.1 p.2).trans (hp ▸ bowl_suturePlace)
    refine ⟨h.angle p.1.1, Subtype.ext (Prod.ext ?_ hp.symm)⟩
    have h1 := h.point_angle p.1.1 (by norm_num [h0])
    rwa [h0] at h1

section Piece

variable [IsManifold (𝓡 2) ∞ A] [CompactSpace A]

/-- The positive part of the edge. -/
theorem rPlus_piece (h : Hole g A) : h.piece.rPlus = {p | h.height p = 0 ∧ 0 ≤ 1 * h.sign p} :=
  ext fun p => and_congr_right' (by rw [one_mul]; rfl)

/-- The negative part of the edge. -/
theorem rMinus_piece (h : Hole g A) : h.piece.rMinus = {p | h.height p = 0 ∧ 0 ≤ -1 * h.sign p} :=
  ext fun p => and_congr_right' (by rw [neg_one_mul, neg_nonneg]; rfl)

/-- Every component of the edge has the suture. -/
theorem hasEdgeSutures_piece (h : Hole g A) : h.piece.HasEdgeSutures := by
  intro p hp
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * h.sign p := by
    rcases le_total 0 (h.sign p) with h2 | h2
    · exact ⟨1, .inl rfl, by rwa [one_mul]⟩
    · exact ⟨-1, .inr rfl, by rwa [neg_one_mul, neg_nonneg]⟩
  have := (h.isOfType 1 (by norm_num)).connectedSpace
  have h2 := (sutures_iff (p := h.suture 1)).2 rfl
  have h3 : IsPreconnected {p : h.flip | h.height p = 0 ∧ 0 ≤ σ * h.sign p} :=
    (isConnected_iff_connectedSpace.2 ((h.edgeHomeomorph hσ).surjective.connectedSpace
      (h.edgeHomeomorph hσ).continuous)).isPreconnected
  exact ⟨h.suture 1, h3.subset_connectedComponentIn ⟨hp, hs⟩ (fun q hq => hq.1)
    ⟨h2.1, by rw [h2.2, mul_zero]⟩, h2⟩

/-- The edge is not empty. -/
theorem nonempty_edge_piece (h : Hole g A) : h.piece.edge.Nonempty :=
  ⟨h.suture 1, (sutures_iff.2 rfl).1⟩

/-- **The piece of the flip manifold is taut.** -/
theorem isTaut_piece [T2Space A] [PathConnectedSpace A] (h : Hole g A) (hg : 1 ≤ g)
    {c : C(Circle, A)} (hc : ¬ c.Nullhomotopic) (o : Manifold.Orientation (𝓡 3) h.flip) :
    h.piece.IsTaut := by
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 8 := by norm_num
  have hp : Canon.eulerCharacteristic h.piece.rPlus = Canon.surfaceEulerChar g 1 := by
    rw [h.rPlus_piece]
    exact h.eulerCharacteristic_edge (.inl rfl)
  have hm : Canon.eulerCharacteristic h.piece.rMinus = Canon.surfaceEulerChar g 1 := by
    rw [h.rMinus_piece]
    exact h.eulerCharacteristic_edge (.inr rfl)
  refine ⟨h.spheresBoundBalls_piece hg hc o, hp.trans hm.symm, fun f hf => ?_⟩
  have : SecondCountableTopology h.flip :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) h.flip
  have hd {p : h.flip} (hp : p ∈ h.piece.sutures) : h.depth p.1.1 = 1 := by
    rw [mem_flip_iff.1 p.2, sutures_iff.1 hp, bowl_suturePlace]
  have h2 := eulerCharacteristic_le (Canon.isOrientableManifold_of_manifoldOrientation o.toOther) hf
    h.injective_suture h.range_suture (h.isOfType 1 h1)
    (r := fun p => ⟨h.push p.1.1, depth_push_le _⟩)
    (Continuous.subtype_mk (continuousOn_push.comp_continuous (continuous_fst.comp
      continuous_subtype_val) fun p => ?_) _).continuousOn (fun p hp q hq h2 => ?_) fun p hp => ?_
  · rw [hp, Canon.surfaceEulerChar]
    omega
  · exact (mem_flip_iff.1 p.2).trans_lt ((bowl_le _).trans_lt (by norm_num))
  · have h3 : h.push p.1.1 = h.push q.1.1 := congrArg Subtype.val h2
    rw [push_of_le (hd hp).le, push_of_le (hd hq).le] at h3
    exact Subtype.ext (Prod.ext h3 ((sutures_iff.1 hp).trans (sutures_iff.1 hq).symm))
  · exact not_isPlanarAt h1 ((congrArg h.depth (push_of_le (hd hp).le)).trans (hd hp))

end Piece

end Hole

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.

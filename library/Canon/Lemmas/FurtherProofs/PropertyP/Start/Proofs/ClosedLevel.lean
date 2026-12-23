/-
The level minus one of the squeezed angle outside the first piece is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.ClosedTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected

/-!
# The level of the squeezed angle

Outside the first piece the squeezed angle is `-1` on a fibre of the angle over the torus part and a
collar of it, which is connected.

## Main results

* `FurtherProofs.PropertyP.IsSqueezedAngle.isPreconnected_level`
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.Sutured FarFloer.FibredDetection GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP.IsSqueezedAngle

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {L : _root_.Knot.Link (𝓡 3) SphereThree 1} {T : _root_.Knot.Tube L} {ε q : ℝ}
  {h : Closed T → ℝ} {G : Closed T → ℂ}

/-- The points outside the open exterior are outside the side. -/
theorem neg_of_notMem (H : IsSqueezedAngle T E φ ε q h G) {p : Closed T}
    (hp : p ∉ range (gluing T).inl) : h p < 0 := by
  rw [(H.eventually_eq_neg p hp).self_of_nhds]
  exact neg_lt_zero.2 H.pos

/-- The part of the exterior outside the side. -/
theorem neg_inclM_iff (H : IsSqueezedAngle T E φ ε q h G) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (x : Shell T) : h (inclM x) < 0 ↔ E.cutHeight φ ε x.val < 0 := by
  have h0 : 0 ≤ E.height x.val := (mem_exterior_iff_height T hX hT _).1 (x : ↥T.exterior).2
  have h1 := cutGauge_le hX h0
  have h2 : 0 ≤ Piece.cutGauge φ x.val := Complex.normSq_nonneg _
  have hε := H.pos
  have hlow : E.height x.val < ε / 8 → E.cutHeight φ ε x.val < 0 := fun h => by
    rw [Piece.cutHeight]
    nlinarith
  rcases mem_exteriorInterior_or x with hx | ⟨t, w, hw, hx⟩
  · rw [inclM, dif_pos hx]
    rcases lt_or_ge (E.height x.val) (ε / 8) with h3 | h3
    · exact iff_of_true ((H.le_neg ⟨x.val, hx⟩ h3).trans_lt (by linarith)) (hlow h3)
    · rw [H.eq_cutHeight ⟨x.val, hx⟩ h3]
  · refine iff_of_true ?_ (hlow ?_)
    · rw [inclM_of_norm_eq hw hx]
      exact H.neg_of_notMem (inr_notMem_range_inl T (hx ▸ toPiece_boundary_notMem hw))
    · rw [hx, show T 0 (t, w) = _ from hT t w, hX.height_tube _ w (by rw [hw]; norm_num), hw]
      linarith

/-- **The level is connected.** -/
theorem isPreconnected_level (H : IsSqueezedAngle T E φ ε q h G) (hX : IsSurfaceExterior F τ E φ)
    (hT : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) :
    IsPreconnected {p | h p < 0 ∧ G p = -1} := by
  set z : Circle := ⟨ofHalfAngle q, mem_sphere_zero_iff_norm.2 (norm_ofHalfAngle q)⟩
  have hz : (z : ℂ) = ofHalfAngle q := rfl
  have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hq : 0 < 1 + q ^ 2 := by positivity
  set η := ε * (1 + q ^ 2) / 4
  have hη : 0 < η := div_pos (mul_pos H.pos hq) four_pos
  have hη1 : η < 1 := by
    have := H.mul_lt_four
    simp only [η]
    linarith
  have hcut : ∀ x, φ x = z → (E.cutHeight φ ε x < 0 ↔ E.height x < η) := fun x hx => by
    rw [Piece.cutHeight, Piece.cutGauge, hx, hz, normSq_ofHalfAngle_sub_one, sub_neg,
      div_mul_eq_mul_div, div_lt_iff₀ hq, lt_div_iff₀ four_pos, mul_comm]
  have hA : IsConnected ((fun a : Circle × ℝ => toSphereThree (τ (a.1, a.2 * z))) ''
      (univ ×ˢ Ico 1 (Real.sqrt (1 + η)))) := by
    refine (isConnected_univ.prod (isConnected_Ico (Real.lt_sqrt_of_sq_lt (by linarith)))).image _
      (Continuous.continuousOn ?_)
    exact hX.isSeifertFramedTube.1.isOpenEmbedding.continuous.comp
      (continuous_fst.prodMk ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hn : ∀ {r : ℝ}, 1 ≤ r → ‖(r * z : ℂ)‖ = r := fun {r} hr => by
    rw [norm_mul, hz1, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hA' : (fun a : Circle × ℝ => toSphereThree (τ (a.1, a.2 * z))) ''
      (univ ×ˢ Ico 1 (Real.sqrt (1 + η))) =
      {x | 0 ≤ E.height x ∧ E.cutHeight φ ε x < 0 ∧ φ x = z} := by
    ext x
    constructor
    · rintro ⟨⟨a, r⟩, ⟨-, hr1, hr2⟩, rfl⟩
      have hr3 : r ^ 2 < 1 + η := (Real.lt_sqrt (by linarith)).1 hr2
      have hr4 : ‖(r * z : ℂ)‖ < 2 := by
        rw [hn hr1]
        nlinarith
      have hφ : φ (toSphereThree (τ (a, r * z))) = z := by
        rw [hX.angle_tube a _ (by rw [hn hr1]; linarith) hr4, hn hr1,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]
      simp only [mem_ofPred_eq, hcut _ hφ, hX.height_tube a _ hr4, hn hr1]
      exact ⟨by nlinarith, by linarith, hφ⟩
    · rintro ⟨h0, h1, hφ⟩
      rw [hcut _ hφ] at h1
      obtain ⟨a, w, rfl, hw1, hw2⟩ := exists_tube_of_height_lt hX h0 (h1.trans hη1)
      rw [hX.height_tube a w hw2] at h1
      rw [hX.angle_tube a w (by linarith) hw2] at hφ
      refine ⟨(a, ‖w‖), ⟨mem_univ _, hw1, Real.lt_sqrt_of_sq_lt (by linarith)⟩, ?_⟩
      show toSphereThree (τ (a, ‖w‖ * z)) = _
      rw [← hφ, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by linarith))]
  have h1 := isConnected_preimage_closedAngle T hX hT (S := {z}) (R := {p | h p < 0})
    isConnected_singleton (fun p hp => H.neg_of_notMem hp) (by
      refine (congrArg IsConnected (ext fun x => ?_)).mp
        (isConnected_shell T hX hT (hA' ▸ hA) fun x hx => hx.1)
      simp only [image_singleton, mem_singleton_iff, mem_ofPred_eq, H.neg_inclM_iff hX hT]
      exact and_iff_right ((mem_exterior_iff_height T hX hT _).1 (x : ↥T.exterior).2))
  simpa only [image_singleton, mem_singleton_iff, mem_ofPred_eq, H.eq_neg_one_iff] using
    h1.isPreconnected

end FurtherProofs.PropertyP.IsSqueezedAngle

end

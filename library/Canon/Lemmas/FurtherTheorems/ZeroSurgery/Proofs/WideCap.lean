/-
The discs of a filling with a collar.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.EdgeParts

/-!
# The discs of a filling with a collar

The discs that a filling adds to the edge of a piece are contained in larger discs of the edge, by
the collars of their rims.

## Main results

* `FurtherTheorems.ZeroSurgery.IsOneCap.exists_wideCap`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M} {c : Circle × ℝ → N} {f : Bool → ℂ → M}

/-- The direction of a point of the plane. -/
private theorem exists_direction : ∃ d : ℂ → Circle, ContinuousOn d {0}ᶜ ∧
    ∀ w ≠ 0, (‖w‖ : ℂ) * d w = w := by
  have h (w : ℂ) (hw : w ≠ 0) : w / ‖w‖ ∈ Submonoid.unitSphere ℂ := by
    rw [← SetLike.mem_coe, Submonoid.coe_unitSphere, mem_sphere_zero_iff_norm, norm_div,
      Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw)]
  classical
  let d : ℂ → Circle := fun w => if hw : w = 0 then 1 else ⟨w / ‖w‖, h w hw⟩
  have hd (w : ℂ) (hw : w ≠ 0) : (d w : ℂ) = w / ‖w‖ :=
    congrArg Subtype.val (show d w = ⟨w / ‖w‖, h w hw⟩ from dif_neg hw)
  refine ⟨d, IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
    (f := fun w : ℂ => w / ‖w‖) (continuousOn_id.div (Complex.continuous_ofReal.comp
      continuous_norm).continuousOn fun w hw => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
    hd), fun w hw => ?_⟩
  rw [hd w hw, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))]

/-- **The discs with collars.**  Each disc of the filling is the part of radius one of a disc of
radius two that is embedded in a part of the edge, off the sutures. -/
theorem IsOneCap.exists_wideCap (hc : IsOneCap ι P Q c f) (hQ : IsFilling ι γ P Q) (b : Bool) :
    ∃ F : ℂ → M, ContinuousOn F (closedBall 0 2) ∧ InjOn F (closedBall 0 2) ∧
      F '' closedBall 0 1 = f b '' closedBall 0 1 ∧
      ∀ w ∈ closedBall (0 : ℂ) 2, Q.height (F w) = 0 ∧ 0 < Piece.sideSign b * Q.sign (F w) := by
  obtain ⟨d, hd, hdw⟩ := exists_direction
  obtain ⟨hιc, hιi⟩ := continuousOn_injOn_side hQ
  set s := Piece.sideSign b
  have hs : s = 1 ∨ s = -1 := by cases b <;> simp [s, Piece.sideSign]
  have hsm {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) : s * r ∈ Icc (-2 : ℝ) 2 := by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith [hr.1, hr.2]
  -- the collar of the rim
  let k : Circle × ℝ → M := fun p => ι (c (p.1, s * p.2))
  have hcore (z : Circle) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 2) : c (z, s * r) ∈ coreEdge P c := by
    refine ⟨hc.mapsTo ⟨trivial, hsm hr⟩, fun ⟨p, ⟨_, hp⟩, h⟩ => ?_⟩
    have h1 := congrArg Prod.snd (hc.injOn ⟨trivial, Icc_subset_Icc (by norm_num) (by norm_num)
      (Ioo_subset_Icc_self hp)⟩ ⟨trivial, hsm hr⟩ h)
    rw [h1] at hp
    rcases hs with h | h <;> rw [h] at hp <;> linarith [hp.1, hp.2, hr.1]
  have hkc : ContinuousOn k (univ ×ˢ Icc 1 2) :=
    hιc.comp (hc.continuousOn.comp (by fun_prop) fun p hp => ⟨trivial, hsm hp.2⟩)
      fun p hp => Piece.edge_subset_side (hcore p.1 hp.2).1
  have hki : InjOn k (univ ×ˢ Icc 1 2) := fun p hp q hq h => by
    have h1 := hc.injOn ⟨trivial, hsm hp.2⟩ ⟨trivial, hsm hq.2⟩ (hιi
      (Piece.edge_subset_side (hcore p.1 hp.2).1) (Piece.edge_subset_side (hcore q.1 hq.2).1) h)
    obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
    exact Prod.ext h2 (mul_left_cancel₀ (by rcases hs with h | h <;> simp [h]) h3)
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) 2 := by norm_num
  have hex (w : Circle) : ∃ z, k (z, 1) = f b w := by
    obtain ⟨_, ⟨⟨z, t⟩, ⟨-, rfl⟩, rfl⟩, hz⟩ :=
      (hc.rim_cap b).le ⟨w, mem_sphere_zero_iff_norm.2 (Circle.norm_coe w), rfl⟩
    exact ⟨z, by rw [← hz, ← mul_one (Piece.sideSign b)]⟩
  choose ρ hρ using hex
  have hρc : Continuous ρ := by
    have h2 : IsClosedEmbedding fun z => k (z, 1) :=
      (hkc.comp_continuous (by fun_prop) fun z => ⟨trivial, h1⟩).isClosedEmbedding fun z w h =>
        congrArg Prod.fst (hki ⟨trivial, h1⟩ ⟨trivial, h1⟩ h)
    refine h2.isInducing.continuous_iff.2 (((hc.continuousOn_cap b).comp_continuous
      continuous_subtype_val fun w => ?_).congr fun w => (hρ w).symm)
    exact mem_closedBall_zero_iff.2 (Circle.norm_coe w).le
  have hρi : Injective ρ := fun z w h => Circle.ext (hc.injOn_cap b
    (mem_closedBall_zero_iff.2 (Circle.norm_coe z).le)
    (mem_closedBall_zero_iff.2 (Circle.norm_coe w).le) (by rw [← hρ, ← hρ, h]))
  let F : ℂ → M := fun w => if ‖w‖ ≤ 1 then f b w else k (ρ (d w), ‖w‖)
  have hF1 : EqOn F (f b) (closedBall 0 1) := fun w hw => if_pos (mem_closedBall_zero_iff.1 hw)
  have hF2 {w : ℂ} (hw : 1 ≤ ‖w‖) : F w = k (ρ (d w), ‖w‖) := by
    rcases hw.eq_or_lt with h | h
    · have h2 := hdw w (norm_ne_zero_iff.1 (by linarith))
      rw [← h, Complex.ofReal_one, one_mul] at h2
      rw [hF1 (mem_closedBall_zero_iff.2 h.symm.le), ← h, hρ, h2]
    · exact if_neg h.not_ge
  have hF3 {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 2) (h : 1 ≤ ‖w‖) : ‖w‖ ∈ Icc (1 : ℝ) 2 :=
    ⟨h, mem_closedBall_zero_iff.1 hw⟩
  refine ⟨F, ?_, ?_, hF1.image_eq, ?_⟩
  · have h2 : ContinuousOn F (closedBall 0 2 ∩ {w | 1 ≤ ‖w‖}) :=
      (hkc.comp (((hρc.comp_continuousOn hd).mono fun w hw => norm_ne_zero_iff.1
        (zero_lt_one.trans_le hw.2).ne').prodMk continuous_norm.continuousOn)
          fun w hw => ⟨trivial, hF3 hw.1 hw.2⟩).congr fun w hw => hF2 hw.2
    refine (((hc.continuousOn_cap b).congr hF1).union_of_isClosed h2 isClosed_closedBall
      (isClosed_closedBall.inter (isClosed_le continuous_const continuous_norm))).mono ?_
    intro w hw
    rcases le_total ‖w‖ 1 with h | h
    exacts [.inl (mem_closedBall_zero_iff.2 h), .inr ⟨hw, h⟩]
  · have hne {w w' : ℂ} (hw : ‖w‖ < 1) (hw' : w' ∈ closedBall (0 : ℂ) 2) (h : 1 ≤ ‖w'‖) :
        F w ≠ F w' := fun h2 => by
      rw [hF1 (mem_closedBall_zero_iff.2 hw.le), hF2 h] at h2
      exact (hc.core _ (hcore (ρ (d w')) (hF3 hw' h))).2 b ⟨w, mem_ball_zero_iff.2 hw, h2⟩
    intro w hw w' hw' h
    rcases lt_or_ge ‖w‖ 1 with h2 | h2 <;> rcases lt_or_ge ‖w'‖ 1 with h3 | h3
    · have h4 := mem_closedBall_zero_iff.2 h2.le
      have h5 := mem_closedBall_zero_iff.2 h3.le
      rw [hF1 h4, hF1 h5] at h
      exact hc.injOn_cap b h4 h5 h
    · exact absurd h (hne h2 hw' h3)
    · exact absurd h.symm (hne h3 hw h2)
    · rw [hF2 h2, hF2 h3] at h
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 (hki ⟨trivial, hF3 hw h2⟩ ⟨trivial, hF3 hw' h3⟩ h)
      rw [← hdw w (norm_ne_zero_iff.1 (by linarith)), ← hdw w' (norm_ne_zero_iff.1 (by linarith)),
        hρi h4, show ‖w‖ = ‖w'‖ from h5]
  · intro w hw
    rcases lt_or_ge ‖w‖ 1 with h | h
    · rw [hF1 (mem_closedBall_zero_iff.2 h.le)]
      exact hc.mapsTo_cap b (mem_ball_zero_iff.2 h)
    · rw [hF2 h]
      have h2 := hF3 hw h
      have h3 := hcore (ρ (d w)) h2
      have h4 := (hc.core _ h3).1
      obtain ⟨h5, h6⟩ := hQ.sign _ h3.1 h4
      obtain ⟨h7, h8⟩ := hc.sign (ρ (d w)) _ (hsm h2)
      refine ⟨h4, show 0 < s * Q.sign (ι (c (ρ (d w), s * ‖w‖))) from ?_⟩
      rcases hs with h9 | h9
      · rw [show s * Q.sign (ι (c (ρ (d w), s * ‖w‖))) = Q.sign (ι (c (ρ (d w), s * ‖w‖))) by
          rw [h9, one_mul]]
        exact h5.1 (h7.2 (by rw [h9]; linarith))
      · have h10 : Q.sign (ι (c (ρ (d w), s * ‖w‖))) < 0 :=
          lt_of_le_of_ne (not_lt.1 fun h10 => by
            have := h7.1 (h5.2 h10)
            rw [h9] at this
            linarith) fun h10 => by
            have := h8.1 (h6.2 h10)
            rw [h9] at this
            linarith
        rw [show s * Q.sign (ι (c (ρ (d w), s * ‖w‖))) = -Q.sign (ι (c (ρ (d w), s * ‖w‖))) by
          rw [h9, neg_one_mul]]
        linarith

end FurtherTheorems.ZeroSurgery

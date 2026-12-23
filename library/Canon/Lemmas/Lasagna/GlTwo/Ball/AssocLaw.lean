/-
An insertion inside the ball of an insertion.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Assoc
import Canon.Lemmas.Lasagna.GlTwo.Ball.Avoid

/-!
# Insertions associate

A small ball runs inside the outer one to its far side, then the outer ball shrinks and runs past
the link: this ends in linear position.

## Main results

* `Lasagna.GlTwo.runCentre`, `Lasagna.GlTwo.growPath`: balls that run first and grow then;
* `SphereTheory.ballProd_assoc`.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The centres of a ball that runs along `γ` and then rests. -/
def runCentre (γ : ℝ → R3) (u : ℝ) : R3 := γ (Real.smoothTransition (2 * u))

/-- The radii of a ball that rests at `η` and then grows to `ρ`. -/
def growPath (η ρ u : ℝ) : ℝ := η + Real.smoothTransition (2 * u - 1) * (ρ - η)

theorem contDiff_runCentre {γ : ℝ → R3} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (runCentre γ) :=
  hγ.comp (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem contDiff_growPath (η ρ : ℝ) : ContDiff ℝ ∞ (growPath η ρ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_const)

theorem growPath_pos {η ρ : ℝ} (hη : 0 < η) (hρ : η ≤ ρ) (u : ℝ) : 0 < growPath η ρ u :=
  lt_add_of_pos_of_le hη (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.2 hρ))

@[simp] theorem runCentre_zero (γ : ℝ → R3) : runCentre γ 0 = γ 0 := by simp [runCentre]

@[simp] theorem runCentre_one (γ : ℝ → R3) : runCentre γ 1 = γ 1 := by
  simp [runCentre, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 by norm_num)]

@[simp] theorem growPath_zero (η ρ : ℝ) : growPath η ρ 0 = η := by
  simp [growPath, Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num)]

@[simp] theorem growPath_one (η ρ : ℝ) : growPath η ρ 1 = ρ := by
  simp [growPath, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 - 1 by norm_num)]

/-- Such a ball stays in the small balls along the path or in the last one. -/
theorem closedBall_runCentre_subset {γ : ℝ → R3} {η ε ρ : ℝ} (hε : ε ≤ η) (hερ : ε ≤ ρ)
    {U : Set R3} (hrun : ∀ u ∈ Icc (0 : ℝ) 1, closedBall (γ u) η ⊆ U)
    (hend : closedBall (γ 1) ρ ⊆ U) (u : ℝ) :
    closedBall (runCentre γ u) (growPath ε ρ u) ⊆ U := by
  rcases le_total u (1 / 2) with hu | hu
  · refine (closedBall_subset_closedBall ?_).trans
      (hrun _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    simp [growPath, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * u - 1 ≤ 0), hε]
  · refine (closedBall_subset_closedBall ?_).trans
      ((show closedBall (runCentre γ u) ρ ⊆ U from ?_))
    · rw [growPath]
      nlinarith [mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one (2 * u - 1)))
        (sub_nonneg.2 hερ)]
    · rw [runCentre, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * u)]
      exact hend

/-- A closed ball inside an open one is that much smaller. -/
theorem norm_add_lt_of_closedBall_subset {o o' : R3} {ρ ρ' : ℝ} (hρ' : 0 < ρ')
    (h : closedBall o' ρ' ⊆ ball o ρ) : ‖o' - o‖ + ρ' < ρ := by
  obtain ⟨e, he, hd⟩ : ∃ e : R3, ‖e‖ = 1 ∧ o' - o = ‖o' - o‖ • e := by
    rcases eq_or_ne (o' - o) 0 with h0 | h0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by rw [h0, norm_zero, zero_smul]⟩
    · exact ⟨‖o' - o‖⁻¹ • (o' - o), norm_smul_inv_norm h0,
        by rw [smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]⟩
  have hm : o' + ρ' • e ∈ closedBall o' ρ' := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one,
      Real.norm_of_nonneg hρ'.le]
  have h1 := h hm
  rw [mem_ball, dist_eq_norm, add_sub_right_comm, hd, ← add_smul, norm_smul, he, mul_one,
    Real.norm_of_nonneg (by positivity)] at h1
  exact h1

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (P : SplitProduct A)
  {L K M : SpaceLink} {o o' : R3} {ρ ρ' : ℝ}

/-- With a plane between the middle link and the inner ball: shrink and run past the first link. -/
theorem SphereTheory.associatesAt_of_plane {c : ℝ} (hL : Disjoint L.2.carrier (closedBall o ρ))
    (hρ : 0 < ρ) (hρ' : 0 < ρ') (hin : closedBall o' ρ' ⊆ ball o ρ)
    (hK : ∀ y ∈ K.2.carrier, y 0 < c) (hKout : Disjoint K.2.carrier (closedBall o' ρ'))
    (hc : c + ρ' ≤ o' 0) (hcρ : o 0 - ρ ≤ c) :
    B.AssociatesAt P L K M o ρ o' ρ' := by
  have hlt := norm_add_lt_of_closedBall_subset hρ' hin
  obtain ⟨R, hR, hLR⟩ := L.2.exists_forall_norm_le
  set p : R3 := EuclideanSpace.single 0 (R + 1)
  have hp0 : p 0 = R + 1 := by simp [p]
  have hbound : ∀ y ∈ L.2.carrier, y 0 ≤ R := fun y hy => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    exact ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le
      (PiLp.norm_apply_le _ 0))).trans (hLR i t)
  obtain ⟨γ, η₀, hγ, hη₀, hγ0, hγ1, hrun⟩ := exists_ball_path isOpen_univ convex_univ L
    (S := ∅) finite_empty (mem_univ p) (mem_univ o)
    (by simpa using fun h => by linarith [hbound p h, hp0])
    (by simpa using disjoint_right.1 hL (mem_closedBall_self hρ.le))
  set η := min η₀ (min ρ (1 / 2))
  have hη : 0 < η := lt_min hη₀ (lt_min hρ (by norm_num))
  have hηρ : η ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  set O := runCentre γ
  set r := growPath η ρ
  have hr : ∀ u, 0 < r u := growPath_pos hη hηρ
  set O' : ℝ → R3 := fun u => O u + (r u / ρ) • (o' - o)
  set r' : ℝ → ℝ := fun u => r u / ρ * ρ'
  have hO : ContDiff ℝ ∞ O := contDiff_runCentre hγ
  have hrd : ContDiff ℝ ∞ r := contDiff_growPath η ρ
  have hO1 : O 1 = o := (runCentre_one γ).trans hγ1
  have hr1 : r 1 = ρ := growPath_one η ρ
  have hO'1 : O' 1 = o' := by simp [O', hO1, hr1, div_self hρ.ne']
  have hr'1 : r' 1 = ρ' := by simp [r', hr1, div_self hρ.ne']
  have hO0 : O 0 = p := (runCentre_zero γ).trans hγ0
  have hr0 : r 0 = η := growPath_zero η ρ
  have key := B.associatesAt_of_move P (L := L) (K := K) (M := M) (o := O) (ρ := r) (o' := O')
    (ρ' := r') hO hrd hr (hO.add ((hrd.div_const ρ).smul contDiff_const))
    ((hrd.div_const ρ).mul contDiff_const) (fun u => mul_pos (div_pos (hr u) hρ) hρ')
    (fun u _ => disjoint_right.2 fun x hx => closedBall_runCentre_subset (U := L.2.carrierᶜ)
      (min_le_left _ _) hηρ (fun v hv z hz hz' => ((hrun v hv) hz).2 (Or.inl hz'))
      (by rw [hγ1]; exact fun z hz hz' => disjoint_left.1 hL hz' hz) u hx)
    (fun u _ x hx => by
      rw [mem_ball, dist_eq_norm]
      rw [mem_closedBall, dist_eq_norm] at hx
      have hs : 0 < r u / ρ := div_pos (hr u) hρ
      calc ‖x - O u‖ = ‖(x - O' u) + (r u / ρ) • (o' - o)‖ := by congr 1; simp [O']; abel
        _ ≤ ‖x - O' u‖ + ‖(r u / ρ) • (o' - o)‖ := norm_add_le _ _
        _ ≤ r u / ρ * ρ' + r u / ρ * ‖o' - o‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs.le]; gcongr
        _ < r u / ρ * ρ := by rw [← mul_add, add_comm ρ']; exact mul_lt_mul_of_pos_left hlt hs
        _ = r u := div_mul_cancel₀ _ hρ.ne')
    (fun u _ y hy hy' => by
      rw [mem_closedBall, dist_eq_norm, hr1, hO1, show O u + (r u / ρ) • (y - o) - O' u =
        (r u / ρ) • (y - o') by simp [O']; module, norm_smul,
        Real.norm_of_nonneg (div_pos (hr u) hρ).le] at hy'
      exact disjoint_left.1 hKout hy (by
        rw [mem_closedBall, dist_eq_norm]
        exact le_of_mul_le_mul_left hy' (div_pos (hr u) hρ)))
    fun K₀ M₀ hK₀ => B.associatesAt_linear P (c₁ := R + 1 / 2)
      (c₂ := p 0 + η / ρ * (c - o 0)) (fun y hy => by linarith [hbound y hy])
      (by rw [hO0, hr0, hp0]; linarith) (fun w hw => ?_) ?_ ?_
  · rwa [hO1, hr1, hO'1, hr'1] at key
  · have h1 := hK _ (hK₀ w hw)
    simp only [carryBall, hO1, hr1, hO0, hr0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] at h1
    have h2 := mul_lt_mul_of_pos_left (show ρ / η * (w 0 - p 0) < c - o 0 by linarith)
      (div_pos hη hρ)
    have e : η / ρ * (ρ / η) = 1 := by field_simp
    rw [← mul_assoc, e, one_mul] at h2
    linarith
  · simp only [O', r', hO0, hr0, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (show c - o 0 + ρ' ≤ o' 0 - o 0 by linarith)
      (div_pos hη hρ).le]
  · have h1 := mul_le_mul_of_nonneg_left (show -ρ ≤ c - o 0 by linarith) (div_pos hη hρ).le
    rw [mul_neg, div_mul_cancel₀ _ hρ.ne'] at h1
    linarith

/-- **An insertion inside the ball of an insertion.** -/
theorem SphereTheory.ballProd_assoc (h : IsBallSplit L K o ρ) (hKM : IsBallSplit K M o' ρ')
    (h₁ : IsBallSplit (L.insert K h) M o' ρ') (h₂ : IsBallSplit L (K.insert M hKM) o ρ)
    (hin : closedBall o' ρ' ⊆ ball o ρ)
    (C : Knot.LinkCobordism ((L.insert K h).insert M h₁).2 (L.insert (K.insert M hKM) h₂).2)
    (hC : IsProductOver C) {a b c ab bc d : ℤ} (hab : a + b = ab) (hbc : b + c = bc)
    (e₁ : ab + c = d) (e₂ : a + bc = d) (x : A.space L a) (y : A.space K b) (z : A.space M c) :
    A.map C d (B.ballProd P h₁ e₁ (B.ballProd P h hab x y) z) =
      B.ballProd P h₂ e₂ x (B.ballProd P hKM hbc y z) := by
  obtain ⟨δ, hδ, hKδ⟩ := K.2.isCompact_carrier.exists_forall_le' (a := (0 : ℝ))
    ((continuous_const.sub (by fun_prop : Continuous fun w : R3 => w 0)).continuousOn)
    (f := fun w : R3 => o 0 + ρ - w 0) fun w hw => by
      have h1 := h.1 hw
      rw [mem_ball, dist_eq_norm] at h1
      have h2 := (PiLp.norm_apply_le (w - o) 0).trans_lt h1
      rw [Real.norm_eq_abs, PiLp.sub_apply] at h2
      linarith [(abs_lt.1 h2).2]
  set δ' := min δ ρ
  have hδ' : 0 < δ' := lt_min hδ h.pos
  have hδρ : δ' ≤ ρ := min_le_right _ _
  set c₂ := o 0 + ρ - δ' / 2
  set p : R3 := o + (ρ - δ' / 4) • EuclideanSpace.single 0 1
  have hp0 : p 0 = o 0 + ρ - δ' / 4 := by simp [p]; ring
  have hKc : ∀ w ∈ K.2.carrier, w 0 < c₂ := fun w hw => by
    show w 0 < o 0 + ρ - δ' / 2
    linarith [hKδ w hw, min_le_left δ ρ, hδ']
  have hpO : p ∈ ball o ρ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by linarith), PiLp.norm_single, norm_one, mul_one]
    linarith
  obtain ⟨γ, η₀, hγ, hη₀, hγ0, hγ1, hrun⟩ := exists_ball_path isOpen_ball (convex_ball o ρ) K
    (S := ∅) finite_empty hpO (hin (mem_closedBall_self hKM.pos.le))
    (by simpa using fun hp => absurd (hKc p hp) (by simp only [hp0, c₂]; linarith))
    (by simpa using disjoint_right.1 hKM.2.1 (mem_closedBall_self hKM.pos.le))
  set η := min η₀ (min ρ' (δ' / 4))
  have hη : 0 < η := lt_min hη₀ (lt_min hKM.pos (by positivity))
  have hηρ : η ≤ ρ' := (min_le_right _ _).trans (min_le_left _ _)
  have hU := closedBall_runCentre_subset (U := ball o ρ \ K.2.carrier) (min_le_left η₀ _) hηρ
    (fun v hv x hx => ⟨((hrun v hv) hx).1, fun hx' => ((hrun v hv) hx).2 (Or.inl hx')⟩)
    (by rw [hγ1]; exact fun x hx => ⟨hin hx, fun hx' => disjoint_left.1 hKM.2.1 hx' hx⟩)
  have key := B.associatesAt_of_move P (L := L) (K := K) (M := M) (o := fun _ => o)
    (ρ := fun _ => ρ) (o' := runCentre γ) (ρ' := growPath η ρ') contDiff_const contDiff_const
    (fun _ => h.pos) (contDiff_runCentre hγ) (contDiff_growPath η ρ') (growPath_pos hη hηρ)
    (fun _ _ => h.2.1) (fun u _ => (hU u).trans sdiff_subset)
    (fun u _ y hy hy' => (hU u hy').2 (by simpa [div_self h.pos.ne'] using hy))
    fun K₀ M₀ hK₀ => ?_
  · simp only [runCentre_one, growPath_one, hγ1] at key
    exact key h hKM h₁ h₂ C hC hab hbc e₁ e₂ x y z
  · have hmem : ∀ w ∈ K₀.2.carrier, w ∈ K.2.carrier := fun w hw => by
      simpa [carryBall, div_self h.pos.ne'] using hK₀ w hw
    simp only [runCentre_zero, growPath_zero, hγ0]
    have hηδ : η ≤ δ' / 4 := (min_le_right _ _).trans (min_le_right _ _)
    refine B.associatesAt_of_plane P (c := c₂) h.2.1 h.pos hη ?_ (fun w hw => hKc w (hmem w hw)) ?_
      (by simp only [hp0, c₂]; linarith) (by simp only [c₂]; linarith)
    · simpa [hγ0] using (hU 0).trans sdiff_subset
    · exact disjoint_left.2 fun w hw hw' => (hU 0 (by rwa [runCentre_zero, growPath_zero, hγ0])).2 (hmem w hw)

end Lasagna.GlTwo

end

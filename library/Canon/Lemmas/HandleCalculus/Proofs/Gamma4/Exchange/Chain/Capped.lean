/-
The slab of a capped ball, before and after cancelling the first saddle against the cap.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Chain.Slab
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Band
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.BandPath

/-!
# A capped ball in the slab

In the slab a capped ball varies with the height in three pieces only: the two boxes at the
heights of the saddles and the cap. Along a cancellation of the first saddle against the cap it
varies in one piece over the support and in the box of the second saddle. The loop is isolated
among the zeros of the section over the slab, so off the disc and near it the boundary does not
enter the slab above the first saddle.

## Main definitions and results

* `HandleCalculus.Gamma4.SaddlePair.changes`, `HandleCalculus.Gamma4.SaddlePair.cancelPieces`
* `HandleCalculus.Gamma4.SaddlePair.IsCancellation`
* `HandleCalculus.Gamma4.SaddlePair.IsCappedBall.isConstantOn`
* `HandleCalculus.Gamma4.SaddlePair.IsLoop.exists_collar`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4.SaddlePair

open Canon.Alexander (capProfile)

variable (X : SaddlePair)

/-- The pieces in which a capped ball varies in the slab. -/
def changes (c : Cut) : Set (ℂ × ℝ) :=
  X.piece (X.chart 0 '' closedBall 0 1) 1 2 ∪
      X.piece (c.chart '' closedBall 0 1) (3 - 2 * (c.scale / X.unit)) (3 - c.scale / X.unit) ∪
    X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1)

/-- The pieces in which the balls of a cancellation vary in the slab. -/
def cancelPieces (c : Cut) (K : Set ℂ) : Set (ℂ × ℝ) :=
  X.piece K (3 / 5) (3 - c.scale / X.unit / 2) ∪ X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1)

/-- A path cancelling the first saddle of a capped ball against the cap of the cut, through balls
whose tangencies there have one sign, to a ball with none there. -/
structure IsCancellation (c : Cut) (P : Set (ℂ × ℝ)) (K : Set ℂ)
    (C : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop where
  isCompact : IsCompact K
  disjoint : Disjoint K (X.chart 1 '' closedBall 0 1)
  box_subset : X.chart 0 '' closedBall 0 1 ⊆ K
  disc_subset : c.chart '' closedBall 0 1 ⊆ K
  isDiffeoPath : IsDiffeoPath C
  zero : ∀ p, C 0 p = p
  eq_self : ∀ u p, ¬ (p.1 ∈ K ∧ X.relHeight p ∈ Icc (3 / 5) (3 - c.scale / X.unit / 2)) → C u p = p
  sign : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y τ, IsTangency (C u '' P) y τ → y.1 ∈ K →
    X.relHeight y ∈ Ioo (1 / 2) 3 → 0 < X.side * X.unit * τ
  empty : ∀ y τ, IsTangency (C 1 '' P) y τ → ¬ (y.1 ∈ K ∧ X.relHeight y ∈ Ioo (1 / 2) 3)

variable {X} {c : Cut} {P : Set (ℂ × ℝ)}

/-- A segment missing a piece lies below or above it. -/
theorem side_of_segment {K : Set ℂ} {a b : ℝ} (hab : a ≤ b) {v : ℂ} (hv : v ∈ K) {z z' : ℝ}
    (h : ∀ u ∈ uIcc z z', (v, u) ∉ X.piece K a b) :
    X.relHeight (v, z) < a ∧ X.relHeight (v, z') < a ∨
      b < X.relHeight (v, z) ∧ b < X.relHeight (v, z') := by
  have hmiss : ∀ η ∈ uIcc (X.relHeight (v, z)) (X.relHeight (v, z')), η ∉ Icc a b := by
    intro η hη hη'
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (a := z) (b := z')
      (f := fun u => X.relHeight (v, u))
      (X.contDiff_relHeight.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn hη
    exact h u hu ⟨hv, hη'⟩
  rcases lt_or_ge (X.relHeight (v, z)) a with h1 | h1
  · refine .inl ⟨h1, not_le.1 fun h2 => hmiss a (mem_uIcc.2 (.inl ⟨h1.le, h2⟩)) ⟨le_rfl, hab⟩⟩
  · have h3 : b < X.relHeight (v, z) := not_le.1 fun h2 => hmiss _ left_mem_uIcc ⟨h1, h2⟩
    exact .inr ⟨h3, not_le.1 fun h2 => hmiss b (mem_uIcc.2 (.inr ⟨h2, h3.le⟩)) ⟨hab, le_rfl⟩⟩

/-- Off a closed box its bump vanishes. -/
theorem saddleBump_of_notMem {i : Fin 2} {v : ℂ} (h : v ∉ X.chart i '' closedBall 0 1) :
    saddleBump ((X.chart i).symm v) = 0 :=
  saddleBump_eq_zero (not_lt.1 fun h' => h
    ⟨_, mem_closedBall_zero_iff.2 h'.le, (X.chart i).apply_symm_apply v⟩)

/-- The chart of space of a cut read in the slab. -/
theorem map_symm_snd (hc : c.height = X.level + 3 * X.unit) (p : ℂ × ℝ) :
    (c.map.symm p).2 = (X.relHeight p - 3) / (c.scale / X.unit) := by
  show (p.2 - c.height) / c.scale = _
  rw [hc, relHeight]
  have := c.scale_ne_zero
  have := X.unit_ne_zero
  field_simp
  ring

namespace IsCappedBall

/-- In the slab off the disc a capped ball is given by the model. -/
theorem mem_iff_of_notMem {r r' : ℝ} (hP : X.IsCappedBall r r' c P) {p : ℂ × ℝ}
    (hp : |X.relHeight p| ≤ 7 / 2) (hv : p.1 ∉ c.chart '' closedBall 0 1) :
    p ∈ P ↔ X.slabFun r r' p ≤ 0 :=
  hP.mem_iff p hp fun h => hv ⟨_, mem_closedBall_zero_iff.2 h.1, c.chart.apply_symm_apply p.1⟩

/-- **A capped ball varies in the slab in its three pieces only.** -/
theorem isConstantOn (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P) :
    IsConstantOn P (X.band \ X.changes c) := by
  intro v z z' hs
  have hb : ∀ u ∈ uIcc z z', |X.relHeight (v, u)| ≤ 7 / 2 := fun u hu => le_of_lt (hs u hu).1
  have hbz := hb z left_mem_uIcc
  have hbz' := hb z' right_mem_uIcc
  set σ := c.scale / X.unit
  -- the weights seen over the point do not change along the segment
  have hslab : X.slabFun (3 / 2) (-(3 / 2)) (v, z) = X.slabFun (3 / 2) (-(3 / 2)) (v, z') := by
    have h0 : saddleWeight (X.relHeight (v, z) - 3 / 2) * saddleBump ((X.chart 0).symm v) =
        saddleWeight (X.relHeight (v, z') - 3 / 2) * saddleBump ((X.chart 0).symm v) := by
      by_cases hv : v ∈ X.chart 0 '' closedBall 0 1
      · congr 1
        rcases side_of_segment one_le_two hv fun u hu h => (hs u hu).2 (.inl (.inl h)) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [saddleWeight_of_le (by linarith), saddleWeight_of_le (by linarith)]
        · rw [saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
      · simp [saddleBump_of_notMem hv]
    have h1 : saddleWeight (X.relHeight (v, z) - -(3 / 2)) * saddleBump ((X.chart 1).symm v) =
        saddleWeight (X.relHeight (v, z') - -(3 / 2)) * saddleBump ((X.chart 1).symm v) := by
      by_cases hv : v ∈ X.chart 1 '' closedBall 0 1
      · congr 1
        rcases side_of_segment (by norm_num) hv fun u hu h => (hs u hu).2 (.inr h) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [saddleWeight_of_le (by linarith), saddleWeight_of_le (by linarith)]
        · rw [saddleWeight_of_ge (by linarith), saddleWeight_of_ge (by linarith)]
      · simp [saddleBump_of_notMem hv]
    simp only [slabFun, sectionFun]
    linear_combination X.side * X.factor 0 * h0 - X.side * X.factor 1 * h1
  by_cases hv : v ∈ c.chart '' closedBall 0 1
  · have hw : ‖c.chart.symm v‖ ≤ 1 := by
      obtain ⟨w, hw, rfl⟩ := hv
      rw [c.chart.symm_apply_apply]
      exact mem_closedBall_zero_iff.1 hw
    have hσ : 0 < σ := hP.scale_pos
    rcases side_of_segment (by linarith) hv fun u hu h => (hs u hu).2 (.inl (.inr h)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have key : ∀ y, X.relHeight (v, y) < 3 - 2 * σ →
          ¬ (‖(c.map.symm (v, y)).1‖ ≤ 1 ∧ -2 ≤ (c.map.symm (v, y)).2) := fun y hy h => by
        have := h.2
        rw [map_symm_snd hP.height_eq, le_div_iff₀ hσ] at this
        linarith
      rw [hP.mem_iff _ hbz (key z h1), hP.mem_iff _ hbz' (key z' h2), hslab]
    · have key : ∀ y, 3 - σ < X.relHeight (v, y) → |X.relHeight (v, y)| ≤ 7 / 2 →
          ((v, y) ∈ P ↔ X.side < 0) := fun y hy hy' => by
        set w := c.map.symm (v, y) with hw'
        have hy2 : -1 < w.2 := by
          rw [hw', map_symm_snd hP.height_eq, lt_div_iff₀ hσ]
          linarith
        have e : c.map w = (v, y) := c.map.apply_symm_apply _
        have hiff := hP.mem_iff_cap w hw (by linarith) (by rwa [e])
        rw [e] at hiff
        rw [hiff]
        have hcp : capProfile (w.2 + 2) < 0 := by
          rw [Canon.Alexander.capProfile_eq_mul]
          exact mul_neg_of_neg_of_pos (by linarith) (Canon.Alexander.capFactor_pos _)
        have hpos : 0 < ‖w.1‖ ^ 2 - capProfile (w.2 + 2) := by nlinarith [sq_nonneg ‖w.1‖]
        refine ⟨fun h => ?_, fun h => (mul_neg_of_neg_of_pos h hpos).le⟩
        by_contra! h'
        exact absurd h (not_le.2 (mul_pos (h'.lt_of_ne' X.side_ne_zero) hpos))
      rw [key z h1 hbz, key z' h2 hbz']
  · rw [hP.mem_iff_of_notMem hbz hv, hP.mem_iff_of_notMem hbz' hv, hslab]

/-- A tangency in the box of the second saddle is that saddle. -/
theorem sign_second (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P)
    (hd : Disjoint (c.chart '' closedBall 0 1) (X.chart 1 '' closedBall 0 1)) {q : ℂ × ℝ} {τ : ℝ}
    (ht : IsTangency P q τ) (hq : q ∈ X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1)) :
    X.side * X.unit * τ < 0 := by
  have hcl : IsClosed (c.chart '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image c.chart.continuous).isClosed
  have hb : |X.relHeight q| < 7 / 2 :=
    abs_lt.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  have hev : ∀ᶠ p in 𝓝 q, p ∈ P ↔ X.slabFun (3 / 2) (-(3 / 2)) p ≤ 0 := by
    filter_upwards [X.isOpen_band.mem_nhds hb, (hcl.isOpen_compl.preimage continuous_fst).mem_nhds
      (disjoint_right.1 hd hq.1)] with p hp hp'
    exact hP.mem_iff_of_notMem (le_of_lt hp) hp'
  obtain ⟨h0, hh, hv⟩ := ht.of_agree hev ((X.contDiff_slabFun _ _).differentiable (by simp) q)
    X.fderiv_slabFun_ne_zero
  rcases X.eq_centre_of_slabFun h0 hh with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact absurd (h1 ▸ hq.1) (X.chart_notMem (by decide) (by simp))
  rw [X.fderiv_slabFun_vertical.2 h1 h2] at hv
  have hc := mul_pos (X.factor_pos 1) deriv_saddleWeight_zero_pos
  have hu := mul_self_pos.2 X.unit_ne_zero
  have he : τ * -(X.side * (X.factor 1 * deriv saddleWeight 0) / X.unit) =
      -(X.side * X.unit * τ) * (X.factor 1 * deriv saddleWeight 0 / (X.unit * X.unit)) := by
    field_simp
  rw [he] at hv
  linarith [(mul_pos_iff_of_pos_right (div_pos hc hu)).1 hv]

end IsCappedBall

/-- **The loop is isolated among the zeros of the section over the slab.** -/
theorem IsLoop.exists_collar (hL : X.IsLoop c.chart) :
    ∃ N : Set ℂ, IsOpen N ∧ c.chart '' closedBall 0 1 ⊆ N ∧
      Disjoint N (X.chart 1 '' closedBall 0 1) ∧
      ∀ v ∈ N, v ∉ c.chart '' closedBall 0 1 → X.sectionFun (1 / 100) (-(1 / 100)) v ≠ 0 := by
  set S := X.sectionFun (1 / 100) (-(1 / 100))
  set g : ℂ → ℝ := fun w => S (c.chart w)
  have hS : ContDiff ℝ ∞ S := X.contDiff_sectionFun _ _
  have hg : ContDiff ℝ ∞ g := hS.comp c.chart.contDiff
  have hD : Continuous fun w => fderiv ℝ g w w :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_id
  -- on the circle the radial derivative does not vanish
  have hcirc : ∀ w ∈ sphere (0 : ℂ) 1, fderiv ℝ g w w ≠ 0 := by
    intro w hw h0
    have hrot : ∀ a : ℝ, Complex.exp (a * Complex.I) * w ∈ sphere (0 : ℂ) 1 := fun a => by
      simpa [Complex.norm_exp] using hw
    have hline : HasDerivAt (fun a : ℝ => g (Complex.exp (a * Complex.I) * w))
        (fderiv ℝ g w (Complex.I * w)) 0 := by
      refine (hg.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) ?_ (by simp)
      simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const w
    have htan : fderiv ℝ g w (Complex.I * w) = 0 :=
      hline.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (.of_forall fun a => hL.sectionFun_eq_zero _ ⟨_, hrot a, rfl⟩))
    have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
    have hg0 : fderiv ℝ g w = 0 := ContinuousLinearMap.ext fun x => by
      have hne : w ≠ 0 := norm_ne_zero_iff.1 (by simp [hw1])
      have e : x = (x / w).re • w + (x / w).im • (Complex.I * w) := by
        conv_lhs => rw [← div_mul_cancel₀ x hne, ← Complex.re_add_im (x / w)]
        simp only [Complex.real_smul]
        ring
      rw [e, map_add, map_smul, map_smul, h0, htan]
      simp
    have hS0 : fderiv ℝ S (c.chart w) = 0 := ContinuousLinearMap.ext fun x => by
      have h1 : HasFDerivAt (fun v => g (c.chart.symm v))
          ((fderiv ℝ g w).comp (fderiv ℝ c.chart.symm (c.chart w))) (c.chart w) := by
        have := (hg.differentiable (by simp) (c.chart.symm (c.chart w))).hasFDerivAt.comp
          (c.chart w) (c.chart.symm.contDiff.differentiable (by simp) (c.chart w)).hasFDerivAt
        rwa [c.chart.symm_apply_apply] at this
      have h2 : HasFDerivAt (fun v => g (c.chart.symm v)) (fderiv ℝ S (c.chart w)) (c.chart w) :=
        (hS.differentiable (by simp) (c.chart w)).hasFDerivAt.congr_of_eventuallyEq
          (.of_forall fun v => congrArg S (c.chart.apply_symm_apply v))
      rw [h2.unique h1, hg0]
      simp
    rcases X.eq_centre_of_sectionFun (by norm_num) (by norm_num)
      (hL.sectionFun_eq_zero _ ⟨w, hw, rfl⟩) hS0 with ⟨-, h⟩ | ⟨-, h⟩ <;> norm_num at h
  obtain ⟨ε, hε, hεD⟩ := (isCompact_sphere (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_ne.preimage hD) hcirc
  refine ⟨c.chart '' ball 0 (1 + ε) ∩ (X.chart 1 '' closedBall 0 1)ᶜ, ?_, ?_,
    disjoint_compl_left.mono_left inter_subset_right, ?_⟩
  · exact (c.chart.toHomeomorph.isOpenMap _ isOpen_ball).inter
      ((isCompact_closedBall _ _).image (X.chart 1).continuous).isClosed.isOpen_compl
  · exact subset_inter (image_mono (closedBall_subset_ball (by linarith)))
      hL.disjoint_box.subset_compl_right
  rintro _ ⟨⟨w, hw, rfl⟩, -⟩ hv h0
  rw [mem_ball_zero_iff] at hw
  have hw1 : 1 < ‖w‖ := not_le.1 fun h => hv ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
  set u := (‖w‖⁻¹ : ℝ) • w
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (by linarith)
  have huw : ‖w‖ • u = w := by
    simp only [u]
    rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have hd : ∀ t, HasDerivAt (fun t : ℝ => g (t • u)) (fderiv ℝ g (t • u) u) t := fun t => by
    simpa [Function.comp_def] using
      (hg.differentiable (by simp) (t • u)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).smul_const u)
  obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero hw1
    (hg.continuous.comp (continuous_id.smul continuous_const)).continuousOn
    (show g ((1 : ℝ) • u) = g (‖w‖ • u) by
      rw [one_smul, huw]
      exact (hL.sectionFun_eq_zero _ ⟨u, mem_sphere_zero_iff_norm.2 hu, rfl⟩).trans h0.symm)
    fun t _ => hd t
  refine hεD (mem_thickening_iff.2 ⟨u, mem_sphere_zero_iff_norm.2 hu, ?_⟩)
    (show fderiv ℝ g (t • u) (t • u) = 0 by rw [map_smul, ht0, smul_zero])
  rw [dist_eq_norm, show t • u - u = (t - 1) • u by rw [sub_smul, one_smul], norm_smul, hu,
    mul_one, Real.norm_eq_abs, abs_of_pos (by linarith [ht.1])]
  linarith [ht.2]

/-- Near the disc, off it, the boundary of a capped ball does not enter the slab over the first
saddle. -/
theorem IsCappedBall.notMem_frontier (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P) {q : ℂ × ℝ}
    (hb : q ∈ X.band) (hv : q.1 ∉ c.chart '' closedBall 0 1)
    (h1 : q.1 ∉ X.chart 1 '' closedBall 0 1)
    (h0 : q.1 ∉ X.chart 0 '' closedBall 0 1 ∨ 2 < X.relHeight q)
    (hS : X.sectionFun (1 / 100) (-(1 / 100)) q.1 ≠ 0) : q ∉ frontier P := by
  have hcl : ∀ φ : ℂ ≃ₘ[ℝ] ℂ, IsOpen (φ '' closedBall 0 1)ᶜ := fun φ =>
    ((isCompact_closedBall _ _).image φ.continuous).isClosed.isOpen_compl
  have h0' : ∀ᶠ p in 𝓝 q, p.1 ∉ X.chart 0 '' closedBall 0 1 ∨ 2 < X.relHeight p := by
    rcases h0 with h | h
    · filter_upwards [((hcl _).preimage continuous_fst).mem_nhds h] with p hp
      exact .inl hp
    · exact ((continuousAt_const.eventually_lt X.contDiff_relHeight.continuous.continuousAt h)).mono
        fun p hp => .inr hp
  have hmem : ∀ᶠ p in 𝓝 q, p ∈ P ↔ X.side * X.sectionFun (1 / 100) (-(1 / 100)) p.1 ≤ 0 := by
    filter_upwards [X.isOpen_band.mem_nhds hb, ((hcl _).preimage continuous_fst).mem_nhds hv,
      ((hcl _).preimage continuous_fst).mem_nhds h1, h0'] with p hp hpv hp1 hp0
    rw [hP.mem_iff_of_notMem (le_of_lt hp) hpv]
    have e : X.slabFun (3 / 2) (-(3 / 2)) p =
        X.side * X.sectionFun (1 / 100) (-(1 / 100)) p.1 := by
      simp only [slabFun, sectionFun, saddleBump_of_notMem hp1, mul_zero, add_zero]
      rcases hp0 with h | h
      · simp [saddleBump_of_notMem h]
      · rw [saddleWeight_of_ge (by linarith)]
    rw [e]
  have hc : Continuous fun p : ℂ × ℝ => X.side * X.sectionFun (1 / 100) (-(1 / 100)) p.1 :=
    continuous_const.mul ((X.contDiff_sectionFun _ _).continuous.comp continuous_fst)
  intro hf
  rcases (mul_ne_zero X.side_ne_zero hS).lt_or_gt with hlt | hgt
  · exact hf.2 (mem_interior_iff_mem_nhds.2 <| (hmem.and
      (hc.continuousAt.eventually_lt continuousAt_const hlt)).mono fun p hp => hp.1.2 hp.2.le)
  · have : q ∉ closure P := fun hcl' => by
      obtain ⟨p, hp, hpP⟩ := mem_closure_iff_nhds.1 hcl' _ (hmem.and
        (continuousAt_const.eventually_lt hc.continuousAt hgt))
      exact absurd (hp.1.1 hpP) (not_le.2 hp.2)
    exact this hf.1

namespace IsCancellation

variable {K : Set ℂ} {C : ℝ → (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- Along a cancellation the ball varies in its two pieces only. -/
theorem isConstantOn (hC : X.IsCancellation c P K C) (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P)
    (u : ℝ) : IsConstantOn (C u '' P) (X.band \ X.cancelPieces c K) := by
  intro v z z' hs
  have hfix : ∀ y ∈ uIcc z z', C u (v, y) = (v, y) := fun y hy =>
    hC.eq_self u _ fun h => (hs y hy).2 (.inl h)
  have e : ∀ y ∈ uIcc z z', (v, y) ∈ C u '' P ↔ (v, y) ∈ P := fun y hy => by
    conv_lhs => rw [← hfix y hy]
    exact (EquivLike.injective (C u)).mem_set_image
  rw [e z left_mem_uIcc, e z' right_mem_uIcc]
  refine hP.isConstantOn v z z' fun y hy =>
    ⟨(hs y hy).1, ?_⟩
  rintro ((h | h) | h)
  · exact (hs y hy).2 (.inl ⟨hC.box_subset h.1, by linarith [h.2.1],
      by linarith [h.2.2, hP.scale_le, hP.scale_pos]⟩)
  · exact (hs y hy).2 (.inl ⟨hC.disc_subset h.1, by linarith [h.2.1, hP.scale_le],
      by linarith [h.2.2, hP.scale_pos]⟩)
  · exact (hs y hy).2 (.inr h)

/-- The tangencies in the piece over the support have one sign, and none is left at the end. -/
theorem sign_first (hC : X.IsCancellation c P K C) (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {q : ℂ × ℝ} {τ : ℝ} (ht : IsTangency (C u '' P) q τ)
    (hq : q ∈ X.piece K (3 / 5) (3 - c.scale / X.unit / 2)) :
    0 < X.side * X.unit * τ ∧ u ≠ 1 := by
  have h : X.relHeight q ∈ Ioo (1 / 2) 3 :=
    ⟨by linarith [hq.2.1], by linarith [hq.2.2, hP.scale_pos]⟩
  exact ⟨hC.sign u hu q τ ht hq.1 h, fun h1 => hC.empty q τ (h1 ▸ ht) ⟨hq.1, h⟩⟩

/-- The tangencies in the box of the second saddle have the other sign. -/
theorem sign_second (hC : X.IsCancellation c P K C) (hP : X.IsCappedBall (3 / 2) (-(3 / 2)) c P)
    {u : ℝ} {q : ℂ × ℝ} {τ : ℝ} (ht : IsTangency (C u '' P) q τ)
    (hq : q ∈ X.piece (X.chart 1 '' closedBall 0 1) (-2) (-1)) : X.side * X.unit * τ < 0 := by
  refine hP.sign_second (hC.disjoint.mono_left hC.disc_subset) (ht.of_image_of_eqOn ?_) hq
  filter_upwards [(hC.isCompact.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
    (disjoint_right.1 hC.disjoint hq.1)] with p hp
  exact hC.eq_self u p fun h => hp h.1

end IsCancellation

end HandleCalculus.Gamma4.SaddlePair

end

/-
The upper body of the model of a bend retracted onto its level and a plane.
-/
import Canon.Lemmas.Analysis.SmoothTransitionSlope
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendOvals
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendPush

/-!
# The model of a bend above its level

In the ball of radius `128` the height of a bend increases with the square of the second
coordinate.  So shrinking that coordinate as far as the height stays non-negative retracts the
body above the level onto the level and the plane where the coordinate vanishes.  They meet in
the negative oval and an arc.  In the coordinates of the flat level the body is a half space
outside the core.  The reflection `sideFlip` exchanges the bodies above and below.

## Main definitions

* `FloerTheory.BorderedSides.levelCoords`: the coordinates of the flat level.
* `FloerTheory.BorderedSides.sideFlip`: the reflection.

## Main results

* `FloerTheory.BorderedSides.exists_bodyRetraction`: the retraction.
* `FloerTheory.BorderedSides.exists_planeArc`: the level in the plane.
-/

open scoped ContDiff Topology
open Set Filter Metric Real Canon Canon.BirthModel FloerAnalysis FloerAnalysis.MOV

noncomputable section

namespace FloerTheory.BorderedSides

/-- The coordinates in which the flat level is a plane. -/
def levelCoords : Space ≃ₜ Space where
  toFun p := !₂[p 0 - flatHeight p, p 1, p 2]
  invFun p := !₂[p 0 + flatHeight p, p 1, p 2]
  left_inv p := by ext i; fin_cases i <;> simp [flatHeight]
  right_inv p := by ext i; fin_cases i <;> simp [flatHeight]
  continuous_toFun := by
    have : Continuous flatHeight := contDiff_cubicRoot.continuous.comp (by fun_prop)
    fun_prop
  continuous_invFun := by
    have : Continuous flatHeight := contDiff_cubicRoot.continuous.comp (by fun_prop)
    fun_prop

/-- The coordinates are the difference to the flat level and the two plane coordinates. -/
theorem levelCoords_apply (p : Space) :
    levelCoords p 0 = p 0 - flatHeight p ∧ levelCoords p 1 = p 1 ∧ levelCoords p 2 = p 2 := by
  simp [levelCoords]

/-- Above the flat level is the half space. -/
theorem flat_nonneg_iff_levelCoords (p : Space) : 0 ≤ flat 1 (-1) p ↔ 0 ≤ levelCoords p 0 := by
  rw [flat_nonneg_iff, (levelCoords_apply p).1, sub_nonneg]

/-- The flat level is the plane. -/
theorem flat_eq_zero_iff_levelCoords (p : Space) : flat 1 (-1) p = 0 ↔ levelCoords p 0 = 0 := by
  rw [(levelCoords_apply p).1, sub_eq_zero, le_antisymm_iff, flat_nonpos_iff, flat_nonneg_iff,
    ← le_antisymm_iff]

/-- A point in the ball of radius `90` of the coordinates is in the ball of radius `120`, and one
off the ball of radius `82` is off the core. -/
theorem norm_of_levelCoords (p : Space) :
    (‖levelCoords p‖ ≤ 90 → ‖p‖ ≤ 120) ∧ (82 ≤ ‖levelCoords p‖ → 46 ≤ ‖p‖) ∧
      (levelCoords p 0 = 0 → ‖levelCoords p‖ ≤ ‖p‖) := by
  obtain ⟨h0, h1, h2⟩ := levelCoords_apply p
  have hp : ‖p‖ ^ 2 = p 0 ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := BendLevel.norm_sq_eq p
  have hw : ‖levelCoords p‖ ^ 2 = (p 0 - flatHeight p) ^ 2 + (p 1 ^ 2 + p 2 ^ 2) := by
    rw [BendLevel.norm_sq_eq, BendLevel.planeSq, h0, h1, h2]
  have hp0 := norm_nonneg p
  have hw0 := norm_nonneg (levelCoords p)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hr : p 1 ^ 2 + p 2 ^ 2 ≤ 8100 := by nlinarith [sq_nonneg (p 0 - flatHeight p)]
    have hh : |flatHeight p| ≤ 29 := by
      rw [flatHeight, abs_le, le_cubicRoot_iff, cubicRoot_le_iff]
      constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have hd : |p 0 - flatHeight p| ≤ 90 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have hp00 : |p 0| ≤ |p 0 - flatHeight p| + 29 := by
      calc |p 0| = |p 0 - flatHeight p + flatHeight p| := by rw [sub_add_cancel]
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add le_rfl hh)
    nlinarith [sq_abs (p 0), sq_abs (p 0 - flatHeight p), abs_nonneg (p 0),
      abs_nonneg (p 0 - flatHeight p)]
  · by_contra! hlt
    have hr : p 1 ^ 2 + p 2 ^ 2 ≤ 2209 := by nlinarith [sq_nonneg (p 0)]
    have hh := abs_le.1 (abs_flatHeight_le ((Real.sqrt_le_left (by norm_num)).2
      (hr.trans_eq (by norm_num)) : √(p 1 ^ 2 + p 2 ^ 2) ≤ 47))
    have hp00 := abs_le.1 (show |p 0| ≤ 46 from
      abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]) (by norm_num))
    nlinarith
  · rw [h0] at h
    nlinarith [sq_nonneg (p 0)]

/-- The reflection that exchanges the two bodies. -/
def sideFlip : Space ≃ₜ Space where
  toFun p := !₂[-p 0, p 2, p 1]
  invFun p := !₂[-p 0, p 2, p 1]
  left_inv p := by ext i; fin_cases i <;> simp
  right_inv p := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection keeps the distance to the origin and negates the two functions of the bend. -/
theorem sideFlip_spec (p : Space) : ‖sideFlip p‖ = ‖p‖ ∧
    flat 1 (-1) (sideFlip p) = -flat 1 (-1) p ∧
    height 1 (-1) 0 (sideFlip p) = -height 1 (-1) 0 p := by
  have hn : ‖sideFlip p‖ = ‖p‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [sideFlip, Fin.sum_univ_three]
    ring
  refine ⟨hn, ?_, ?_⟩
  · simp [flat, sideFlip]
    ring
  · simp only [height, coeff, cutoff, hn]
    simp [sideFlip]
    ring

/-- The reflection takes the negative oval to the positive one. -/
theorem sideFlip_ovalLoop (u : Circle) :
    sideFlip (BendLevel.ovalLoop (-1) 2 u) = BendLevel.ovalLoop 1 1 u := by
  ext i
  simp only [BendLevel.ovalLoop]
  fin_cases i <;> simp [sideFlip, ovalDisc]

/-- The smooth transition grows at most twice as fast as its variable. -/
theorem abs_smoothTransition_sub_le {a b : ℝ} (h : a ≤ b) :
    |smoothTransition b - smoothTransition a| ≤ 2 * (b - a) := by
  rw [abs_of_nonneg (sub_nonneg.2 (smoothTransition.monotone h))]
  exact image_sub_le_mul_sub_of_deriv_le
    (smoothTransition.contDiff.differentiable (n := 1) (by simp))
    Real.deriv_smoothTransition_le_two h

/-- **The height grows with the square of the second coordinate**, in the ball. -/
theorem height_add_le {p p' : Space} (h0 : p' 0 = p 0) (h2 : p' 2 = p 2) (hb : |p 0| ≤ 128)
    (h1 : p 1 ^ 2 ≤ p' 1 ^ 2) :
    height 1 (-1) 0 p + (p' 1 ^ 2 - p 1 ^ 2) / 2 ≤ height 1 (-1) 0 p' := by
  set d := p' 1 ^ 2 - p 1 ^ 2
  have hd : 0 ≤ d := sub_nonneg.2 h1
  have hN : ‖p'‖ ^ 2 = ‖p‖ ^ 2 + d := by
    rw [BendLevel.norm_sq_eq, BendLevel.norm_sq_eq, BendLevel.planeSq, BendLevel.planeSq, h0, h2]
    ring
  have hc : |cutoff p - cutoff p'| ≤ 2 * (d / 1024) := by
    refine (abs_smoothTransition_sub_le ?_).trans (le_of_eq ?_) <;> rw [hN]
    · linarith
    · ring
  have hprod : |p 0 * (cutoff p - cutoff p')| ≤ 128 * (2 * (d / 1024)) := by
    rw [abs_mul]
    exact mul_le_mul hb hc (abs_nonneg _) (by norm_num)
  have := abs_le.1 hprod
  simp only [height, coeff, h0, h2]
  linarith

/-- The body of the model above the level, in the ball of radius `120`. -/
def upperBody : Set Space := {p | ‖p‖ ≤ 120 ∧ 0 ≤ height 1 (-1) 0 p}

/-- **The retraction of the upper body** onto the level and the plane `p 1 = 0`. -/
theorem exists_bodyRetraction : ∃ r : Space → Space, ContinuousOn r upperBody ∧
    ∀ p ∈ upperBody, r p ∈ upperBody ∧ (height 1 (-1) 0 p = 0 → r p = p) ∧
      (height 1 (-1) 0 (r p) = 0 ∨ r p 1 = 0) := by
  classical
  let at' : (ℝ × ℝ) → ℝ → Space := fun z s => !₂[z.1, √s, z.2]
  let G : (ℝ × ℝ) → ℝ → ℝ := fun z s => height 1 (-1) 0 (at' z s)
  have hhc : Continuous (height 1 (-1) 0) := (contDiff_height 1 (-1) 0).continuous
  have hGc : Continuous fun v : (ℝ × ℝ) × ℝ => G v.1 v.2 := hhc.comp (by fun_prop)
  have hG : ∀ z : ℝ × ℝ, |z.1| ≤ 128 → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
      G z s + (t - s) / 2 ≤ G z t := fun z hz s t hs hst => by
    have h := height_add_le (p := at' z s) (p' := at' z t) (by simp [at']) (by simp [at'])
      (by simpa [at'] using hz)
      (by simp [at', Real.sq_sqrt hs, Real.sq_sqrt (hs.trans hst), hst])
    simpa [G, at', Real.sq_sqrt hs, Real.sq_sqrt (hs.trans hst)] using h
  -- the threshold of the square
  have hex : ∀ z : ℝ × ℝ, ∃ M : ℝ, 0 ≤ M ∧ (|z.1| ≤ 128 →
      (∀ s, 0 ≤ s → (0 ≤ G z s ↔ M ≤ s)) ∧ (0 < M → G z M = 0)) := fun z => by
    by_cases hz : |z.1| ≤ 128
    swap
    · exact ⟨0, le_rfl, fun h => absurd h hz⟩
    by_cases h0 : 0 ≤ G z 0
    · refine ⟨0, le_rfl, fun _ => ⟨fun s hs => iff_of_true ?_ hs, fun h => absurd h (lt_irrefl 0)⟩⟩
      linarith [hG z hz le_rfl hs]
    set T := 2048 + |z.1 ^ 3 / 3 + z.1 - z.2 ^ 2|
    have hT0 : 0 ≤ T := by positivity
    have hT : 0 ≤ G z T := by
      have hn : 2048 ≤ ‖at' z T‖ ^ 2 := by
        rw [BendLevel.norm_sq_eq, BendLevel.planeSq]
        simp [at', Real.sq_sqrt hT0]
        nlinarith [sq_nonneg z.1, sq_nonneg z.2, abs_nonneg (z.1 ^ 3 / 3 + z.1 - z.2 ^ 2)]
      simp only [G, height_zero_eq_flat 1 (-1) hn]
      simp [flat, at', Real.sq_sqrt hT0]
      linarith [neg_le_abs (z.1 ^ 3 / 3 + z.1 - z.2 ^ 2)]
    obtain ⟨M, hM, hM0⟩ := intermediate_value_Icc hT0
      (hGc.comp (Continuous.prodMk_right z)).continuousOn ⟨(not_le.1 h0).le, hT⟩
    simp only [Function.comp_apply] at hM0
    refine ⟨M, hM.1, fun _ => ⟨fun s hs => ⟨fun h => le_of_not_gt fun hlt => ?_, fun h => ?_⟩,
      fun _ => hM0⟩⟩
    · linarith [hG z hz hs hlt.le]
    · linarith [hG z hz hM.1 h]
  choose M hM0 hM using hex
  have hMc : ContinuousOn M {z : ℝ × ℝ | |z.1| ≤ 128} := by
    intro z hz
    obtain ⟨hiff, hroot⟩ := hM z hz
    refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · rcases lt_or_ge c 0 with h | h
      · exact Eventually.of_forall fun z' => h.trans_le (hM0 z')
      have hneg : G z c < 0 := lt_of_not_ge fun h' => (not_le.2 hc) ((hiff c h).1 h')
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hGc.comp (Continuous.prodMk_left c)).continuousAt.eventually (eventually_lt_nhds hneg))]
        with z' hz' hlt
      exact lt_of_not_ge fun h' => (not_le.2 hlt) (((hM z' hz').1 c h).2 h')
    · set c' := (M z + c) / 2
      have hc' : M z < c' ∧ c' < c := ⟨by simp only [c']; linarith, by simp only [c']; linarith⟩
      have hc'0 : 0 ≤ c' := (hM0 z).trans hc'.1.le
      have hpos : 0 < G z c' := by
        linarith [(hiff (M z) (hM0 z)).2 le_rfl, hG z hz (hM0 z) hc'.1.le]
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((hGc.comp (Continuous.prodMk_left c')).continuousAt.eventually (eventually_gt_nhds hpos))]
        with z' hz' hlt
      exact (((hM z' hz').1 c' hc'0).1 hlt.le).trans_lt hc'.2
  -- the second coordinate is cut off at the threshold
  let y : Space → ℝ := fun p => max (-√(M (p 0, p 2))) (min (p 1) √(M (p 0, p 2)))
  have hdom : ∀ p ∈ upperBody, |p 0| ≤ 128 := fun p hp => abs_le_of_sq_le_sq (by
    have := BendLevel.norm_sq_eq p
    rw [BendLevel.planeSq] at this
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp.1, norm_nonneg p]) (by norm_num)
  have heven : ∀ p : Space, height 1 (-1) 0 p = G (p 0, p 2) (p 1 ^ 2) := fun p => by
    have hn : ‖at' (p 0, p 2) (p 1 ^ 2)‖ = ‖p‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      simp [at', Fin.sum_univ_three, Real.sqrt_sq_eq_abs]
    simp only [G, height, coeff, cutoff, hn]
    simp [at', Real.sqrt_sq_eq_abs]
  refine ⟨fun p => !₂[p 0, y p, p 2], ?_, fun p hp => ?_⟩
  · have hM' : ContinuousOn (fun p : Space => √(M (p 0, p 2))) upperBody :=
      Real.continuous_sqrt.comp_continuousOn
        (hMc.comp (by fun_prop) fun p hp => hdom p hp)
    have hy : ContinuousOn y upperBody :=
      hM'.neg.sup ((by fun_prop : Continuous fun p : Space => p 1).continuousOn.inf hM')
    exact (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => by
      fin_cases i
      exacts [(by fun_prop : Continuous fun p : Space => p 0).continuousOn, hy,
        (by fun_prop : Continuous fun p : Space => p 2).continuousOn])
  obtain ⟨hiff, hroot⟩ := hM _ (show |((p 0, p 2) : ℝ × ℝ).1| ≤ 128 from hdom p hp)
  have hm0 := hM0 (p 0, p 2)
  set m := M (p 0, p 2) with hm
  have hle : m ≤ p 1 ^ 2 := (hiff _ (sq_nonneg _)).1 (heven p ▸ hp.2)
  have hs := Real.sq_sqrt hm0
  have hsm : √m ≤ |p 1| := Real.sqrt_le_iff.2 ⟨abs_nonneg _, by rwa [sq_abs]⟩
  -- the value of the cut-off coordinate
  have hy : y p ^ 2 = m ∧ (|p 1| = √m → y p = p 1) := by
    simp only [y, ← hm]
    rcases le_or_gt 0 (p 1) with hp1 | hp1
    · rw [abs_of_nonneg hp1] at hsm ⊢
      rw [min_eq_right hsm, max_eq_right (by linarith [Real.sqrt_nonneg m])]
      exact ⟨hs, fun h => h.symm⟩
    · rw [abs_of_neg hp1] at hsm ⊢
      rw [min_eq_left (by linarith [Real.sqrt_nonneg m]), max_eq_left (by linarith)]
      exact ⟨by rw [neg_sq, hs], fun h => by linarith⟩
  have hr : height 1 (-1) 0 !₂[p 0, y p, p 2] = G (p 0, p 2) m := by
    rw [heven]
    simp [hy.1]
  refine ⟨⟨?_, ?_⟩, fun h0 => ?_, ?_⟩
  · refine le_trans ?_ hp.1
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [BendLevel.norm_sq_eq, BendLevel.norm_sq_eq]
    simp [BendLevel.planeSq, hy.1, hle]
  · exact hr ▸ (hiff m hm0).2 le_rfl
  · have heq : p 1 ^ 2 = m := le_antisymm (by
      by_contra! hlt
      linarith [(hiff m hm0).2 le_rfl, hG (p 0, p 2) (hdom p hp) hm0 hlt.le, heven p]) hle
    have := hy.2 (by rw [← heq, Real.sqrt_sq_eq_abs])
    ext i
    fin_cases i <;> simp [this]
  · rcases hm0.eq_or_lt with h | h
    · exact Or.inr (by simpa [← h] using hy.1)
    · exact Or.inl (hr.trans (hroot h))

/-- **The level in the plane `p 1 = 0`** is, in the ball, the negative oval and an arc. -/
theorem exists_planeArc : ∃ γ : Icc (-122 : ℝ) 122 → Space, Topology.IsEmbedding γ ∧
    (∀ t, ‖γ t‖ ≤ 128 ∧ height 1 (-1) 0 (γ t) = 0 ∧ γ t 1 = 0 ∧ 0 < γ t 0) ∧
    ∀ p : Space, ‖p‖ ≤ 120 → height 1 (-1) 0 p = 0 → p 1 = 0 →
      p ∈ range (BendLevel.ovalLoop (-1) 2) ∨ p ∈ range γ := by
  let g : ℝ → ℝ → ℝ := fun a t => height 1 (-1) 0 !₂[a, 0, t]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h31 : 1 ≤ √3 := by nlinarith [Real.sqrt_nonneg 3]
  have h32 : √3 ≤ 2 := by nlinarith [Real.sqrt_nonneg 3]
  have hgval : ∀ a t, g a t = a ^ 3 / 3 + coeff 0 !₂[a, 0, t] * a - t ^ 2 := fun a t => by
    simp [g, height]
    ring
  have hmono : ∀ t : ℝ, StrictMonoOn (fun a => g a t) (Ici 1) := fun t a ha b hb hab => by
    simp only [hgval, coeff]
    have hc : cutoff !₂[b, 0, t] ≤ cutoff !₂[a, 0, t] := smoothTransition.monotone (by
      have : ∀ c : ℝ, ‖(!₂[c, 0, t] : Space)‖ ^ 2 = c ^ 2 + t ^ 2 := fun c => by
        rw [BendLevel.norm_sq_eq]; simp [BendLevel.planeSq]
      rw [this, this]
      nlinarith [mem_Ici.1 ha, mem_Ici.1 hb])
    have h1 := cutoff_mem_Icc !₂[a, 0, t]
    have ha1 := mem_Ici.1 ha
    nlinarith [mul_le_mul hab.le (show 1 - cutoff !₂[a, 0, t] ≤ 1 - cutoff !₂[b, 0, t] by linarith)
      (by linarith [h1.2]) (by linarith),
      mul_pos (sub_pos.2 hab) (show 0 < a ^ 2 + a * b + b ^ 2 - 3
        by nlinarith)]
  have hroot : ∀ t : Icc (-122 : ℝ) 122, ∃ a ∈ Icc √3 36, g a t = 0 := fun t => by
    have ht : (t : ℝ) ^ 2 ≤ 14884 := by nlinarith [t.2.1, t.2.2]
    have hc : Continuous fun a => g a t :=
      (contDiff_height 1 (-1) 0).continuous.comp (by fun_prop)
    refine intermediate_value_Icc (f := fun a => g a t) (by linarith) hc.continuousOn ⟨?_, ?_⟩
    · rw [hgval, coeff]
      rcases le_or_gt ((t : ℝ) ^ 2) 1021 with h | h
      · rw [cutoff_eq_one (by rw [BendLevel.norm_sq_eq]; simp [BendLevel.planeSq]; linarith)]
        nlinarith
      · nlinarith [mul_nonneg (cutoff_mem_Icc !₂[√3, 0, (t : ℝ)]).1 (Real.sqrt_nonneg 3)]
    · rw [hgval, coeff]
      nlinarith [(cutoff_mem_Icc !₂[(36 : ℝ), 0, (t : ℝ)]).2]
  choose R hR hR0 using hroot
  -- the root is continuous, its graph being compact
  set Γ : Set (ℝ × ℝ) := {v | v ∈ Icc √3 36 ×ˢ Icc (-122 : ℝ) 122 ∧ g v.1 v.2 = 0}
  have hΓ : IsCompact Γ := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_Icc).inter (isClosed_eq
      ((contDiff_height 1 (-1) 0).continuous.comp (by fun_prop)) continuous_const))
    fun v hv => hv.1
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 hΓ
  have huniq : ∀ v ∈ Γ, ∀ h : v.2 ∈ Icc (-122 : ℝ) 122, R ⟨v.2, h⟩ = v.1 := fun v hv h =>
    (hmono v.2).injOn (mem_Ici.2 (h31.trans (hR _).1)) (mem_Ici.2 (h31.trans hv.1.1.1))
      ((hR0 ⟨v.2, h⟩).trans hv.2.symm)
  let pr : Γ ≃ Icc (-122 : ℝ) 122 :=
    { toFun := fun v => ⟨v.1.2, v.2.1.2⟩
      invFun := fun t => ⟨(R t, t), ⟨⟨hR t, t.2⟩, hR0 t⟩⟩
      left_inv := fun v => Subtype.ext (Prod.ext (huniq v.1 v.2 v.2.1.2) rfl)
      right_inv := fun t => rfl }
  have hpr : Continuous pr.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := pr)
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).symm.continuous
  have hRc : Continuous R := (continuous_fst.comp continuous_subtype_val).comp hpr
  let γ : Icc (-122 : ℝ) 122 → Space := fun t => !₂[R t, 0, (t : ℝ)]
  have hγc : Continuous γ := by fun_prop
  have hγi : Function.Injective γ := fun t t' h => Subtype.ext (by
    simpa [γ] using congrArg (fun p : Space => p 2) h)
  refine ⟨γ, (hγc.isClosedEmbedding hγi).isEmbedding, fun t => ⟨?_, hR0 t, by simp [γ],
    by simpa [γ] using lt_of_lt_of_le (by linarith) (hR t).1⟩, fun p hp h0 h1 => ?_⟩
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 ?_
    rw [BendLevel.norm_sq_eq]
    simp [γ, BendLevel.planeSq]
    nlinarith [(hR t).1, (hR t).2, t.2.1, t.2.2]
  have hp' : p = !₂[p 0, 0, p 2] := by ext i; fin_cases i <;> simp [h1]
  have heq : p 0 ^ 3 / 3 + coeff 0 p * p 0 = p 2 ^ 2 := by
    have := h0
    simp only [height, h1] at this
    linarith
  have hc := cutoff_mem_Icc p
  simp only [coeff] at heq
  have hn : ‖p‖ ^ 2 = p 0 ^ 2 + p 2 ^ 2 := by
    rw [BendLevel.norm_sq_eq, BendLevel.planeSq, h1]
    ring
  rcases le_or_gt (p 0) 0 with hneg | hpos
  · refine Or.inl (BendLevel.mem_range_ovalLoop (.inr ⟨rfl, rfl⟩) h0 (fun j hj hj2 => ?_)
      ⟨by linarith, ?_⟩)
    · revert hj hj2
      fin_cases j <;> simp [h1]
    · by_contra! hlt
      nlinarith [mul_le_mul_of_nonneg_left hc.2 (neg_nonneg.2 hneg), sq_nonneg (p 2),
        mul_pos (show 0 < -p 0 by linarith) (show 0 < p 0 ^ 2 - 3 by nlinarith)]
  · refine Or.inr ?_
    have h36 : p 0 ≤ 36 := by
      by_contra! hlt
      nlinarith [norm_nonneg p, mul_le_mul_of_nonneg_left hc.2 hpos.le,
        mul_le_mul hlt.le hlt.le (by norm_num) hpos.le]
    have hlow : √3 ≤ p 0 := by
      by_contra! hlt
      have h4 : p 2 ^ 2 ≤ 5 := by
        nlinarith [mul_nonneg hc.1 hpos.le, mul_lt_mul'' hlt hlt hpos.le hpos.le]
      have hcut : cutoff p = 1 := cutoff_eq_one (by nlinarith)
      rw [hcut] at heq
      nlinarith [mul_lt_mul'' hlt hlt hpos.le hpos.le, sq_nonneg (p 2)]
    have ht : p 2 ∈ Icc (-122 : ℝ) 122 := by
      constructor <;> nlinarith [norm_nonneg p]
    have hv : ((p 0, p 2) : ℝ × ℝ) ∈ Γ := ⟨⟨⟨hlow, h36⟩, ht⟩, by
      show height 1 (-1) 0 !₂[p 0, 0, p 2] = 0
      rwa [← hp']⟩
    refine ⟨⟨p 2, ht⟩, ?_⟩
    ext i
    fin_cases i <;> simp [γ, h1, huniq _ hv ht]

end FloerTheory.BorderedSides

end

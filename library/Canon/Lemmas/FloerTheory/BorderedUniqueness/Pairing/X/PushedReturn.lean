/-
A pushed arc that crosses the band of a seam and comes back.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Arcs

/-!
# Arcs across the band and back

A pushed arc of the first surface that runs into its centre, one of the second from centre to
centre and one of the first that runs out of the centre again are cut near the centres and joined
by two strips in the band.  This gives a pushed arc of the sewn surface with both ends on the
first side.

## Main results

* `FloerTheory.BorderedUniqueness.exists_band_strip`: a strip of the band between two short cuts.
* `FloerTheory.BorderedUniqueness.exists_isPushedArc_return`: the arc across the band and back.
-/

noncomputable section

open Set Metric Topology BorderedFloer.CodeGluing HeegaardFloer

namespace FloerTheory.BorderedUniqueness

variable {M₁ M₂ Y : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂] [TopologicalSpace Y]
  {S₁ : Set M₁} {c₁ : OpenPartialHomeomorph S₁ ℂ} {S₂ : Set M₂}
  {c₂ : OpenPartialHomeomorph S₂ ℂ} {σ₁ : M₁ → Y} {σ₂ : M₂ → Y} {N : Circle × ℝ → Y}

/-- Beside the end `j`, below the middle, the band is the first chart. -/
theorem neck_eq_left_of_re_pos (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N) {j : ZMod 4} {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 2) (hre : 0 < (z * (-Complex.I) ^ j.val).re) :
    N (endDir j * lineDir ((z * (-Complex.I) ^ j.val).im / (z * (-Complex.I) ^ j.val).re),
      -(2 * ‖z‖)) = σ₁ ((c₁.symm z : S₁) : M₁) := by
  set u := endDir j * lineDir ((z * (-Complex.I) ^ j.val).im / (z * (-Complex.I) ^ j.val).re)
  have hne : z ≠ 0 := fun e => by simp [e] at hre
  have hn := norm_pos_iff.2 hne
  have hu : (‖z‖ : ℂ) * (u : ℂ) = z := by
    have hnorm : ‖z * (-Complex.I) ^ j.val‖ = ‖z‖ := by simp
    rw [show (u : ℂ) = _ from Circle.coe_mul _ _, ← hnorm, mul_left_comm, norm_mul_lineDir hre,
      mul_comm, mul_neg_I_pow_mul_endDir]
  rw [h.neck_neg u _ ⟨by linarith, by linarith⟩, neg_neg, radial]
  congr 3
  calc ((2 * ‖z‖ : ℝ) : ℂ) * (u : ℂ) / 2 = (‖z‖ : ℂ) * (u : ℂ) := by push_cast; ring
    _ = z := hu

/-- The directions of the ends are exchanged with those of the ends. -/
theorem exists_turnSide_eq_endDir_iff (u : Circle) :
    (∃ k, turnSide u = endDir k) ↔ ∃ k, u = endDir k := by
  have hturn : ∀ k : ZMod 4, turnSide (endDir k) = endDir (1 - k) := fun k => by
    simpa [lineDir_zero] using turnSide_endDir_mul_lineDir k 0
  exact ⟨fun ⟨k, hk⟩ => ⟨1 - k, by rw [← turnSide_turnSide u, hk, hturn]⟩,
    fun ⟨k, hk⟩ => ⟨1 - k, by rw [hk, hturn]⟩⟩

/-- **A strip of the band between two short cuts** that start on ends which meet across it. -/
theorem exists_band_strip (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N) {K' Pts' : Set Y}
    (hband : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (N (u, t) ∈ K' ↔ ∃ k, u = endDir k) ∧ N (u, t) ∉ Pts')
    {j : ZMod 4} {δ : ℝ} {z₁ z₂ : ℝ → ℂ}
    (hc₁ : ContinuousOn z₁ (Icc 0 δ)) (hc₂ : ContinuousOn z₂ (Icc 0 δ))
    (hb₁ : ∀ s ∈ Icc (0 : ℝ) δ, ‖z₁ s‖ < 1 / 4) (hb₂ : ∀ s ∈ Icc (0 : ℝ) δ, ‖z₂ s‖ < 1 / 4)
    (h₁ : ∃ r ∈ Ioo (0 : ℝ) 1, z₁ 0 = r * Complex.I ^ j.val)
    (h₂ : ∃ r ∈ Ioo (0 : ℝ) 1, z₂ 0 = r * Complex.I ^ (1 - j).val)
    (hs₁ : ∀ s ∈ Ioc (0 : ℝ) δ, z₁ s ∈ sector (j - 1))
    (hs₂ : ∀ s ∈ Ioc (0 : ℝ) δ, z₂ s ∈ sector (1 - j)) :
    ∃ B : ℝ × ℝ → Y, ContinuousOn B (Icc 0 1 ×ˢ Icc 0 δ) ∧
      (∀ s ∈ Icc (0 : ℝ) δ, B (0, s) = σ₁ ((c₁.symm (z₁ s) : S₁) : M₁)) ∧
      (∀ s ∈ Icc (0 : ℝ) δ, B (1, s) = σ₂ ((c₂.symm (z₂ s) : S₂) : M₂)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (0 : ℝ) ≤ δ → B (t, 0) ∈ K' \ Pts') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) δ, B (t, s) ∈ sewn c₁ c₂ σ₁ σ₂ N \ K' := by
  obtain ⟨r₁, hr₁, he₁⟩ := h₁
  obtain ⟨r₂, hr₂, he₂⟩ := h₂
  set w₁ : ℝ → ℂ := fun s => z₁ s * (-Complex.I) ^ j.val with hw₁def
  set w₂ : ℝ → ℂ := fun s => z₂ s * (-Complex.I) ^ (1 - j).val with hw₂def
  have hw₁0 : w₁ 0 = r₁ := by simp [w₁, he₁, mul_assoc, ← mul_pow]
  have hw₂0 : w₂ 0 = r₂ := by simp [w₂, he₂, mul_assoc, ← mul_pow]
  have hre₁ : ∀ s ∈ Icc (0 : ℝ) δ, 0 < (w₁ s).re := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | e
    · simp [hw₁0, hr₁.1]
    · exact (turned_mem_quadrant.1 (hs₁ s ⟨e, hs.2⟩)).1
  have hre₂ : ∀ s ∈ Icc (0 : ℝ) δ, 0 < (w₂ s).re := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | e
    · simp [hw₂0, hr₂.1]
    · exact (turned_mem_quadrant.2 (hs₂ s ⟨e, hs.2⟩)).1
  set x₁ : ℝ → ℝ := fun s => (w₁ s).im / (w₁ s).re with hx₁def
  set x₂ : ℝ → ℝ := fun s => (w₂ s).im / (w₂ s).re with hx₂def
  let slope : ℝ × ℝ → ℝ := fun p => (1 - p.1) * x₁ p.2 + p.1 * -x₂ p.2
  let height : ℝ × ℝ → ℝ := fun p => (1 - p.1) * -(2 * ‖z₁ p.2‖) + p.1 * (2 * ‖z₂ p.2‖)
  have hheight : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) δ, height (t, s) ∈ Ioo (-1 : ℝ) 1 :=
    fun t ht s hs => by
      constructor <;> simp only [height] <;>
        nlinarith [hb₁ s hs, hb₂ s hs, norm_nonneg (z₁ s), norm_nonneg (z₂ s), ht.1, ht.2]
  refine ⟨fun p => N (endDir j * lineDir (slope p), height p), ?_, fun s hs => ?_,
    fun s hs => ?_, fun t ht hδ => ?_, fun t ht s hs => ?_⟩
  · have hn : ∀ {z : ℝ → ℂ}, ContinuousOn z (Icc 0 δ) →
        ContinuousOn (fun p : ℝ × ℝ => z p.2) (Icc 0 1 ×ˢ Icc 0 δ) :=
      fun hz => hz.comp continuous_snd.continuousOn fun p hp => hp.2
    have hx : ∀ {z : ℝ → ℂ} (k : ZMod 4), ContinuousOn z (Icc 0 δ) →
        (∀ s ∈ Icc (0 : ℝ) δ, 0 < (z s * (-Complex.I) ^ k.val).re) →
        ContinuousOn (fun p : ℝ × ℝ => (z p.2 * (-Complex.I) ^ k.val).im /
          (z p.2 * (-Complex.I) ^ k.val).re) (Icc 0 1 ×ˢ Icc 0 δ) := fun k hz hp =>
      (Complex.continuous_im.comp_continuousOn ((hn hz).mul continuousOn_const)).div
        (Complex.continuous_re.comp_continuousOn ((hn hz).mul continuousOn_const))
        fun p hp' => (hp _ hp'.2).ne'
    have hslope : ContinuousOn slope (Icc 0 1 ×ˢ Icc 0 δ) :=
      ((continuousOn_const.sub continuousOn_fst).mul (hx j hc₁ hre₁)).add
        (continuousOn_fst.mul (hx (1 - j) hc₂ hre₂).neg)
    have hh : ContinuousOn height (Icc 0 1 ×ˢ Icc 0 δ) :=
      ((continuousOn_const.sub continuousOn_fst).mul
        (continuousOn_const.mul (hn hc₁).norm).neg).add
        (continuousOn_fst.mul (continuousOn_const.mul (hn hc₂).norm))
    exact h.continuousOn_neck.comp
      ((continuousOn_const.mul (continuous_lineDir.comp_continuousOn hslope)).prodMk hh)
      fun p hp => ⟨mem_univ _, Ioo_subset_Icc_self (hheight p.1 hp.1 p.2 hp.2)⟩
  · simp only [slope, height, sub_zero, one_mul, zero_mul, add_zero]
    exact neck_eq_left_of_re_pos h (by linarith [hb₁ s hs]) (hre₁ s hs)
  · simp only [slope, height, sub_self, one_mul, zero_mul, zero_add]
    have e : N (turnSide (endDir (1 - j) * lineDir (x₂ s)), - -(2 * ‖z₂ s‖)) =
        σ₂ ((c₂.symm (z₂ s) : S₂) : M₂) :=
      neck_eq_left_of_re_pos h.symm (by linarith [hb₂ s hs]) (hre₂ s hs)
    rwa [turnSide_endDir_mul_lineDir, sub_sub_cancel, neg_neg] at e
  · have h0 : slope (t, 0) = 0 := by simp [slope, x₁, x₂, hw₁0, hw₂0]
    obtain ⟨hk, hp⟩ := hband (endDir j * lineDir (slope (t, 0))) _
      (hheight t ht 0 ⟨le_rfl, hδ⟩)
    exact ⟨hk.2 ⟨j, by rw [h0, lineDir_zero, mul_one]⟩, hp⟩
  · have hsI := Ioc_subset_Icc_self hs
    have hh := hheight t ht s hsI
    refine ⟨h.neck_mem_sewn (Ioo_subset_Icc_self hh), fun q => ?_⟩
    obtain ⟨k, hk⟩ := (hband _ _ hh).1.1 q
    have hzero := eq_zero_of_endDir_mul_lineDir hk
    have e₁ : x₁ s < 0 :=
      div_neg_of_neg_of_pos (turned_mem_quadrant.1 (hs₁ s hs)).2 (hre₁ s hsI)
    have e₂ : 0 < x₂ s := div_pos (turned_mem_quadrant.2 (hs₂ s hs)).2 (hre₂ s hsI)
    simp only [slope] at hzero
    rcases ht.1.eq_or_lt with rfl | ht0
    · linarith
    · nlinarith [mul_pos ht0 e₂, ht.2]

/-- A part of a pushed arc of one side, carried to the sewn surface. -/
theorem piece_of_pushed (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N) {K Pts : Set M₁} {K' Pts' : Set Y}
    (hKS : K ⊆ S₁) (hK₀ : centre c₁ ∈ K) (hP₀ : centre c₁ ∈ Pts)
    (hK : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ K' ↔ x ∈ K)
    (hP : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ Pts' → x ∈ Pts)
    {c c' : OpenPartialHomeomorph S₁ ℂ} {k k' : ZMod 4} {f : ℝ → ℝ → M₁}
    (H : IsPushedArc K Pts c k c' k' f) {η : ℝ} (hη : η ∈ Ioc (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hφI : MapsTo φ (Icc 0 1) (Icc 0 1))
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, φ t ∉ Ioo (0 : ℝ) 1 → f (φ t) 0 ∈ S₁ \ {centre c₁}) :
    ∃ A : ℝ × ℝ → Y, (∀ t s : ℝ, A (t, s) = σ₁ (f (φ t) s)) ∧
      ContinuousOn A (Icc 0 1 ×ˢ Icc 0 η) ∧
      (∀ t : ℝ, φ t ∈ Ioo (0 : ℝ) 1 → A (t, 0) ∈ K' \ Pts') ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) η,
        A (t, s) ∈ (σ₁ '' (S₁ \ {centre c₁})) \ K' := by
  obtain ⟨hf, -, -, hin, -, -, hpush⟩ := H
  have hin' : ∀ t : ℝ, φ t ∈ Ioo (0 : ℝ) 1 → f (φ t) 0 ∈ S₁ \ {centre c₁} := fun t ht =>
    ⟨hKS (hin _ ht).1, fun e => (hin _ ht).2 (e ▸ hP₀)⟩
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioc (0 : ℝ) η,
      f (φ t) s ∈ S₁ \ {centre c₁} ∧ f (φ t) s ∉ K := fun t ht s hs => by
    obtain ⟨hS, hK'⟩ := (hpush s ⟨hs.1, hs.2.trans hη.2⟩).2.2 _ (hφI ht)
    exact ⟨⟨hS, fun e => hK' (e ▸ hK₀)⟩, hK'⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) η, f (φ t) s ∈ S₁ \ {centre c₁} := by
    intro t ht s hs
    rcases hs.1.eq_or_lt with rfl | e
    · by_cases ht' : φ t ∈ Ioo (0 : ℝ) 1
      exacts [hin' t ht', hend t ht ht']
    · exact (hoff t ht s ⟨e, hs.2⟩).1
  refine ⟨fun p => σ₁ (f (φ p.1) p.2), fun _ _ => rfl,
    h.continuousOn_left.comp (hf.comp (f := fun p : ℝ × ℝ => (φ p.1, p.2)) (by fun_prop)
    fun p hp => ⟨hφI hp.1, hp.2.1, hp.2.2.trans hη.2⟩) fun p hp => hmem p.1 hp.1 p.2 hp.2,
    fun t ht => ⟨(hK _ (hin' t ht)).2 (hin _ ht).1, fun e => (hin _ ht).2 (hP _ (hin' t ht) e)⟩,
    fun t ht s hs => ⟨mem_image_of_mem _ (hoff t ht s hs).1,
      fun e => (hoff t ht s hs).2 ((hK _ (hoff t ht s hs).1).1 e)⟩⟩

/-- Two squares with a common side are run one after the other. -/
theorem exists_concat {J : Set ℝ} (hJ : IsClosed J) {f g : ℝ × ℝ → Y}
    (hf : ContinuousOn f (Icc 0 1 ×ˢ J)) (hg : ContinuousOn g (Icc 0 1 ×ˢ J))
    (he : ∀ s ∈ J, f (1, s) = g (0, s)) :
    ∃ F : ℝ × ℝ → Y, ContinuousOn F (Icc 0 1 ×ˢ J) ∧
      (∀ t ≤ (1 / 2 : ℝ), ∀ s : ℝ, F (t, s) = f (2 * t, s)) ∧
      ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ s ∈ J, F (t, s) = g (2 * t - 1, s) := by
  let F : ℝ × ℝ → Y := fun p => if p.1 ≤ 1 / 2 then f (2 * p.1, p.2) else g (2 * p.1 - 1, p.2)
  have h₁ : ∀ t ≤ (1 / 2 : ℝ), ∀ s : ℝ, F (t, s) = f (2 * t, s) := fun t ht s => if_pos ht
  have h₂ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ s ∈ J, F (t, s) = g (2 * t - 1, s) := fun t ht s hs => by
    rcases ht.1.eq_or_lt with rfl | e
    · rw [h₁ _ le_rfl, show (2 : ℝ) * (1 / 2) = 1 by norm_num, he s hs,
        show (1 : ℝ) - 1 = 0 from sub_self 1]
    · exact if_neg (not_le.2 e)
  refine ⟨F, ?_, h₁, h₂⟩
  have hl : ContinuousOn F (Icc (0 : ℝ) (1 / 2) ×ˢ J) :=
    (hf.comp (f := fun p : ℝ × ℝ => (2 * p.1, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp => h₁ _ hp.1.2 _
  have hr : ContinuousOn F (Icc (1 / 2 : ℝ) 1 ×ˢ J) :=
    (hg.comp (f := fun p : ℝ × ℝ => (2 * p.1 - 1, p.2)) (by fun_prop) fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩).congr fun p hp =>
        h₂ _ hp.1 _ hp.2
  refine (hl.union_of_isClosed hr (isClosed_Icc.prod hJ) (isClosed_Icc.prod hJ)).mono
    fun p hp => ?_
  rcases le_total p.1 (1 / 2) with e | e
  exacts [.inl ⟨⟨hp.1.1, e⟩, hp.2⟩, .inr ⟨⟨e, hp.1.2⟩, hp.2⟩]

omit [TopologicalSpace Y] in
/-- Where two squares are run one after the other, what holds on both holds on the whole. -/
theorem forall_concat {P : Y → Prop} {f g F : ℝ × ℝ → Y} {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (h₁ : ∀ t ≤ (1 / 2 : ℝ), ∀ s : ℝ, F (t, s) = f (2 * t, s))
    (h₂ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ s ∈ J, F (t, s) = g (2 * t - 1, s))
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, P (f (t, s))) (hg : ∀ t ∈ Icc (0 : ℝ) 1, P (g (t, s))) :
    ∀ t ∈ Icc (0 : ℝ) 1, P (F (t, s)) := fun t ht => by
  rcases le_total t (1 / 2) with e | e
  · rw [h₁ t e s]
    exact hf _ ⟨by linarith [ht.1], by linarith⟩
  · rw [h₂ t ⟨e, ht.2⟩ s hs]
    exact hg _ ⟨by linarith, by linarith [ht.2]⟩

/-- **An arc across the band and back.** -/
theorem exists_isPushedArc_return (h : IsSeam S₁ c₁ S₂ c₂ σ₁ σ₂ N)
    {K : Set M₁} {Pts : Set M₁} {K' Pts' : Set Y}
    (hKS : K ⊆ S₁) (hK₀ : centre c₁ ∈ K) (hP₀ : centre c₁ ∈ Pts)
    (hK : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ K' ↔ x ∈ K)
    (hP : ∀ x ∈ S₁ \ {centre c₁}, σ₁ x ∈ Pts' → x ∈ Pts)
    (haxes : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((c₁.symm z : S₁) : M₁) ∈ K)
    {L Q : Set M₂} (hLS : L ⊆ S₂) (hL₀ : centre c₂ ∈ L) (hQ₀ : centre c₂ ∈ Q)
    (hL : ∀ x ∈ S₂ \ {centre c₂}, σ₂ x ∈ K' ↔ x ∈ L)
    (hQ : ∀ x ∈ S₂ \ {centre c₂}, σ₂ x ∈ Pts' → x ∈ Q)
    (haxes₂ : ∀ z ∈ ball (0 : ℂ) 1, z.im = 0 ∨ z.re = 0 → ((c₂.symm z : S₂) : M₂) ∈ L)
    (hband : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (N (u, t) ∈ K' ↔ ∃ k, u = endDir k) ∧ N (u, t) ∉ Pts')
    {c c' : OpenPartialHomeomorph S₁ ℂ} (hc : c.target = ball 0 1) (hc' : c'.target = ball 0 1)
    {ε ε' : ℝ} {cc cc' : OpenPartialHomeomorph (sewn c₁ c₂ σ₁ σ₂ N) ℂ}
    (hcc : BorderedFloer.CodeGluing.IsCarried σ₁ (centre c₁) c ε cc)
    (hcc' : BorderedFloer.CodeGluing.IsCarried σ₁ (centre c₁) c' ε' cc')
    {k k' j i : ZMod 4} {f : ℝ → ℝ → M₁} (H : IsPushedArc K Pts c k c₁ j f)
    {f' : ℝ → ℝ → M₂} (H' : IsPushedArc L Q c₂ (1 - j) c₂ i f')
    {f'' : ℝ → ℝ → M₁} (H'' : IsPushedArc K Pts c₁ (1 - i) c' k' f'') :
    ∃ g, IsPushedArc K' Pts' cc k cc' k' g := by
  -- short ends at the two outer centres and short cuts at the inner ones
  obtain ⟨δ, hδ, hs, hr⟩ := H.endsAt_reverse.exists_small hc hKS hcc.1.1
  obtain ⟨δ', hδ', hs', hr'⟩ := H''.endsAt.exists_small hc' hKS hcc'.1.1
  obtain ⟨a, ha, d₁, hd₁, z₁, hz₁c, hz₁, h₁0, h₁s⟩ :=
    exists_cut h.target_left hKS haxes H.endsAt (ρ := 1 / 4) (by norm_num)
  obtain ⟨b, hb, d₂, hd₂, z₂, hz₂c, hz₂, h₂0, h₂s⟩ :=
    exists_cut h.target_right hLS haxes₂ H'.endsAt_reverse (ρ := 1 / 4) (by norm_num)
  obtain ⟨b', hb', d₃, hd₃, z₃, hz₃c, hz₃, h₃0, h₃s⟩ :=
    exists_cut h.target_right hLS haxes₂ H'.endsAt (ρ := 1 / 4) (by norm_num)
  obtain ⟨a', ha', d₄, hd₄, z₄, hz₄c, hz₄, h₄0, h₄s⟩ :=
    exists_cut h.target_left hKS haxes H''.endsAt_reverse (ρ := 1 / 4) (by norm_num)
  obtain ⟨η, hη, hηd, hη₁, hη₂, hη₃, hη₄⟩ : ∃ η : ℝ, η ∈ Ioc (0 : ℝ) 1 ∧
      (η ≤ δ ∧ η ≤ δ') ∧ η ≤ d₁ ∧ η ≤ d₂ ∧ η ≤ d₃ ∧ η ≤ d₄ := by
    refine ⟨min (min δ δ') (min (min d₁ d₂) (min d₃ d₄)), ⟨lt_min (lt_min hδ.1 hδ'.1)
      (lt_min (lt_min hd₁.1 hd₂.1) (lt_min hd₃.1 hd₄.1)), ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans hδ.2
    all_goals simp
  have hI : ∀ {d : ℝ}, η ≤ d → Icc (0 : ℝ) η ⊆ Icc 0 d := fun hd => Icc_subset_Icc_right hd
  have hI' : ∀ {d : ℝ}, η ≤ d → Ioc (0 : ℝ) η ⊆ Ioc 0 d := fun hd => Ioc_subset_Ioc_right hd
  -- the two strips
  obtain ⟨B, hBc, hB0, hB1, hBl, hBp⟩ := exists_band_strip h hband (hz₁c.mono (hI hη₁))
    (hz₂c.mono (hI hη₂)) (fun s hs => mem_ball_zero_iff.1 (hz₁ s (hI hη₁ hs)).1.1)
    (fun s hs => mem_ball_zero_iff.1 (hz₂ s (hI hη₂ hs)).1.1) h₁0 h₂0
    (fun s hs => h₁s s (hI' hη₁ hs)) (fun s hs => h₂s s (hI' hη₂ hs))
  have hband' : ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1,
      (N (turnSide u, -t) ∈ K' ↔ ∃ k, u = endDir k) ∧ N (turnSide u, -t) ∉ Pts' := fun u t ht => by
    obtain ⟨h1, h2⟩ := hband (turnSide u) (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact ⟨h1.trans (exists_turnSide_eq_endDir_iff u), h2⟩
  obtain ⟨B', hB'c, hB'0, hB'1, hB'l, hB'p⟩ := exists_band_strip h.symm hband' (hz₃c.mono (hI hη₃))
    (hz₄c.mono (hI hη₄)) (fun s hs => mem_ball_zero_iff.1 (hz₃ s (hI hη₃ hs)).1.1)
    (fun s hs => mem_ball_zero_iff.1 (hz₄ s (hI hη₄ hs)).1.1) h₃0 h₄0
    (fun s hs => h₃s s (hI' hη₃ hs)) (fun s hs => h₄s s (hI' hη₄ hs))
  rw [IsSeam.sewn_symm] at hB'p
  -- the three pieces of the given arcs
  have hlin : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 →
      MapsTo (fun t => (1 - t) * u + t * v) (Icc 0 1) (Icc 0 1) := fun {u v} hu hv t ht =>
    ⟨by nlinarith [hu.1, hv.1, ht.1, ht.2], by nlinarith [hu.2, hv.2, ht.1, ht.2]⟩
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * (1 - b) + t * b' ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | e
    · exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · exact ⟨by nlinarith [mul_pos e hb'.1, hb.2, ht.2],
        by nlinarith [mul_lt_mul_of_pos_left hb'.2 e, hb.1, ht.2]⟩
  obtain ⟨A, hA, hAc, hAl, hAp⟩ := piece_of_pushed h hKS hK₀ hP₀ hK hP H hη
    (φ := fun t => (1 - t) * 0 + t * a) (by fun_prop)
    (hlin (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self ha)) fun t ht hn => by
      rcases ht.1.eq_or_lt with rfl | e
      · simp only [sub_zero, mul_zero, zero_mul, add_zero]
        rw [H.2.1]
        exact ⟨(c.symm 0).2, hcc.centre_eq.2⟩
      · exact absurd ⟨by simpa using mul_pos e ha.1,
          by nlinarith [mul_le_of_le_one_left ha.1.le ht.2, ha.2]⟩ hn
  obtain ⟨A', hA', hMc, hMl, hMp⟩ := piece_of_pushed h.symm hLS hL₀ hQ₀ hL hQ H' hη
    (φ := fun t => (1 - t) * (1 - b) + t * b') (by fun_prop)
    (fun t ht => Ioo_subset_Icc_self (hmid t ht)) fun t ht hn => absurd (hmid t ht) hn
  obtain ⟨A'', hA'', hEc, hEl, hEp⟩ := piece_of_pushed h hKS hK₀ hP₀ hK hP H'' hη
    (φ := fun t => (1 - t) * (1 - a') + t * 1) (by fun_prop)
    (hlin ⟨by linarith [ha'.2], by linarith [ha'.1]⟩ (right_mem_Icc.2 zero_le_one))
    fun t ht hn => by
      rcases ht.2.eq_or_lt with rfl | e
      · simp only [sub_self, zero_mul, one_mul, zero_add]
        rw [H''.2.2.1]
        exact ⟨(c'.symm 0).2, hcc'.centre_eq.2⟩
      · exact absurd ⟨by nlinarith [mul_pos (sub_pos.2 e) (sub_pos.2 ha'.2), ht.1],
          by nlinarith [mul_pos (sub_pos.2 e) ha'.1]⟩ hn
  -- five squares, one after the other
  have hJ : IsClosed (Icc (0 : ℝ) η) := isClosed_Icc
  obtain ⟨F₁, hF₁, hF₁a, hF₁b⟩ := exists_concat hJ hBc hMc fun s hs => by
    rw [hB1 s hs, hA']
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg σ₂ (hz₂ s (hI hη₂ hs)).2.symm
  obtain ⟨F₂, hF₂, hF₂a, hF₂b⟩ := exists_concat hJ hF₁ hB'c fun s hs => by
    rw [hF₁b 1 ⟨by norm_num, le_rfl⟩ s hs, hB'0 s hs, hA']
    norm_num
    exact congrArg σ₂ (hz₃ s (hI hη₃ hs)).2
  obtain ⟨F₃, hF₃, hF₃a, hF₃b⟩ := exists_concat hJ hAc hF₂ fun s hs => by
    rw [hF₂a 0 (by norm_num) s, mul_zero, hF₁a 0 (by norm_num) s, mul_zero, hB0 s hs, hA]
    norm_num
    exact congrArg σ₁ (hz₁ s (hI hη₁ hs)).2
  obtain ⟨F, hF, hFa, hFb⟩ := exists_concat hJ hF₃ hEc fun s hs => by
    rw [hA'', hF₃b 1 ⟨by norm_num, le_rfl⟩ s hs, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      hF₂b 1 ⟨by norm_num, le_rfl⟩ s hs, show (2 : ℝ) * 1 - 1 = 1 by norm_num, hB'1 s hs]
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    exact congrArg σ₁ (hz₄ s (hI hη₄ hs)).2.symm
  have h0η : (0 : ℝ) ∈ Icc (0 : ℝ) η := left_mem_Icc.2 hη.1.le
  have hline₂ : ∀ t ∈ Icc (0 : ℝ) 1, F₂ (t, 0) ∈ K' \ Pts' :=
    forall_concat (P := (· ∈ K' \ Pts')) h0η hF₂a hF₂b
      (forall_concat (P := (· ∈ K' \ Pts')) h0η hF₁a hF₁b (fun t ht => hBl t ht hη.1.le)
        fun t ht => hMl t (hmid t ht))
      fun t ht => hB'l t ht hη.1.le
  have hscale : ∀ s ∈ Icc (0 : ℝ) 1, η * s ∈ Icc (0 : ℝ) η := fun s hs =>
    ⟨mul_nonneg hη.1.le hs.1, mul_le_of_le_one_right hη.1.le hs.2⟩
  refine ⟨fun t s => F (t, η * s), hF.comp (f := fun p : ℝ × ℝ => (p.1, η * p.2)) (by fun_prop)
    fun p hp => ⟨hp.1, hscale p.2 hp.2⟩, ?_, ?_, fun t ht => ?_, ?_, ?_, fun s hs1 => ?_⟩
  · show F (0, η * 0) = _
    rw [mul_zero, hFa 0 (by norm_num), mul_zero, hF₃a 0 (by norm_num), mul_zero,
      hA, hcc.centre_eq.1, ← H.2.1]
    simp
  · show F (1, η * 0) = _
    rw [mul_zero, hFb 1 ⟨by norm_num, le_rfl⟩ 0 h0η, hA'', hcc'.centre_eq.1, ← H''.2.2.1]
    norm_num
  · show F (t, η * 0) ∈ K' ∧ F (t, η * 0) ∉ Pts'
    rw [mul_zero]
    rcases le_total t (1 / 2) with e | e
    · rw [hFa t e 0]
      rcases le_total (2 * t) (1 / 2) with e' | e'
      · rw [hF₃a _ e' 0]
        exact hAl (2 * (2 * t)) ⟨by nlinarith [ht.1, ha.1], by nlinarith [ha.2, ha.1]⟩
      · rw [hF₃b _ ⟨e', by linarith⟩ 0 h0η]
        exact hline₂ _ ⟨by linarith, by linarith⟩
    · rw [hFb t ⟨e, ht.2.le⟩ 0 h0η]
      exact hEl (2 * t - 1) ⟨by nlinarith [mul_pos (sub_pos.2 ht.2) (sub_pos.2 ha'.2)],
        by nlinarith [mul_pos (sub_pos.2 ht.2) ha'.1]⟩
  · refine ⟨min (1 / 4) (δ / 4), lt_min (by norm_num) (by linarith [hδ.1]), fun t ht => ?_⟩
    have e1 : t < 1 / 4 := ht.2.trans_le (min_le_left _ _)
    have e2 : t < δ / 4 := ht.2.trans_le (min_le_right _ _)
    obtain ⟨r, hr0, hrε, he⟩ := hr (1 - 4 * t * a)
      ⟨by nlinarith [ha.2, ht.1], by nlinarith [ha.1, ht.1]⟩
    obtain ⟨r', hr'', he'⟩ := hcc.exists_ray (k := k) hr0.1 hrε
    refine ⟨r', hr'', ?_⟩
    show F (t, η * 0) = _
    rw [mul_zero, hFa t (by linarith), hF₃a _ (by linarith), hA]
    refine (congrArg σ₁ (Eq.trans ?_ he)).trans he'
    congr 1
    ring
  · refine ⟨min (1 / 2) (δ' / 2), lt_min (by norm_num) (by linarith [hδ'.1]), fun t ht => ?_⟩
    have e1 : 1 / 2 ≤ t := by linarith [ht.1, min_le_left (1 / 2 : ℝ) (δ' / 2)]
    have e2 : 2 * (1 - t) < δ' := by linarith [ht.1, min_le_right (1 / 2 : ℝ) (δ' / 2)]
    obtain ⟨r, hr0, hrε, he⟩ := hr' ((1 - (2 * t - 1)) * (1 - a') + (2 * t - 1) * 1)
      ⟨by nlinarith [ha'.2, ht.2], by nlinarith [ha'.1, ht.2]⟩
    obtain ⟨r', hr'', he'⟩ := hcc'.exists_ray (k := k') hr0.1 hrε
    refine ⟨r', hr'', ?_⟩
    show F (t, η * 0) = _
    rw [mul_zero, hFb t ⟨e1, ht.2.le⟩ 0 h0η, hA'']
    exact (congrArg σ₁ he).trans he'
  · have hpos : 0 < η * s := mul_pos hη.1 hs1.1
    have hsη : η * s ∈ Ioc (0 : ℝ) η := ⟨hpos, (hscale s ⟨hs1.1.le, hs1.2⟩).2⟩
    have hsI := Ioc_subset_Icc_self hsη
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · obtain ⟨z, hz, hzε, he⟩ := hs _ (hI' hηd.1 hsη)
      show F (0, η * s) ∈ _
      rw [hFa 0 (by norm_num), mul_zero, hF₃a 0 (by norm_num), mul_zero, hA]
      refine mem_of_eq_of_mem (congrArg σ₁ (Eq.trans ?_ he)) (hcc.mem_cornerSet hz hzε)
      congr 1
      ring
    · obtain ⟨z, hz, hzε, he⟩ := hs' _ (hI' hηd.2 hsη)
      show F (1, η * s) ∈ _
      rw [hFb 1 ⟨by norm_num, le_rfl⟩ _ hsI, hA'']
      refine mem_of_eq_of_mem (congrArg σ₁ (Eq.trans ?_ he)) (hcc'.mem_cornerSet hz hzε)
      congr 1
      ring
    · show F (t, η * s) ∈ _
      let P : Y → Prop := fun y => y ∈ sewn c₁ c₂ σ₁ σ₂ N \ K'
      refine forall_concat (P := P) hsI hFa hFb (forall_concat (P := P) hsI hF₃a hF₃b
        (fun u hu => ⟨.inl (.inl (hAp u hu _ hsη).1), (hAp u hu _ hsη).2⟩)
        (forall_concat (P := P) hsI hF₂a hF₂b (forall_concat (P := P) hsI hF₁a hF₁b
          (fun u hu => hBp u hu _ hsη)
          fun u hu => ⟨.inl (.inr (hMp u hu _ hsη).1), (hMp u hu _ hsη).2⟩)
          fun u hu => hB'p u hu _ hsη))
        (fun u hu => ⟨.inl (.inl (hEp u hu _ hsη).1), (hEp u hu _ hsη).2⟩) t ht

end FloerTheory.BorderedUniqueness

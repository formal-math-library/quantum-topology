/-
A square in space is kept upward while the height function changes.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.Surface.Generic.Contraction
import Canon.Lemmas.RibbonGraph.Surface.SquareMotion

/-!
# Keeping a square upward

Let the height of the points of space near the unit square of the plane `z = 0` change smoothly
with the time, so that at the first and at the last time the second direction of the square points
upward.  In between the square may turn over.  A motion of space near the square, trivial at both
ends, keeps it upward all the time: the square is contracted about its centre, the small square is
turned about the centre so that it stays upward, the turn is undone, and the square is expanded
again.

## Main results

* `Published2.Links.SkeinCategory.exists_upright_coordinates`: the motion.
-/

open Set Filter Function RibbonGraphB
open scoped ContDiff Topology Quaternion

noncomputable section

namespace Published2.Links.SkeinCategory

/-- The differentials of the members of a smooth family of functions on an open set of space depend
continuously on the time, the point and the direction. -/
theorem continuousOn_fderiv_slice {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) {h : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => h z.1 z.2) (univ ×ˢ W)) :
    ContinuousOn (fun z : ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => fderiv ℝ (h z.1) z.2.1 z.2.2)
      (univ ×ˢ W ×ˢ univ) := by
  have hO : IsOpen (univ ×ˢ W : Set (ℝ × ℝ × ℝ × ℝ)) := isOpen_univ.prod hW
  have e : ∀ z ∈ (univ ×ˢ W ×ˢ univ : Set (ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      fderiv ℝ (h z.1) z.2.1 z.2.2 =
        fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => h z.1 z.2) (z.1, z.2.1) (0, z.2.2) := fun z hz => by
    have hd : HasFDerivAt (h z.1) ((fderiv ℝ (fun z : ℝ × ℝ × ℝ × ℝ => h z.1 z.2)
        (z.1, z.2.1)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) z.2.1 :=
      HasFDerivAt.comp (f := fun y : ℝ × ℝ × ℝ => (z.1, y)) z.2.1
        ((hh.contDiffAt (hO.mem_nhds ⟨trivial, hz.2.1⟩)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2.1)
    rw [hd.fderiv]
    rfl
  refine ContinuousOn.congr ?_ e
  refine ContinuousOn.clm_apply ?_ (by fun_prop)
  exact (hh.continuousOn_fderiv_of_isOpen hO (by simp)).comp (by fun_prop)
    fun z hz => ⟨trivial, hz.2.1⟩

/-- A family of turns about the point `m` by the quaternions `H`, on the schedule of
`RibbonGraphB.moveTime`, supported in a ball about `m`. -/
theorem exists_turn_about {H : ℝ × ℝ → ℍ[ℝ]} (hH : ContDiff ℝ ∞ H) (hne : ∀ p, H p ≠ 0)
    (h0 : ∀ u τ, τ ≤ 0 → H (u, τ) = 1) (h2 : ∀ u τ, 1 ≤ u → H (u, τ) = 1) (m : ℝ × ℝ × ℝ) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ R : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => R z.1 z.2) ∧
      (∀ t, ∀ x ∉ Metric.closedBall m ρ, R t x = x) ∧
      (∀ t, t ≤ 1 / 4 ∨ 3 / 4 ≤ t → ∀ x, R t x = x) ∧ (∀ t, Injective (R t)) ∧
      (∀ t x, 0 < det3 (fderiv ℝ (R t) x (1, 0, 0)) (fderiv ℝ (R t) x (0, 1, 0))
        (fderiv ℝ (R t) x (0, 0, 1))) ∧
      ∀ t x, pairing (x - m) (x - m) < ρ ^ 2 / 4 →
        R t x = m + quatTurn (H (4 * t - 2, moveTime t)) (x - m) := by
  set β : ℝ → ℝ := fun p => Real.smoothTransition ((ρ ^ 2 - p) / (ρ ^ 2 - ρ ^ 2 / 4)) with hβ
  have hβc : ContDiff ℝ ∞ β :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  refine ⟨fun t => radialTurn (fun p => H (4 * t - 2, moveTime t * β p)) m, ?_, fun t x hx => ?_,
    fun t ht x => ?_, fun t => radialTurn_injective fun _ => hne _, fun t x => ?_, fun t x hx => ?_⟩
  · exact contDiff_radialTurn (F := fun z : ℝ × ℝ × ℝ × ℝ => fun p =>
        H (4 * z.1 - 2, moveTime z.1 * β p))
      (hH.comp (((contDiff_const.mul (contDiff_fst.comp contDiff_fst)).sub contDiff_const).prodMk
        ((contDiff_moveTime.comp (contDiff_fst.comp contDiff_fst)).mul (hβc.comp contDiff_snd))))
      (fun _ _ => hne _) m contDiff_snd
  · refine radialTurn_eq_self (h0 _ _ (le_of_eq ?_))
    rw [hβ, mul_eq_zero]
    exact Or.inr (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (sq_le_pairing_sub hρ hx)) (by nlinarith)))
  · refine radialTurn_eq_self ?_
    rcases ht with ht | ht
    · refine h0 _ _ (le_of_eq ?_)
      rw [moveTime, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · exact h2 _ _ (by linarith)
  · have hF : ContDiff ℝ ∞ fun z : ℝ × ℝ => H (4 * t - 2, z.1 * (moveTime t * β z.2)) :=
      hH.comp (contDiff_const.prodMk
        (contDiff_fst.mul (contDiff_const.mul (hβc.comp contDiff_snd))))
    have := det3_fderiv_radialTurn_pos (c := m)
      (F := fun s p => H (4 * t - 2, s * (moveTime t * β p))) hF (fun _ _ => hne _)
      (fun p => h0 _ _ (by simp)) x 1
    simp only [one_mul] at this
    exact this
  · show m + quatTurn (H (4 * t - 2, moveTime t * β (pairing (x - m) (x - m)))) (x - m) = _
    rw [hβ]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (x := (ρ ^ 2 - _) / _)
      (by rw [le_div_iff₀ (by nlinarith)]; linarith), mul_one]

/-- Near the centre `m` the turns that keep the vector `v` upward at `m` keep it upward. -/
theorem eventually_upward_turned {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) {h : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => h z.1 z.2) (univ ×ˢ W)) {H : ℝ × ℝ → ℍ[ℝ]}
    (hH : Continuous H) (hne : ∀ p, H p ≠ 0) {m : ℝ × ℝ × ℝ} (hm : m ∈ W) {v : ℝ × ℝ × ℝ}
    (hup : ∀ τ, 0 < fderiv ℝ (h (turnTime τ)) m (quatTurn (H (0, τ)) v)) :
    ∀ᶠ x in 𝓝 m, ∀ τ ∈ Icc (0 : ℝ) 1, 0 < fderiv ℝ (h (turnTime τ))
      (m + quatTurn (H (0, τ)) (x - m)) (quatTurn (H (0, τ)) v) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
  have hQ : ∀ {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}, Continuous f →
      Continuous fun z => quatTurn (H (0, z.2)) (f z) := fun {f} hf =>
    continuous_iff_continuousAt.2 fun z =>
      ContinuousAt.comp (g := fun z : ℍ[ℝ] × ℝ × ℝ × ℝ => quatTurn z.1 z.2)
        (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (H (0, z.2), f z))
        (contDiffAt_quatTurn (p := (_, _)) (hne _)).continuousAt
        ((hH.comp (continuous_const.prodMk continuous_snd)).prodMk hf).continuousAt
  have hz : quatTurn (H (0, τ)) 0 = 0 := by simpa using quatTurn_smul (H (0, τ)) 0 0
  have hO : IsOpen (univ ×ˢ W ×ˢ univ : Set (ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) :=
    isOpen_univ.prod (hW.prod isOpen_univ)
  have hpt : (turnTime τ, m + quatTurn (H (0, τ)) (m - m), quatTurn (H (0, τ)) v) ∈
      (univ ×ˢ W ×ˢ univ : Set (ℝ × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) := by
    rw [sub_self, hz, add_zero]
    exact ⟨trivial, hm, trivial⟩
  have hc := ContinuousAt.comp (f := fun z : (ℝ × ℝ × ℝ) × ℝ => (turnTime z.2,
      m + quatTurn (H (0, z.2)) (z.1 - m), quatTurn (H (0, z.2)) v)) (x := (m, τ))
    ((continuousOn_fderiv_slice hW hh).continuousAt (hO.mem_nhds hpt))
    ((contDiff_turnTime.continuous.comp continuous_snd).prodMk
      ((continuous_const.add (hQ (continuous_fst.sub continuous_const))).prodMk
        (hQ continuous_const))).continuousAt
  refine continuousAt_const.eventually_lt hc ?_
  show 0 < fderiv ℝ (h (turnTime τ)) (m + quatTurn (H (0, τ)) (m - m)) (quatTurn (H (0, τ)) v)
  rw [sub_self, hz, add_zero]
  exact hup τ

/-- The second derivative direction of a function on a contracted and turned square. -/
theorem fderiv_turned_square {W : Set (ℝ × ℝ × ℝ)} {f : ℝ × ℝ × ℝ → ℝ} {k : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hk : Differentiable ℝ k) (hf : ∀ x ∈ W, DifferentiableAt ℝ f x) {g : ℍ[ℝ]} {a : ℝ}
    {m : ℝ × ℝ × ℝ}
    (heq : ∀ p ∈ unitSquare, k (p.1, p.2, 0) = m + quatTurn g ((1 - a) • ((p.1, p.2, 0) - m)))
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) (hqW : k (q.1, q.2, 0) ∈ W) :
    fderiv ℝ (fun p : ℝ × ℝ => f (k (p.1, p.2, 0))) q (0, 1) =
      (1 - a) * fderiv ℝ f (k (q.1, q.2, 0)) (quatTurn g (0, 1, 0)) := by
  set ι : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) with hι
  have hιp : ∀ p : ℝ × ℝ, ι p = (p.1, p.2, 0) := fun p => rfl
  have hF : HasFDerivAt (fun p : ℝ × ℝ => m + quatTurnCLM g ((1 - a) • (ι p - m)))
      ((quatTurnCLM g).comp ((1 - a) • ι)) q :=
    ((quatTurnCLM g).hasFDerivAt.comp q ((ι.hasFDerivAt.sub_const m).const_smul (1 - a))).const_add m
  have hu : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have hkι : DifferentiableAt ℝ (fun p : ℝ × ℝ => k (ι p)) q := (hk _).comp q ι.differentiableAt
  have hd : fderiv ℝ (fun p : ℝ × ℝ => k (ι p)) q = (quatTurnCLM g).comp ((1 - a) • ι) :=
    hu.eq hkι.hasFDerivAt.hasFDerivWithinAt (hF.hasFDerivWithinAt.congr heq (heq q hq))
  have hc : fderiv ℝ (fun p : ℝ × ℝ => f (k (ι p))) q =
      (fderiv ℝ f (k (ι q))).comp (fderiv ℝ (fun p : ℝ × ℝ => k (ι p)) q) :=
    fderiv_comp q (hf _ hqW) hkι
  show fderiv ℝ (fun p : ℝ × ℝ => f (k (ι p))) q (0, 1) = _
  rw [hc, hd]
  simp [hι]

/-- **A square is kept upward.** Let `h σ` be a smooth family of functions near the unit square of
the plane `z = 0`, without critical point at the centre, which grow in the second direction of the
square for `σ = 0` and for `σ = 1`. A smooth family of maps of space, supported near the square and
trivial at both ends, moves the square so that the functions always grow in its second direction. -/
theorem exists_upright_coordinates {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hsq : ∀ q ∈ unitSquare, ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ W) {h : ℝ → ℝ × ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => h z.1 z.2) (univ ×ˢ W))
    (hne : ∀ σ ∈ Icc (0 : ℝ) 1, fderiv ℝ (h σ) (1 / 2, 1 / 2, 0) ≠ 0)
    (h0 : ∀ q ∈ unitSquare, 0 < fderiv ℝ (h 0) (q.1, q.2, 0) (0, 1, 0))
    (h1 : ∀ q ∈ unitSquare, 0 < fderiv ℝ (h 1) (q.1, q.2, 0) (0, 1, 0)) :
    ∃ (k : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : Set (ℝ × ℝ × ℝ)),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => k z.1 z.2) ∧ IsCompact Z ∧ Z ⊆ W ∧
      (∀ t, ∀ v ∉ Z, k t v = v) ∧ (∀ t, ∀ v ∈ Z, k t v ∈ Z) ∧
      (∀ t, t ≤ 0 ∨ 1 ≤ t → ∀ v, k t v = v) ∧ (∀ t, Injective (k t)) ∧
      (∀ t v, 0 < det3 (fderiv ℝ (k t) v (1, 0, 0)) (fderiv ℝ (k t) v (0, 1, 0))
        (fderiv ℝ (k t) v (0, 0, 1))) ∧
      ∀ t, ∀ q ∈ unitSquare,
        0 < fderiv ℝ (fun p : ℝ × ℝ => h (turnTime (moveTime t)) (k t (p.1, p.2, 0))) q (0, 1) := by
  set m : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 0) with hm
  have hmids : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by norm_num [unitSquare]
  have hmW : m ∈ W := hsq _ hmids
  -- the covectors at the centre
  set n : ℝ → ℝ × ℝ × ℝ := fun σ => (fderiv ℝ (h σ) m (1, 0, 0), fderiv ℝ (h σ) m (0, 1, 0),
    fderiv ℝ (h σ) m (0, 0, 1)) with hn
  have hpn : ∀ σ w, pairing (n σ) w = fderiv ℝ (h σ) m w := fun σ w => by
    conv_rhs => rw [show w = w.1 • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      w.2.1 • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + w.2.2 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul, pairing, hn]
    ring
  have hnc : Continuous n := by
    have hc : ∀ w : ℝ × ℝ × ℝ, Continuous fun σ => fderiv ℝ (h σ) m w := fun w =>
      continuousOn_univ.1 ((continuousOn_fderiv_slice hW hh).comp (f := fun σ : ℝ => (σ, m, w))
        (by fun_prop) fun σ _ => ⟨trivial, hmW, trivial⟩)
    exact (hc _).prodMk ((hc _).prodMk (hc _))
  have hnne : ∀ σ ∈ Icc (0 : ℝ) 1, n σ ≠ 0 := fun σ hσ e => hne σ hσ <| by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [← hpn, e]
    simp [pairing]
  obtain ⟨H, hH, hHne, hH0, hH1, hH2, hH3, hHup⟩ := exists_turn_keeping (v := (0, 1, 0)) (by simp)
    hnc.continuousOn hnne (by rw [hpn]; exact h0 _ hmids) (by rw [hpn]; exact h1 _ hmids)
  simp only [hpn] at hHup
  -- a box around the square, and a ball around the centre inside it
  obtain ⟨η, hη, hbox⟩ := exists_box_subset (A := (univ : Set ℝ) ×ˢ W) (isOpen_univ.prod hW)
    (fun _ _ q hq => ⟨trivial, hsq q hq⟩)
  have hZW : shrinkBox η η ⊆ W := fun v hv =>
    (hbox (show ((0 : ℝ), v) ∈ Icc (-η) (1 + η) ×ˢ shrinkBox η η from
      ⟨⟨by linarith, by linarith⟩, hv⟩)).2
  set ρ : ℝ := min η (1 / 2) with hρdef
  have hρ : 0 < ρ := lt_min hη (by norm_num)
  have hball : Metric.closedBall m ρ ⊆ shrinkBox η η := fun v hv => by
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff, max_le_iff, abs_le, abs_le, abs_le] at hv
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩ := hv
    simp only [hm, Prod.fst_sub, Prod.snd_sub, sub_zero] at a1 a2 b1 b2 c1 c2
    have e1 : ρ ≤ η := min_le_left _ _
    have e2 : ρ ≤ 1 / 2 := min_le_right _ _
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨R, hRs, hRfix, hRend, hRinj, hRdet, hRnear⟩ := exists_turn_about hH hHne hH0 hH2 m hρ
  -- how far the square is contracted
  have hsmall : ∀ᶠ x in 𝓝 m, pairing (x - m) (x - m) < ρ ^ 2 / 4 := by
    have hc : Continuous fun x : ℝ × ℝ × ℝ => pairing (x - m) (x - m) := by
      unfold pairing
      fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp [pairing]; positivity)
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.1
    (hsmall.and (eventually_upward_turned hW hh hH.continuous hHne hmW hHup))
  set m₀ : ℝ := min (1 / 2) ε with hm₀
  have hm0 : 0 < m₀ := lt_min (by norm_num) hε
  have hm2 : m₀ ≤ 1 / 2 := min_le_left _ _
  set w : ℝ → ℝ := fun t => (1 - m₀) * shrinkTime t with hwdef
  have hw01 : ∀ t, w t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨mul_nonneg (by linarith) (shrinkTime_mem t).1,
      lt_of_le_of_lt (mul_le_of_le_one_right (by linarith) (shrinkTime_mem t).2) (by linarith)⟩
  -- the contraction
  set a : ℝ × ℝ × ℝ := (0, 0, 0) with ha
  set b : ℝ × ℝ × ℝ := (1, 1, 0) with hb
  have ham : a.1 ≤ m.1 ∧ a.2.1 ≤ m.2.1 ∧ a.2.2 ≤ m.2.2 := by norm_num [ha, hm]
  have hmb : m.1 ≤ b.1 ∧ m.2.1 ≤ b.2.1 ∧ m.2.2 ≤ b.2.2 := by norm_num [hb, hm]
  set P : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t => boxSqueeze η a b m (w t) with hP
  have hPs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => P z.1 z.2 :=
    (contDiff_boxSqueeze η a b m).comp
      (((contDiff_const.mul contDiff_shrinkTime).comp contDiff_fst).prodMk contDiff_snd)
  have hwide : wideBox η a b ⊆ shrinkBox η η := fun v ⟨h1, h2, h3⟩ => by
    simp only [ha, hb, zero_sub, zero_add] at h1 h2 h3
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2, Ioo_subset_Icc_self h3⟩
  have hPfix : ∀ t, ∀ x ∉ shrinkBox η η, P t x = x := fun t x hx =>
    boxSqueeze_eq_self hη fun h => hx (hwide h)
  have hkfix : ∀ t, ∀ x ∉ shrinkBox η η, R t (P t x) = x := fun t x hx => by
    rw [hPfix t x hx, hRfix t x fun h => hx (hball h)]
  have hkinj : ∀ t, Injective fun x => R t (P t x) := fun t =>
    (hRinj t).comp (boxSqueeze_injective hη ham hmb (hw01 t))
  have hkmaps : ∀ t, ∀ x ∈ shrinkBox η η, R t (P t x) ∈ shrinkBox η η := fun t x hx => by
    by_contra hout
    have e : R t (P t x) = x := hkinj t (hkfix t _ hout)
    exact hout (e.symm ▸ hx)
  have hRd : ∀ t, Differentiable ℝ (R t) := fun t =>
    (hRs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hPd : ∀ t, Differentiable ℝ (P t) := fun t =>
    (hPs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  refine ⟨fun t x => R t (P t x), shrinkBox η η, hRs.comp (contDiff_fst.prodMk hPs),
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), hZW, hkfix, hkmaps, fun t ht x => ?_,
    hkinj, fun t x => Pushdown.det3_fderiv_comp_pos (hRd t) (hPd t) x
      (det3_fderiv_boxSqueeze_pos hη ham hmb (hw01 t) x) (hRdet _ _), fun t q hq => ?_⟩
  · have hs : w t = 0 := by
      rcases ht with ht | ht
      · simp only [hwdef, shrinkTime, Real.smoothTransition.zero_of_nonpos
          (show 4 * t ≤ 0 by linarith), zero_mul, mul_zero]
      · simp only [hwdef, shrinkTime, Real.smoothTransition.one_of_one_le
          (show 1 ≤ 4 * t - 3 by linarith), sub_self, mul_zero]
    show R t (boxSqueeze η a b m (w t) x) = x
    rw [hs, boxSqueeze_zero]
    exact hRend t (by rcases ht with ht | ht <;> [left; right] <;> linarith) x
  -- the moved square is a small part of the square, turned about its centre
  set g : ℍ[ℝ] := H (4 * t - 2, moveTime t) with hgdef
  have hPq : ∀ p ∈ unitSquare, P t (p.1, p.2, 0) = m + (1 - w t) • ((p.1, p.2, 0) - m) :=
    fun p hp => boxSqueeze_eq (x := (p.1, p.2, 0)) hη ham hmb (hw01 t) hp.1 hp.2 ⟨le_rfl, le_rfl⟩
  have hin : ∀ p ∈ unitSquare, 1 / 4 < t → t < 3 / 4 → dist (P t (p.1, p.2, 0)) m < ε := by
    intro p hp h4 h34
    have hs : w t = 1 - m₀ := by
      simp only [hwdef, shrinkTime, Real.smoothTransition.one_of_one_le
        (show 1 ≤ 4 * t by linarith), Real.smoothTransition.zero_of_nonpos
        (show 4 * t - 3 ≤ 0 by linarith), sub_zero, mul_one]
    obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hp
    have hle : m₀ ≤ ε := min_le_right _ _
    rw [hPq p ⟨⟨p1, p2⟩, p3, p4⟩, hs, sub_sub_cancel, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos hm0]
    have hn2 : ‖((p.1, p.2, 0) : ℝ × ℝ × ℝ) - m‖ ≤ 1 / 2 := by
      rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        max_le_iff, max_le_iff, abs_le, abs_le, abs_le]
      simp only [hm, Prod.fst_sub, Prod.snd_sub, sub_zero]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    nlinarith
  have hmove : ∀ p ∈ unitSquare, R t (P t (p.1, p.2, 0)) =
      m + quatTurn g ((1 - w t) • ((p.1, p.2, 0) - m)) := fun p hp => by
    by_cases hout : t ≤ 1 / 4 ∨ 3 / 4 ≤ t
    · have hg1 : g = 1 := by
        rcases hout with h | h
        · exact hH0 _ _ (Real.smoothTransition.zero_of_nonpos (by linarith)).le
        · exact hH2 _ _ (by linarith)
      rw [hRend t hout, hg1, quatTurn_one, hPq p hp]
    · simp only [not_or, not_le] at hout
      rw [hRnear t _ (hnear (hin p hp hout.1 hout.2)).1, hPq p hp, add_sub_cancel_left]
  have hσW : ∀ x ∈ W, DifferentiableAt ℝ (h (turnTime (moveTime t))) x := fun x hx =>
    ((hh.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨trivial, hx⟩)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt).differentiableAt (by simp)
  have hqZ : ((q.1, q.2, 0) : ℝ × ℝ × ℝ) ∈ shrinkBox η η := by
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, hη.le⟩
  rw [fderiv_turned_square (k := fun x => R t (P t x)) ((hRd t).comp (hPd t)) hσW hmove hq
    (hZW (hkmaps t _ hqZ)), hmove q hq]
  refine mul_pos (sub_pos.2 (hw01 t).2) ?_
  have hφ : ∃ q' ∈ unitSquare, m + (1 - w t) • (((q.1, q.2, 0) : ℝ × ℝ × ℝ) - m) =
      (q'.1, q'.2, 0) := by
    obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq
    refine ⟨(1 / 2 + (1 - w t) * (q.1 - 1 / 2), 1 / 2 + (1 - w t) * (q.2 - 1 / 2)),
      ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · simp only; nlinarith [(hw01 t).1, (hw01 t).2]
    · simp only; nlinarith [(hw01 t).1, (hw01 t).2]
    · simp only; nlinarith [(hw01 t).1, (hw01 t).2]
    · simp only; nlinarith [(hw01 t).1, (hw01 t).2]
    · ext <;> simp [hm]
  obtain ⟨q', hq', hqq'⟩ := hφ
  rcases le_or_gt t (1 / 4) with h4 | h4
  · have hτ : moveTime t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [show g = 1 from hH0 _ _ hτ.le, quatTurn_one, quatTurn_one, hqq', hτ, turnTime_zero]
    exact h0 q' hq'
  rcases le_or_gt t (1 / 2) with h2 | h2
  · have hx := (hnear (hin q hq h4 (by linarith))).2 _ (moveTime_mem t)
    rw [hPq q hq, add_sub_cancel_left] at hx
    rw [show g = H (0, moveTime t) from hH3 _ _ (by linarith)]
    exact hx
  · have hτ : moveTime t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [show g = 1 from hH1 _ _ hτ.ge, quatTurn_one, quatTurn_one, hqq', hτ, turnTime_one]
    exact h1 q' hq'

end Published2.Links.SkeinCategory

/-
The part of a cut along a parallel sheet beyond the sheet is the piece itself.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Collar.Sheet
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Comparison

/-!
# The far side of a parallel sheet

Beyond a parallel sheet of small scale the cut of small width is carried to the whole piece with
the signs on the edges: first the heights are mixed, the suture function staying put, then the
suture functions, the height staying put.  So the child beyond the sheet is the piece itself, up to
a diffeomorphism that keeps the signs.

## Main results

* `FloerLinks.Detection.Collar.IsNarrow.exists_far`
* `FloerLinks.Detection.Collar.IsNarrow.exists_carried_child`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection.Collar

/-- The gauge switched off below the distance `r`. -/
def farGauge (r u : ℝ) : ℝ := gauge u * Real.smoothTransition (u / r)

/-- The far gauge is smooth. -/
theorem contDiff_farGauge (r : ℝ) : ContDiff ℝ ∞ (farGauge r) :=
  contDiff_gauge.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const r))

/-- The far gauge is not negative. -/
theorem farGauge_nonneg (r u : ℝ) : 0 ≤ farGauge r u :=
  mul_nonneg (gauge_nonneg u) (Real.smoothTransition.nonneg _)

/-- Up to zero the far gauge vanishes. -/
theorem farGauge_of_nonpos {r u : ℝ} (hr : 0 < r) (hu : u ≤ 0) : farGauge r u = 0 := by
  rw [farGauge, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hr.le),
    mul_zero]

/-- From `r` on the far gauge is the gauge. -/
theorem farGauge_of_le {r u : ℝ} (hr : 0 < r) (hu : r ≤ u) : farGauge r u = gauge u := by
  rw [farGauge, Real.smoothTransition.one_of_one_le ((one_le_div hr).2 hu), mul_one]

/-- The far gauge is at most the gauge. -/
theorem farGauge_le_gauge (r u : ℝ) : farGauge r u ≤ gauge u :=
  mul_le_of_le_one_right (gauge_nonneg u) (Real.smoothTransition.le_one _)

/-- The far gauge does not fall. -/
theorem monotone_farGauge {r : ℝ} (hr : 0 < r) : Monotone (farGauge r) := fun u u' h => by
  rcases le_total u 0 with hu | hu
  · rw [farGauge_of_nonpos hr hu]
    exact farGauge_nonneg r u'
  · exact mul_le_mul (monotoneOn_gauge hu (hu.trans h) h)
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right h hr.le))
      (Real.smoothTransition.nonneg _) (gauge_nonneg _)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {P : Piece N} {a η δ ε : ℝ}

/-- Beyond a parallel sheet the cut is carried to the piece with the signs on the edge. -/
theorem IsNarrow.exists_far (h : IsNarrow P δ) (ha : a ^ 2 = 1) (hη : 0 < η) (hηδ : η ≤ δ)
    (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε ≤ 1) :
    ∃ (E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (w : N → ℝ),
      CarriesSide E P.height P.sign w (P.cutSign (collarSheet P a η)) ∧
        (∀ x, 0 ≤ w x ↔ 0 ≤ P.cutHeight (collarSheet P a η) ε x ∧ 0 < dist P a η x) ∧
          ∀ x, 0 ≤ w x → w x = P.cutHeight (collarSheet P a η) ε x := by
  set u := dist P a η with hu_def
  have hus : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_dist
  have hh := P.isCompactSide.contMDiff
  obtain ⟨H₀, hH₀⟩ := isCompact_univ.exists_bound_of_continuousOn P.continuous_height.continuousOn
  set r := min (1 / 4) (ε / (4 * (|H₀| + 1)))
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  set κ := farGauge r
  have hκ : ContDiff ℝ ∞ κ := contDiff_farGauge r
  set w : N → ℝ := fun x => κ (u x) * P.height x - ε
  have hcut : ∀ x, P.cutHeight (collarSheet P a η) ε x = gauge (u x) * P.height x - ε := fun x => by
    rw [Piece.cutHeight, cutGauge_collarSheet ha]
  -- a point of the far side lies beyond `r`
  have hbeyond : ∀ x, ε ≤ gauge (u x) * P.height x → 0 < u x → r < u x := fun x hx hux => by
    by_contra hle
    rw [not_lt] at hle
    have hb : P.height x ≤ |H₀| + 1 :=
      (le_abs_self _).trans ((hH₀ x (mem_univ x)).trans (by linarith [le_abs_self H₀]))
    have hm : gauge (u x) < 4 * r := by
      refine lt_of_lt_of_le (div_lt_self (by positivity) (by nlinarith [pow_pos hux 2])) ?_
      nlinarith [min_le_left (1 / 4) (ε / (4 * (|H₀| + 1))), mul_le_mul hle hle hux.le hr.le]
    have h4 : 4 * r * (|H₀| + 1) ≤ ε := by
      have := min_le_right (1 / 4) (ε / (4 * (|H₀| + 1)))
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have := mul_le_mul_of_nonneg_left hb (gauge_nonneg (u x))
    have := mul_lt_mul_of_pos_right hm (show (0 : ℝ) < |H₀| + 1 by positivity)
    linarith
  have hfar : ∀ x, 0 ≤ w x → r < u x := fun x hx => by
    have hpos : 0 < κ (u x) * P.height x := hε.trans_le (sub_nonneg.1 hx)
    have hux : 0 < u x := by
      by_contra hle
      rw [show κ (u x) = 0 from farGauge_of_nonpos hr (not_lt.1 hle), zero_mul] at hpos
      exact hpos.false
    have hh0 : 0 < P.height x := pos_of_mul_pos_right hpos (farGauge_nonneg r _)
    exact hbeyond x ((sub_nonneg.1 hx).trans
      (mul_le_mul_of_nonneg_right (farGauge_le_gauge r _) hh0.le)) hux
  have hwcut : ∀ x, 0 ≤ w x → w x = P.cutHeight (collarSheet P a η) ε x := fun x hx => by
    simp only [w, κ, hcut, farGauge_of_le hr (hfar x hx).le]
  have hwiff : ∀ x, 0 ≤ w x ↔ 0 ≤ P.cutHeight (collarSheet P a η) ε x ∧ 0 < u x := fun x => by
    refine ⟨fun hx => ⟨hwcut x hx ▸ hx, hr.trans (hfar x hx)⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [hcut, sub_nonneg] at h1
    simp only [w, κ, farGauge_of_le hr (hbeyond x h1 h2).le]
    linarith
  -- the zeros along the first family lie near the edge
  let c : ℝ → N → ℝ := fun t x => (1 - t) + t * κ (u x)
  have hczero : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, c t x * P.height x = t * ε →
      0 < c t x ∧ |P.height x| ≤ δ := fun t ht x hx => by
    have hc0 : 0 ≤ c t x :=
      add_nonneg (sub_nonneg.2 ht.2) (mul_nonneg ht.1 (farGauge_nonneg r _))
    have hc : 0 < c t x := hc0.lt_of_ne fun h0 => by
      rw [← h0, zero_mul] at hx
      have ht0 : t = 0 := (mul_eq_zero.1 hx.symm).resolve_right hε.ne'
      simp [c, ht0] at h0
    have hh0 : 0 ≤ P.height x :=
      nonneg_of_mul_nonneg_right (hx.symm ▸ mul_nonneg ht.1 hε.le) hc
    refine ⟨hc, abs_le.2 ⟨by linarith [h.pos], ?_⟩⟩
    by_contra hbig
    rw [not_le] at hbig
    have hu1 : 1 / 2 ≤ u x := by
      have h1 : 1 ≤ P.height x / η := (one_le_div hη).2 (by linarith)
      have h2 := (abs_le.1 (abs_ledge_le (part P a x))).2
      rw [hu_def, dist]
      linarith
    have hr4 : r ≤ u x := (min_le_left _ _).trans (by linarith)
    have : 1 ≤ c t x := by
      have h2 := two_le_gauge (le_abs.2 (Or.inl hu1))
      simp only [c, κ, farGauge_of_le hr hr4]
      nlinarith [ht.1]
    nlinarith [ht.2, mul_le_mul_of_nonneg_right this hh0]
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf x => (hf x).mdifferentiableAt (by simp)
  let H : ℝ → N → ℝ := fun t x => c t x * P.height x - t * ε
  have hc' : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => c p.1 p.2 :=
    (contMDiff_const.sub contMDiff_fst).add
      (contMDiff_fst.mul ((hκ.contMDiff.comp hus).comp contMDiff_snd))
  have hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2 :=
    (hc'.mul (hh.comp contMDiff_snd)).sub (contMDiff_fst.mul contMDiff_const)
  have hHv : ∀ t x v, mvfderiv (𝓡 3) (H t) x v = c t x * mvfderiv (𝓡 3) P.height x v +
      t * deriv κ (u x) * P.height x * (mvfderiv (𝓡 3) P.height x v / η -
        deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v) := fun t x v => by
    have hF : HasFDerivAt (fun p : ℝ × ℝ => ((1 - t) + t * κ p.2) * p.1 - t * ε) _
        (P.height x, u x) :=
      (((((hκ.differentiable (by simp) (u x)).hasDerivAt.comp_hasFDerivAt (P.height x, u x)
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (P.height x, u x)))).const_mul t).const_add (1 - t)).mul
          hasFDerivAt_fst).sub_const (t * ε)
    refine (mvfderiv_height_dist hF v).trans ?_
    simp [c]
    ring
  have hHpos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → ∀ v, mvfderiv (𝓡 3) P.height x v = 1 →
      deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v = 0 →
        0 < mvfderiv (𝓡 3) (H t) x v := fun t ht x hx v hv hv' => by
    have h1 := (hczero t ht x (sub_eq_zero.1 hx)).1
    have h2 : 0 ≤ P.height x :=
      nonneg_of_mul_nonneg_right ((sub_eq_zero.1 hx).symm ▸ mul_nonneg ht.1 hε.le) h1
    have h3 : 0 ≤ deriv κ (u x) := (monotone_farGauge hr).deriv_nonneg
    rw [hHv, hv, hv', sub_zero]
    have := ht.1
    positivity
  have hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H t) x ≠ 0 := fun t ht x hx he => by
    obtain ⟨v, hv, hv'⟩ := h.exists_raise ha (hczero t ht x (sub_eq_zero.1 hx)).2
    exact (hHpos t ht x hx v hv hv').ne'
      (congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v) he)
  have hHs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have hH0 : H 0 = P.height := funext fun x => by simp [H, c]
  have hH1 : H 1 = w := funext fun x => by simp [H, c, w]
  have hsign : ∀ x v, mvfderiv (𝓡 3) (part P a) x v = a * mvfderiv (𝓡 3) P.sign x v := fun x v =>
    (mvfderiv_planar ((hasFDerivAt_snd (𝕜 := ℝ) (p := (P.height x, P.sign x))).const_mul a)
      (hd hh x) (hd P.contMDiff_sign x) v).trans (by simp)
  have ha' : |a| = 1 := by rcases sq_eq_one_iff.1 ha with rfl | rfl <;> simp
  obtain ⟨E₁, hE₁⟩ := exists_carriesSide_of_family (H := H) (S := fun _ => P.sign) hH
    (P.contMDiff_sign.comp contMDiff_snd) hreg fun t ht x hx hs => by
    refine (Canon.surjective_mfderiv_pair_iff (hd (hHs t) x) (hd P.contMDiff_sign x)).2
      fun A B => ?_
    have hsmall : |part P a x| ≤ 1 := by simp [part, hs]
    have hxδ := (hczero t ht x (sub_eq_zero.1 hx)).2
    obtain ⟨v, hv, hv'⟩ := h.exists_vector ha hxδ hsmall 1 0
    obtain ⟨v₂, -, hv₂'⟩ := h.exists_vector ha hxδ hsmall 0 (a * B)
    have hp := hHpos t ht x hx v hv (by rw [hv', mul_zero])
    refine ⟨v₂ + ((A - mvfderiv (𝓡 3) (H t) x v₂) / mvfderiv (𝓡 3) (H t) x v) • v, ?_, ?_⟩
    · rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hp.ne', add_sub_cancel]
    · have h0 : mvfderiv (𝓡 3) P.sign x v = 0 := by
        rcases mul_eq_zero.1 ((hsign x v).symm.trans hv') with h0 | h0
        · simp [h0] at ha'
        · exact h0
      rw [map_add, map_smul, h0, smul_zero, add_zero]
      have := (hsign x v₂).symm.trans hv₂'
      exact mul_left_cancel₀ (fun h0 => by simp [h0] at ha') this
  -- along the second family the height stays and the suture function is mixed
  let σ : ℝ → N → ℝ := fun t x => a * (c t x * part P a x + t * P.height x * lift (u x))
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => σ p.1 p.2 :=
    contMDiff_const.mul ((hc'.mul (contMDiff_part.comp contMDiff_snd)).add
      ((contMDiff_fst.mul (hh.comp contMDiff_snd)).mul
        ((contDiff_lift.contMDiff.comp hus).comp contMDiff_snd)))
  obtain ⟨E₂, hE₂⟩ := exists_carriesSide_of_family (H := fun _ => w) (S := σ)
    (hH1 ▸ (hHs 1).comp contMDiff_snd) hσ
    (fun t _ x hx => hH1 ▸ hreg 1 (right_mem_Icc.2 zero_le_one) x (hH1 ▸ hx))
    fun t ht x hx hs => by
    have hux : r < u x := hfar x hx.ge
    have hu0 : 0 < u x := hr.trans hux
    have hε' : gauge (u x) * P.height x = ε := by
      have := hwcut x hx.ge
      rw [hx, hcut] at this
      linarith
    have hh0 : 0 < P.height x := pos_of_mul_pos_right (hε' ▸ hε) (gauge_nonneg _)
    have hxδ : |P.height x| ≤ δ := (hczero 1 (right_mem_Icc.2 zero_le_one) x (by
      simp [c, κ, farGauge_of_le hr hux.le, hε'])).2
    have hct : c t x = (1 - t) + t * gauge (u x) := by simp [c, κ, farGauge_of_le hr hux.le]
    have hc : 0 < c t x := by
      rw [hct]
      rcases ht.2.lt_or_eq with ht1 | rfl
      · have := mul_nonneg ht.1 (gauge_nonneg (u x))
        linarith
      · simpa using gauge_pos hu0.ne'
    have hl : 0 < lift (u x) := by rw [lift]; positivity
    have ha0 : a ≠ 0 := fun h0 => by simp [h0] at ha'
    have hs' : c t x * part P a x + t * P.height x * lift (u x) = 0 :=
      (mul_eq_zero.1 hs).resolve_left ha0
    have hs0 : part P a x ≤ 0 := by
      by_contra hpos
      rw [not_le] at hpos
      nlinarith [mul_pos hc hpos, mul_nonneg (mul_nonneg ht.1 hh0.le) hl.le]
    have hband : |part P a x| ≤ 1 := by
      refine abs_le.2 ⟨?_, by linarith⟩
      by_contra hlt
      rw [not_le] at hlt
      have hu1 : 1 / 2 ≤ u x := by
        have := div_nonneg hh0.le hη.le
        rw [hu_def, dist, ledge_of_le hlt.le]
        linarith
      have hm := two_le_gauge (le_abs.2 (Or.inl hu1))
      have hc1 : 1 ≤ c t x := by rw [hct]; nlinarith [ht.1]
      have hh1 : P.height x ≤ 1 := by nlinarith
      have hl1 : lift (u x) ≤ 1 := (le_abs_self _).trans (abs_lift_le _)
      nlinarith [mul_le_mul_of_nonpos_right hc1 (hlt.le.trans (by norm_num : (-1 : ℝ) ≤ 0)),
        mul_le_one₀ ht.2 hh0.le hh1, mul_le_one₀ (mul_le_one₀ ht.2 hh0.le hh1) hl.le hl1]
    refine (Canon.surjective_mfderiv_pair_iff (hd (hH1 ▸ hHs 1) x)
      (hd (hσ.comp (contMDiff_const.prodMk contMDiff_id)) x)).2 ?_
    let p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (mvfderiv (𝓡 3) w x).toLinearMap
    let q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (mvfderiv (𝓡 3) (σ t) x).toLinearMap
    obtain ⟨X, hX, hX'⟩ := h.exists_vector ha hxδ hband 1 0
    obtain ⟨Z, hZ, hZ'⟩ := h.exists_vector ha hxδ hband 0 1
    refine fun A B => exists_eq_of_det_ne_zero (p := p) (q := q) (X := X) (Z := Z) ?_ A B
    have hκeq : κ =ᶠ[𝓝 (u x)] gauge :=
      Filter.mem_of_superset (Ioi_mem_nhds hux) fun y hy => farGauge_of_le hr (le_of_lt hy)
    have hdw : ∀ v, mvfderiv (𝓡 3) w x v = gauge (u x) * mvfderiv (𝓡 3) P.height x v +
        deriv gauge (u x) * P.height x * (mvfderiv (𝓡 3) P.height x v / η -
          deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v) := fun v => by
      rw [← hH1, hHv]
      simp [c, κ, hκeq.deriv_eq, farGauge_of_le hr hux.le]
    have hdσ : ∀ v, mvfderiv (𝓡 3) (σ t) x v = a * (c t x * mvfderiv (𝓡 3) (part P a) x v +
        t * lift (u x) * mvfderiv (𝓡 3) P.height x v +
        t * (deriv gauge (u x) * part P a x + P.height x * deriv lift (u x)) *
          (mvfderiv (𝓡 3) P.height x v / η -
            deriv ledge (part P a x) * mvfderiv (𝓡 3) (part P a) x v)) := fun v => by
      let J : ℝ × ℝ → ℝ := fun p => p.1 / η - ledge p.2
      have hJ : HasFDerivAt J (η⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
          deriv ledge (part P a x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (P.height x, part P a x) := by
        refine HasFDerivAt.sub ?_ ?_
        · simpa [div_eq_mul_inv, mul_comm] using
            (hasFDerivAt_fst (𝕜 := ℝ) (p := (P.height x, part P a x))).const_mul η⁻¹
        · exact HasDerivAt.comp_hasFDerivAt (h₂ := ledge) _
            (contDiff_ledge.differentiable (by simp) _).hasDerivAt hasFDerivAt_snd
      have hF : HasFDerivAt
          (fun p : ℝ × ℝ => a * (((1 - t) + t * κ (J p)) * p.2 + t * p.1 * lift (J p))) _
          (P.height x, part P a x) :=
        (((((hκ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt (P.height x, part P a x)
            hJ).const_mul t).const_add
          (1 - t)).mul hasFDerivAt_snd).add ((hasFDerivAt_fst.const_mul t).mul
            (((hasDerivAt_lift _).differentiableAt.hasDerivAt).comp_hasFDerivAt (P.height x,
                part P a x) hJ))
          |>.const_mul a
      refine (mvfderiv_planar hF (hd hh x) (hd contMDiff_part x) v).trans ?_
      have eJ : J (P.height x, part P a x) = u x := rfl
      simp [eJ, c, hκeq.deriv_eq]
      ring
    have hdet := det_pos (η := η) (d := deriv ledge (part P a x)) hu0 hh0.le hη hs0 ht.1 hc
      (deriv_ledge_nonneg _)
    show mvfderiv (𝓡 3) w x X * mvfderiv (𝓡 3) (σ t) x Z -
      mvfderiv (𝓡 3) w x Z * mvfderiv (𝓡 3) (σ t) x X ≠ 0
    rw [hdw, hdw, hdσ, hdσ, hX, hX', hZ, hZ']
    refine fun h0 => hdet.ne' (mul_left_cancel₀ ha0 ?_)
    rw [mul_zero, ← h0]
    ring
  refine ⟨E₁.trans E₂, w, fun x => ?_, hwiff, hwcut⟩
  have h1 := hE₁ x
  have h2 := hE₂ (E₁ x)
  simp only [hH0, hH1] at h1
  have hσ0 : ∀ y, σ 0 y = P.sign y := fun y => by
    simp [σ, c, part, ← mul_assoc, ← sq, ha]
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun hx => ?_⟩
  have h3 := h2.2.2 (h1.2.1.2 hx)
  have hw0 : w (E₂ (E₁ x)) = 0 := h2.2.1.2 (h1.2.1.2 hx)
  have hσ1 : σ 1 (E₂ (E₁ x)) = P.cutSign (collarSheet P a η) (E₂ (E₁ x)) := by
    rw [cutSign_collarSheet ha]
    simp [σ, c, κ, u, farGauge_of_le hr (hfar _ hw0.ge).le]
  rw [hσ0] at h3
  rw [show (E₁.trans E₂) x = E₂ (E₁ x) from rfl, ← hσ1]
  exact ⟨h3.1.trans (h1.2.2 hx).1, h3.2.trans (h1.2.2 hx).2⟩

/-- The child beyond a parallel sheet is the image of the piece, with its three signs. -/
theorem IsNarrow.exists_carried_child (h : IsNarrow P δ) (ha : a ^ 2 = 1) (hη : 0 < η)
    (hηδ : η ≤ δ) (hε : 0 < ε) (hεδ : ε < δ) (hε1 : ε ≤ 1) {P' : Piece N}
    (hc : P.IsChildOfWidth (collarSheet P a η) ε P')
    (hx : ∃ x ∈ P'.side, 0 < dist P a η x) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, E '' P.side = P'.side ∧ E '' P.edge = P'.edge ∧
      ∀ x ∈ P.edge, (0 < P'.sign (E x) ↔ 0 < P.sign x) ∧ (P'.sign (E x) = 0 ↔ P.sign x = 0) := by
  obtain ⟨E, w, hE, hwiff, hwcut⟩ := h.exists_far ha hη hηδ hε hεδ hε1
  have hEside : ∀ x, 0 ≤ w (E x) ↔ 0 ≤ P.height x := fun x => by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, (hE x).1, (hE x).2.1, eq_comm]
  have himage : E '' P.side = {y | 0 ≤ w y} :=
    subset_antisymm (image_subset_iff.2 fun x hx => (hEside x).2 hx) fun y hy =>
      ⟨E.symm y, (hEside _).1 (by rwa [E.apply_symm_apply]), E.apply_symm_apply y⟩
  obtain ⟨hadm, ⟨x₀, hx₀, hside⟩, ⟨U, hU, hPU, hUe⟩, hsig, -⟩ := hc
  obtain ⟨z, hz, hzu⟩ := hx
  -- the side of the child is the whole far part of the cut
  have hne : ∀ y, 0 ≤ P.cutHeight (collarSheet P a η) ε y → dist P a η y ≠ 0 := fun y hy h0 => by
    rw [Piece.cutHeight, cutGauge_collarSheet ha, h0] at hy
    simp [gauge] at hy
    linarith
  have hCpos : ∀ y ∈ P'.side, 0 < dist P a η y := by
    have hd : Continuous (dist P a η) := contMDiff_dist.continuous
    have hpre : IsPreconnected P'.side := hside ▸ isPreconnected_connectedComponentIn
    refine hpre.subset_left_of_subset_union (isOpen_lt continuous_const hd)
      (isOpen_lt hd continuous_const)
      (Set.disjoint_left.2 fun y (h1 : 0 < dist P a η y) (h2 : dist P a η y < 0) => h1.not_gt h2)
      (fun y hy => (hne y (connectedComponentIn_subset _ x₀ (hside ▸ hy))).lt_or_gt.symm)
          ⟨z, hz, hzu⟩
  have hsideEq : P'.side = {y | 0 ≤ w y} := by
    refine subset_antisymm (fun y hy => (hwiff y).2
      ⟨connectedComponentIn_subset _ x₀ (hside ▸ hy), hCpos y hy⟩) ?_
    have hconn : IsPreconnected {y | 0 ≤ w y} :=
      himage ▸ P.isConnected.isPreconnected.image E E.continuous.continuousOn
    rw [hside, connectedComponentIn_eq (hside ▸ hz)]
    exact hconn.subset_connectedComponentIn
      ((hwiff z).2 ⟨connectedComponentIn_subset _ x₀ (hside ▸ hz), hzu⟩) fun y hy =>
          ((hwiff y).1 hy).1
  have hedge : ∀ x, E x ∈ P'.edge ↔ x ∈ P.edge := fun x => by
    refine ⟨fun hy => ?_, fun hx => ?_⟩
    · have hs : E x ∈ P'.side := (show P'.height (E x) = 0 from hy).ge
      refine (hE x).2.1.1 ?_
      rw [hwcut _ (hsideEq.le hs), ← hUe (hPU hs)]
      exact hy
    · have hw0 := (hE x).2.1.2 hx
      have hs : E x ∈ P'.side := hsideEq.ge hw0.ge
      show P'.height (E x) = 0
      rw [hUe (hPU hs), ← hwcut _ hw0.ge]
      exact hw0
  have hsigns : ∀ x ∈ P.edge, (0 < P'.sign (E x) ↔ 0 < P.sign x) ∧
      (P'.sign (E x) = 0 ↔ P.sign x = 0) := fun x hx =>
    ⟨(hsig _ ((hedge x).2 hx)).1.trans ((hE x).2.2 hx).1,
      (hsig _ ((hedge x).2 hx)).2.trans ((hE x).2.2 hx).2⟩
  refine ⟨E, himage.trans hsideEq.symm, ?_, hsigns⟩
  exact Set.ext fun y => ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hedge x).2 hx, fun hy =>
    ⟨E.symm y, (hedge _).1 (by rwa [E.apply_symm_apply]), E.apply_symm_apply y⟩⟩

end FloerLinks.Detection.Collar

end

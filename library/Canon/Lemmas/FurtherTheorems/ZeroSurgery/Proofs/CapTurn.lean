/-
A sheet turned near a filled suture to an angle of the level.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GoodStep
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies

/-!
# A turn near a filled suture

On the annulus about a filled suture a sheet climbs with the suture function from half a turn.  It
is turned near the edge, inside the collar chart of a handle, until it climbs with the level of the
chart; off the climb its values on the edge are kept.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsClimbAngle`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_capTurn`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

/-- An angle that climbs by `k` full turns, starting from a half turn, between `-r` and `r`,
strictly at the full turns. -/
structure IsClimbAngle (r : ℝ) (k : ℕ) (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ g
  monotone : Monotone g
  eq_of_le : ∀ s ≤ -r, g s = π
  eq_of_ge : ∀ s, r ≤ s → g s = π + 2 * π * k
  deriv_pos : ∀ s, Circle.exp (g s) = 1 → 0 < deriv g s

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {ι : N → M} {P : Piece N} {φ : N → ℂ} {x : N} {e : ℂ × ℝ → M}
  {E : OpenPartialHomeomorph (ℂ × ℝ) N} {η r a b : ℝ} {k : ℕ} {g : ℝ → ℝ}

/-- Along a line of the cylinder a smooth function has the derivative of its differential along the
line, on which the height stays. -/
private theorem surjective_of_line (h : IsCollarChart ι P x e E) {w : ℂ} {t : ℝ} (hw : ‖w‖ = 1)
    (ht : |t| < 2) {F : N → ℝ} (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {A : ℝ → ℝ} {d : ℝ}
    (hA : HasDerivAt A d t) (hFA : ∀ᶠ s in 𝓝 t, F (E (w, s)) = A s) (hd : d ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, F y)) (E (w, t))) := by
  have hp : (w, t) ∈ E.source := h.mem_source_of_norm_eq_one hw (abs_lt.1 ht)
  have hE : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (w, t) :=
    (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  set X : TangentSpace (𝓡 3) (E (w, t)) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) E (w, t) ((0 : ℂ), (1 : ℝ))
  have hline : ∀ G : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G →
      HasDerivAt (fun s => G (E (w, s))) (mvfderiv (𝓡 3) G (E (w, t)) X) t := fun G hG => by
    have hc := mfderiv_comp (w, t) ((hG (E (w, t))).mdifferentiableAt (by simp)) hE
    rw [mfderiv_eq_fderiv] at hc
    have hd' : DifferentiableAt ℝ (G ∘ E) (w, t) :=
      ((contMDiffAt_iff_contDiffAt.1 ((hG (E (w, t))).comp (w, t)
        (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))).differentiableAt (by simp))
    exact (hd'.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id' t))).congr_deriv
        (DFunLike.congr_fun hc ((0 : ℂ), (1 : ℝ)))
  have hcyl : ∀ᶠ s in 𝓝 t, P.height (E (w, s)) = 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht] with s hs
    exact (h.mem_edge _ (h.mem_source_of_norm_eq_one hw (abs_lt.1 hs))).2 hw
  refine surjective_mfderiv_pair ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp))
    ((hF _).mdifferentiableAt (by simp)) (P.isCompactSide.regular _ hcyl.self_of_nhds) (v := X)
    ?_ ?_
  · exact (hline _ P.isCompactSide.contMDiff).unique
      ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcyl)
  · exact ((hline F hF).unique (hA.congr_of_eventuallyEq hFA)).trans_ne hd

/-- Whole turns from a half turn, and less than a half turn more, are no full turn. -/
private theorem exp_ne_one_of_abs_lt {s : ℝ} (hs : |s| < π) (m : ℕ) :
    Circle.exp (π + 2 * π * m + s) ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h
  have h1 : s = ((2 * (n - m) - 1 : ℤ) : ℝ) * π := by push_cast; linarith
  have h2 : (1 : ℝ) ≤ |((2 * (n - m) - 1 : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega)
  rw [h1, abs_mul, abs_of_pos Real.pi_pos] at hs
  nlinarith [Real.pi_pos]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **A turn near a filled suture.** -/
theorem exists_capTurn (h : IsCollarChart ι P x e E)
    (hx : ∀ y ∈ P.filled, ∃ w, ‖w‖ = 1 ∧ E (w, 0) = y) (hφ : P.IsSheet φ) (hη : η ∈ Ioc (0 : ℝ) 1)
    (hS : ∀ w ∈ sphere (0 : ℂ) 1, ∀ t ∈ Icc (-η) η, 0 < fderiv ℝ (P.sign ∘ E) (w, t) (0, 1))
    (hr : 0 < r) (hg : IsClimbAngle r k g) (hk : 0 < k) (ha : a ∈ Ioo (-2 : ℝ) (-1))
    (hb : b ∈ Ioo (1 : ℝ) 2)
    (hfar : ∀ w, ‖w‖ = 1 → ∀ t ∈ Ioo a b, η ≤ |t| → r < |P.sign (E (w, t))|)
    (hφg : ∀ w, ‖w‖ = 1 → ∀ t ∈ Ioo a b, φ (E (w, t)) = Circle.exp (g (P.sign (E (w, t)))))
    {a' b' : ℝ} (ha' : a' ∈ Ioo a (-1)) (hb' : b' ∈ Ioo 1 b) :
    ∃ θ, IsStraightAngle θ ∧ θ (-(1 / 2)) = π ∧ θ (1 / 2) = π + 2 * π * k ∧
      ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∃ (φ₁ : N → ℂ) (F : N → ℝ) (ρ : ℝ), 0 < ρ ∧
        P.IsMovedSheet φ P φ₁ ∧ P.IsMovedSheet φ₁ P φ ∧ ContinuousOn F P.side ∧
        (∀ y ∈ P.side, φ₁ y = φ y * (Circle.exp (F y) : ℂ)) ∧
        (∀ y ∈ P.edge, F y ≠ 0 → ∃ w t, ‖w‖ = 1 ∧ |t| < η ∧ |P.sign y| < r ∧ E (w, t) = y) ∧
        (∀ y ∈ P.edge, y ∉ E '' (sphere 0 1 ×ˢ Ioo a b) → φ₁ =ᶠ[𝓝 y] φ) ∧
        ∀ p ∈ E.source, 1 ≤ ‖p.1‖ → ‖p.1‖ < 1 + ρ → p.2 ∈ Icc a' b' →
          φ₁ (E p) = Circle.exp (θ (p.2 / c)) := by
  have hcyl : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, (w, t) ∈ E.source ∧ E (w, t) ∈ P.edge :=
    fun w hw t ht => by
    have hp := h.mem_source_of_norm_eq_one (p := (w, t)) hw
      ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩
    exact ⟨hp, (h.mem_edge _ hp).2 hw⟩
  have h0I : (0 : ℝ) ∈ Ioo a b := ⟨by linarith [ha.2], by linarith [hb.1]⟩
  have hs0 : ∀ w : ℂ, ‖w‖ = 1 → P.sign (E (w, 0)) = 0 := fun w hw =>
    ((h.sign _ (hcyl w hw 0 h0I).1 hw).2).2 rfl
  have hπ := Real.pi_pos
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  -- the straight angle
  have hg0 : Circle.exp (g 0) ≠ 1 := fun h0 => by
    refine hφ.ne_one_of_filled (E (1, 0)) (connectedComponentIn_subset _ x
      (h.circle.le ⟨(1, 0), by simp, rfl⟩)) ?_
    rw [hφg 1 norm_one 0 h0I, hs0 1 norm_one, h0, Circle.coe_one]
  have hgI : ∀ s, g s ∈ Icc π (π + 2 * π * k) := fun s =>
    ⟨(hg.eq_of_le _ (min_le_right s _)).symm.trans_le (hg.monotone (min_le_left _ _)),
      (hg.monotone (le_max_left s r)).trans_eq (hg.eq_of_ge _ (le_max_right _ _))⟩
  obtain ⟨q, hq, hgq⟩ : ∃ q ∈ Ioo π (π + 2 * π * k), ∀ σ ∈ Icc (0 : ℝ) 1,
      Circle.exp ((1 - σ) * g 0 + σ * q) ≠ 1 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1
      (isOpen_ne_fun Circle.exp.continuous (continuous_const (y := (1 : Circle)))) (g 0) hg0
    have hlt : π < π + 2 * π * k := by nlinarith
    obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 ((closure_Ioo hlt.ne).ge (hgI 0)) δ hδ
    refine ⟨q, hq, fun σ hσ => hball ?_⟩
    exact (convex_ball (g 0) δ) (mem_ball_self hδ) (mem_ball'.2 hd) (sub_nonneg.2 hσ.2) hσ.1
      (by ring)
  obtain ⟨θ, hθ, hθm, hθl, hθ0, hθr, -⟩ := exists_straightAngle hq.1 hq.2
    (by simpa using exp_ne_one_of_abs_lt (s := 0) (by simpa using hπ) 0)
    (by simpa using hgq 1 (right_mem_Icc.2 zero_le_one))
    (by simpa using exp_ne_one_of_abs_lt (s := 0) (by simpa using hπ) k)
  set S : ℂ × ℝ → ℝ := P.sign ∘ E
  have hSs : ContDiffOn ℝ ∞ S E.source := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1 ((P.contMDiff_sign _).comp p
      (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))).contDiffWithinAt
  have hSc := hSs.continuousOn
  obtain ⟨c₀, hc₀, hsmall⟩ : ∃ c₀ > (0 : ℝ), ∀ w : ℂ, ‖w‖ = 1 → ∀ t, |t| ≤ c₀ →
      |S (w, t)| < r := by
    obtain ⟨u, v, -, hv, hsu, hsv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
      (isCompact_singleton (x := (0 : ℝ)))
      (hSc.abs.isOpen_inter_preimage E.open_source (isOpen_Iio (a := r)))
      (by
        rintro ⟨w, t⟩ ⟨hw, ht⟩
        obtain rfl : t = 0 := ht
        have hw' := mem_sphere_zero_iff_norm.1 hw
        exact ⟨(hcyl w hw' 0 h0I).1, by simpa [S, hs0 w hw'] using hr⟩)
    obtain ⟨d, hd, hdv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (hsv rfl))
    exact ⟨d, hd, fun w hw t ht => (huv (a := (w, t)) ⟨hsu (mem_sphere_zero_iff_norm.2 hw),
      hdv (by simpa using ht)⟩).2⟩
  refine ⟨θ, hθ, hθl, hθr, c₀, hc₀, fun c hc => ?_⟩
  have hfs : ContDiff ℝ ∞ fun t => θ (t / c) := hθ.contDiff.comp (contDiff_id.div_const c)
  have hfl : ∀ t, t ≤ -(c / 2) → θ (t / c) = π := fun t ht => by
    rw [hθ.eq_of_le _ (by rw [div_le_iff₀ hc.1]; linarith), hθl]
  have hfr : ∀ t, c / 2 ≤ t → θ (t / c) = π + 2 * π * k := fun t ht => by
    rw [hθ.eq_of_ge _ (by rw [le_div_iff₀ hc.1]; linarith), hθr]
  -- the angle of the sheet near the cylinder
  set R : ℂ × ℝ → ℂ := fun p => φ (E p) * Complex.exp (-(g (S p) : ℂ) * Complex.I)
  have hgS : ContDiffOn ℝ ∞ (fun p => g (S p)) E.source := hg.contDiff.comp_contDiffOn hSs
  have hRs : ContDiffOn ℝ ∞ R E.source := by
    refine ContDiffOn.mul (fun p hp => (contMDiffAt_iff_contDiffAt.1 ((hφ.contMDiff _).comp p
      (h.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hp)))).contDiffWithinAt) ?_
    exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn hgS).neg).mul contDiffOn_const).cexp
  set Z : Set (ℂ × ℝ) := (E.source ∩ R ⁻¹' Complex.slitPlane) ∩ univ ×ˢ Ioo a b
  have hZ : IsOpen Z := (hRs.continuousOn.isOpen_inter_preimage E.open_source
    Complex.isOpen_slitPlane).inter (isOpen_univ.prod isOpen_Ioo)
  have hZE : Z ⊆ E.source := fun p hp => hp.1.1
  set G : ℂ × ℝ → ℝ := fun p => g (S p) + (Complex.log (R p)).im
  have hGs : ContDiffOn ℝ ∞ G Z := (hgS.mono hZE).add fun p hp =>
    (Complex.imCLM.contDiff.contDiffAt.comp p
      (((Complex.contDiffAt_log hp.1.2).restrict_scalars ℝ).comp p
        (hRs.contDiffAt (E.open_source.mem_nhds hp.1.1)))).contDiffWithinAt
  have hGφ : ∀ p ∈ Z, 1 ≤ ‖p.1‖ → φ (E p) = Circle.exp (G p) := fun p hp h1 => by
    have hn : ‖R p‖ = 1 := by
      simp only [R, norm_mul, hφ.norm_eq_one _ ((h.mem_side p hp.1.1).2 h1), one_mul]
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
    have h2 := Complex.norm_mul_exp_arg_mul_I (R p)
    rw [hn, Complex.ofReal_one, one_mul] at h2
    rw [Circle.coe_exp]
    simp only [G, Complex.log_im]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, h2]
    simp only [R]
    rw [mul_comm (φ (E p)), ← mul_assoc, ← Complex.exp_add, neg_mul, add_neg_cancel,
      Complex.exp_zero, one_mul]
  have hGg : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, (w, t) ∈ Z ∧ G (w, t) = g (S (w, t)) :=
    fun w hw t ht => by
    have hR : R (w, t) = 1 := by
      simp only [R]
      rw [hφg w hw t ht, Circle.coe_exp, show P.sign (E (w, t)) = S (w, t) from rfl,
        ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
    exact ⟨⟨⟨(hcyl w hw t ht).1, show R (w, t) ∈ _ by rw [hR]; exact Complex.one_mem_slitPlane⟩,
      mem_univ _, ht⟩, by simp [G, hR]⟩
  -- the turn
  have hsub : sphere (0 : ℂ) 1 ×ˢ Icc a' b' ⊆ Z := fun p hp =>
    (hGg p.1 (mem_sphere_zero_iff_norm.1 hp.1) p.2
      ⟨ha'.1.trans_le hp.2.1, hp.2.2.trans_lt hb'.2⟩).1
  obtain ⟨κ, K, hκ, hK, hCK, hκ1, hκZ, hκI⟩ := exists_cutoff_of_isCompact
    (E := EuclideanSpace ℝ (Fin 3)) (((isCompact_sphere (0 : ℂ) 1).prod (isCompact_Icc (a := a')
      (b := b'))).image_of_continuousOn (E.continuousOn.mono (hsub.trans hZE)))
    (E.isOpen_image_of_subset_source hZ hZE) (image_mono hsub)
  set H : ℝ × N → ℝ := fun v => v.1 * (θ ((E.symm v.2).2 / c) - G (E.symm v.2)) +
    v.1 * (1 - v.1) * (E.symm v.2).2
  set D : ℝ × N → ℝ := fun v => κ v.2 * H v
  have hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D := by
    refine contMDiff_of_tsupport fun v hv => ?_
    have hvκ : v.2 ∈ tsupport κ := closure_minimal
      (t := Prod.snd ⁻¹' tsupport κ) (fun u hu => subset_tsupport κ (left_ne_zero_of_mul hu))
      ((isClosed_tsupport κ).preimage continuous_snd) hv
    obtain ⟨p, hp, hpv⟩ := hκZ hvκ
    have hsym : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℝ) ∞ (fun v : ℝ × N => E.symm v.2) v :=
      (h.contMDiffOn_symm.contMDiffAt (E.open_target.mem_nhds
        (hpv ▸ E.map_source (hZE hp)))).comp v contMDiffAt_snd
    have hpe : E.symm v.2 = p := by rw [← hpv, E.left_inv (hZE hp)]
    have ht : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ × N => (E.symm v.2).2) v :=
      contDiff_snd.contMDiff.contMDiffAt.comp v hsym
    have hG : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ × N => G (E.symm v.2)) v :=
      (hGs.contDiffAt (hZ.mem_nhds (hpe ▸ hp))).contMDiffAt.comp v hsym
    have hκ' : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun v : ℝ × N => κ v.2) v :=
      (hκ v.2).comp v contMDiffAt_snd
    exact hκ'.mul ((contMDiffAt_fst.mul ((hfs.contMDiff.contMDiffAt.comp v ht).sub hG)).add
      ((contMDiffAt_fst.mul (contMDiffAt_const.sub contMDiffAt_fst)).mul ht))
  have hDφ : ∀ v, ∀ p ∈ Z, 1 ≤ ‖p.1‖ → φ (E p) * (Circle.exp (D (v, E p)) : ℂ) =
      Circle.exp ((1 - κ (E p) * v) * G p + κ (E p) * v * θ (p.2 / c) +
        κ (E p) * (v * (1 - v)) * p.2) := fun v p hp h1 => by
    rw [hGφ p hp h1, ← Circle.coe_mul, ← Circle.exp_add]
    simp only [D, H, E.left_inv (hZE hp)]
    ring_nf
  -- where the sheet does not climb no stage has a level
  have hoff : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, r ≤ |S (w, t)| → g (S (w, t)) = θ (t / c) ∧
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
        Circle.exp (g (S (w, t)) + l * (v * (1 - v)) * t) ≠ 1 := by
    intro w hw t ht hge
    have hlt : c / 2 ≤ |t| := not_lt.1 fun hlt =>
      (hsmall w hw t (hlt.le.trans (by linarith [hc.1, hc.2]))).not_ge hge
    have hsgn := h.sign _ (hcyl w hw t ht).1 hw
    have hsm : ∀ v ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1, |l * (v * (1 - v)) * t| < π := by
      intro v hv l hl
      have h0 : 0 ≤ v * (1 - v) := mul_nonneg hv.1 (sub_nonneg.2 hv.2)
      have h1 : l * (v * (1 - v)) ≤ 1 := mul_le_one₀ hl.2 h0 (by nlinarith [sq_nonneg v])
      have h2 : |t| < 2 := abs_lt.2 ⟨by linarith [ha.1, ht.1], by linarith [hb.2, ht.2]⟩
      rw [abs_mul, abs_of_nonneg (mul_nonneg hl.1 h0)]
      nlinarith [Real.pi_gt_three, abs_nonneg t, mul_nonneg hl.1 h0]
    rcases le_abs.1 hge with hge | hge
    · have ht0 : 0 < t := hsgn.1.1 (hr.trans_le hge)
      rw [hg.eq_of_ge _ hge, hfr t (by rwa [abs_of_pos ht0] at hlt)]
      exact ⟨rfl, fun v hv l hl => exp_ne_one_of_abs_lt (hsm v hv l hl) k⟩
    · have ht0 : t < 0 := by
        by_contra! h0
        rcases h0.eq_or_lt with rfl | h0
        · exact hr.not_ge (by simpa [S, hs0 w hw] using hge)
        · exact (hsgn.1.2 h0).not_ge (show S (w, t) ≤ 0 by linarith)
      rw [hg.eq_of_le _ (by linarith), hfl t (by rw [abs_of_neg ht0] at hlt; linarith)]
      exact ⟨rfl, fun v hv l hl => by simpa using exp_ne_one_of_abs_lt (hsm v hv l hl) 0⟩
  -- in the climb the level rises along the lines of the cylinder
  have hin : ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b, |S (w, t)| < r → |t| < η ∧ E (w, t) ∈ K :=
    fun w hw t ht hlt => by
    have h1 : |t| < η := not_le.1 fun h' => (hfar w hw t ht h').not_gt hlt
    have h2 := abs_lt.1 (h1.trans_le hη.2)
    exact ⟨h1, hCK ⟨(w, t), ⟨mem_sphere_zero_iff_norm.2 hw, by linarith [ha'.2],
      by linarith [hb'.1]⟩, rfl⟩⟩
  have hφv : ∀ v, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y * (Circle.exp (D (v, y)) : ℂ)).im :=
    fun v => by
    have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.1 * Complex.exp (q.2 * Complex.I)).im :=
      Complex.imCLM.contDiff.comp (contDiff_fst.mul
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp)
    refine (hF.contMDiff.comp (hφ.contMDiff.prodMk_space (show ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞
      fun y => D (v, y) from hD.comp (contMDiff_const.prodMk contMDiff_id)))).congr fun y => ?_
    simp [Circle.coe_exp]
  have hrise : ∀ v ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, ‖w‖ = 1 → ∀ t ∈ Ioo a b,
      φ (E (w, t)) * (Circle.exp (D (v, E (w, t))) : ℂ) = 1 →
      t ≠ 0 ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (D (v, y)) : ℂ)).im)) (E (w, t))) := by
    intro v hv w hw t ht h1
    rw [hDφ v _ (hGg w hw t ht).1 hw.ge, (hGg w hw t ht).2, Circle.coe_eq_one] at h1
    have hlt : |S (w, t)| < r := not_le.1 fun hge => by
      obtain ⟨h2, h3⟩ := hoff w hw t ht hge
      refine h3 v hv _ (hκI (E (w, t))) ?_
      rw [← h1, h2]
      congr 1
      ring
    obtain ⟨htη, htK⟩ := hin w hw t ht hlt
    rw [hκ1 _ htK, one_mul, one_mul] at h1
    refine ⟨?_, ?_⟩
    · rintro rfl
      refine hgq v hv ?_
      simpa [S, hs0 w hw, hθ0] using h1
    have hSt : HasDerivAt (fun s => S (w, s)) (fderiv ℝ S (w, t) (0, 1)) t :=
      ((hSs.contDiffAt (E.open_source.mem_nhds (hcyl w hw t ht).1)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t w).prodMk (hasDerivAt_id' t))
    have hgt := ((hg.contDiff.differentiable (by simp)) (S (w, t))).hasDerivAt.comp t hSt
    have hft := ((hθ.contDiff.differentiable (by simp)) (t / c)).hasDerivAt.comp t
      ((hasDerivAt_id' t).div_const c)
    have hSp : 0 < fderiv ℝ S (w, t) (0, 1) :=
      hS w (mem_sphere_zero_iff_norm.2 hw) t (abs_le.1 htη.le)
    have hg' : 0 ≤ deriv g (S (w, t)) := hg.monotone.deriv_nonneg
    have hθ' : 0 ≤ deriv θ (t / c) := hθm.deriv_nonneg
    have hA := (((hgt.const_mul (1 - v)).add (hft.const_mul v)).add
      ((hasDerivAt_id' t).const_mul (v * (1 - v)))).sin
    have hcos : Real.cos ((1 - v) * g (S (w, t)) + v * θ (t / c) + v * (1 - v) * t) = 1 := by
      have := congrArg (fun z : Circle => (z : ℂ).re) h1
      simpa only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Circle.coe_one,
        Complex.one_re] using this
    refine surjective_of_line h hw (htη.trans_le (by linarith [hη.2])) (hφv v) hA ?_ ?_
    · have hc' : ContinuousAt (fun s : ℝ => E (w, s)) t :=
        (E.continuousAt (hcyl w hw t ht).1).comp (by fun_prop)
      filter_upwards [hc'.preimage_mem_nhds (hK.mem_nhds htK), Ioo_mem_nhds ht.1 ht.2] with s hs hs'
      rw [hDφ v _ (hGg w hw s hs').1 hw.ge, (hGg w hw s hs').2, hκ1 _ hs, one_mul, one_mul,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rfl
    · refine mul_ne_zero (hcos.trans_ne one_ne_zero) (ne_of_gt ?_)
      rcases hv.1.eq_or_lt with rfl | h0
      · simp only [sub_zero, one_mul, zero_mul, add_zero] at h1 ⊢
        exact mul_pos (hg.deriv_pos _ h1) hSp
      rcases hv.2.eq_or_lt with rfl | h2
      · simp only [sub_self, zero_mul, zero_add, one_mul, add_zero, mul_zero] at h1 ⊢
        refine mul_pos (hθ.deriv_pos _ (abs_lt.1 (hθ.abs_lt_of_exp_eq_one h1))) (by
          simpa using hc.1)
      · have e1 := mul_nonneg (sub_nonneg.2 hv.2) (mul_nonneg hg' hSp.le)
        have e2 := mul_nonneg hv.1 (mul_nonneg hθ' (one_div_pos.2 hc.1).le)
        have e3 := mul_pos h0 (sub_pos.2 h2)
        linarith
  have hedge : ∀ y ∈ P.edge, y ∈ tsupport κ → ∃ w t, ‖w‖ = 1 ∧ t ∈ Ioo a b ∧ E (w, t) = y := by
    intro y hy hyκ
    obtain ⟨⟨w, t⟩, hp, rfl⟩ := hκZ hyκ
    exact ⟨w, t, (h.mem_edge _ (hZE hp)).1 hy, hp.2.2, rfl⟩
  have hout : ∀ y ∉ tsupport κ, ∀ v, (fun z => φ z * (Circle.exp (D (v, z)) : ℂ)) =ᶠ[𝓝 y] φ :=
    fun y hy v => by
    filter_upwards [(isClosed_tsupport κ).isOpen_compl.mem_nhds hy] with z hz
    simp [D, image_eq_zero_of_notMem_tsupport hz]
  have hD0 : ∀ y, D (0, y) = 0 := fun y => by simp [D, H]
  obtain ⟨Φ, hΦ, rfl, hΦe, ⟨U, hU, hEU, hΦU⟩, -⟩ := hφ.exists_turned hD hD0 (fun v hv y hy h1 => by
    by_cases hyκ : y ∈ tsupport κ
    · obtain ⟨w, t, hw, ht, rfl⟩ := hedge y hy hyκ
      obtain ⟨ht0, hs⟩ := hrise v hv w hw t ht h1
      exact ⟨hs, fun h0 => absurd ((h.sign _ (hcyl w hw t ht).1 hw).2.1 h0) ht0⟩
    · have hev := hout y hyκ v
      have h1' : φ y = 1 := hev.self_of_nhds.symm.trans h1
      have him : (fun z => (φ z * (Circle.exp (D (v, z)) : ℂ)).im) =ᶠ[𝓝 y] fun z => (φ z).im :=
        hev.fun_comp Complex.im
      refine ⟨?_, fun hs => ?_⟩
      · rw [(EventuallyEq.rfl.prodMk him : (fun z => (P.height z,
          (φ z * (Circle.exp (D (v, z)) : ℂ)).im)) =ᶠ[𝓝 y] _).mfderiv_eq]
        exact hφ.transverse y hy h1'
      · rw [(EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk him) : (fun z => (P.height z,
          P.sign z, (φ z * (Circle.exp (D (v, z)) : ℂ)).im)) =ᶠ[𝓝 y] _).mfderiv_eq]
        exact hφ.transverse_sutures y hy hs h1')
    (fun v hv y hy h1 => by
      obtain ⟨w, hw, rfl⟩ := hx y hy
      exact (hrise v hv w hw 0 h0I h1).1 rfl) isOpen_univ (subset_univ _)
  obtain ⟨F, hF, hΦF, hFe⟩ := exists_angle_of_isSheetPath hΦ hD.continuous hD0 hΦe
  -- the collar on which the last stage is the straight angle
  obtain ⟨u, v, hu, -, hsu, htv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_Icc (a := a') (b := b')) ((E.continuousOn.mono hZE).isOpen_inter_preimage hZ
      (hU.inter hK)) fun p hp => ⟨hsub hp, hEU ((h.mem_edge _ (hZE (hsub hp))).2
        (mem_sphere_zero_iff_norm.1 hp.1)), hCK (mem_image_of_mem E hp)⟩
  obtain ⟨ρ, ⟨hρ, hρ1⟩, hρu⟩ := exists_norm_sq_margin hu hsu
  refine ⟨Φ 1, F, ρ / 3, by linarith, .of_path (.refl P) hΦ hF fun y hy => ?_, ?_, hF, hΦF,
    fun y hy hFy => ?_, fun y hy hyE => ?_, fun p hp h1 h2 h3 => ?_⟩
  · rw [hΦF y hy, Circle.coe_exp]
  · have h1 := Piece.IsMovedSheet.of_path (.refl P) hΦ.reverse hF.neg fun y hy => by
      simp [hΦF y hy, Circle.coe_exp, mul_assoc, ← Complex.exp_add]
    simpa using h1
  · rw [hFe y hy] at hFy
    obtain ⟨w, t, hw, ht, rfl⟩ := hedge y hy (subset_tsupport κ (left_ne_zero_of_mul hFy))
    have hlt : |S (w, t)| < r := not_le.1 fun hge => hFy (by
      simp [D, H, E.left_inv (hcyl w hw t ht).1, (hGg w hw t ht).2, (hoff w hw t ht hge).1])
    exact ⟨w, t, hw, (hin w hw t ht hlt).1, hlt, rfl⟩
  · have hyκ : y ∉ tsupport κ := fun hyκ => hyE (by
      obtain ⟨w, t, hw, ht, rfl⟩ := hedge y hy hyκ
      exact ⟨(w, t), ⟨mem_sphere_zero_iff_norm.2 hw, ht⟩, rfl⟩)
    filter_upwards [hout y hyκ 1, hU.mem_nhds (hEU hy)] with z hz hzU
    rw [hΦU z hzU, hz]
  · have hz : |‖p.1‖ ^ 2 - 1| ≤ ρ := by
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith
    obtain ⟨hpZ, hpU, hpK⟩ := huv ⟨hρu _ hz, htv h3⟩
    rw [hΦU _ hpU, hDφ 1 p hpZ h1, hκ1 _ hpK]
    simp

end FurtherTheorems.ZeroSurgery

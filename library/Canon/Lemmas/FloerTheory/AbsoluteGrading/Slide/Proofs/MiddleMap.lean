/-
A map of the plane that exchanges two crossing round circles and fixes a disc.
-/
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FloerAnalysis.HS.PantsRegions
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms

/-!
# The map in the middle of a slide

Two round circles with real centres whose diameters `[a, b]`, `[c, d]` interlace are exchanged by
a real inversion `z ↦ p + κ / (z - p)`, whose pole `p` lies on the first inside the second.  The
crescent inside the second and outside the first is kept, so motions supported there change the
inversion to a map which is the identity on any given disc of the crescent with real centre.

## Main definitions

* `FloerTheory.AbsoluteGrading.flipPole`, `flipScale`, `flipMap`: the inversion.

## Main results

* `FloerTheory.AbsoluteGrading.roundForm_flipMap`: what it does to round circles.
* `FloerTheory.AbsoluteGrading.exists_middleMap`: the map.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace FloerTheory.AbsoluteGrading

open FloerAnalysis.HS (roundForm roundForm_eq roundForm_inversion)

/-- The pole of the inversion that exchanges the circles with diameters `[a, b]` and `[c, d]`. -/
def flipPole (a c b d : ℝ) : ℝ :=
  (b * d - a * c) / (b + d - a - c)

/-- The scale of that inversion. -/
def flipScale (a c b d : ℝ) : ℝ :=
  (a - flipPole a c b d) * (c - flipPole a c b d)

/-- The inversion. -/
def flipMap (a c b d : ℝ) (z : ℂ) : ℂ :=
  (flipPole a c b d : ℂ) + (flipScale a c b d : ℂ) / (z - flipPole a c b d)

/-- Its value on the axis. -/
def flipReal (a c b d x : ℝ) : ℝ :=
  flipPole a c b d + flipScale a c b d / (x - flipPole a c b d)

variable {a c b d : ℝ}

/-- Where the pole lies, and the scale. -/
theorem flipPole_spec (hac : a < c) (hcb : c < b) (hbd : b < d) :
    c < flipPole a c b d ∧ flipPole a c b d < b ∧ 0 < flipScale a c b d ∧
      (b - flipPole a c b d) * (d - flipPole a c b d) = flipScale a c b d := by
  have hγ : 0 < b + d - a - c := by linarith
  have e1 : flipPole a c b d - c = (b - c) * (d - c) / (b + d - a - c) := by
    rw [flipPole]; field_simp; ring
  have e2 : b - flipPole a c b d = (b - a) * (b - c) / (b + d - a - c) := by
    rw [flipPole]; field_simp; ring
  have h1 : 0 < flipPole a c b d - c :=
    e1 ▸ div_pos (mul_pos (by linarith) (sub_pos.2 (hcb.trans_le hbd.le))) hγ
  have h2 : 0 < b - flipPole a c b d :=
    e2 ▸ div_pos (mul_pos (sub_pos.2 (hac.trans_le hcb.le)) (sub_pos.2 hcb)) hγ
  refine ⟨sub_pos.1 h1, by linarith, mul_pos_of_neg_of_neg (by linarith) (sub_neg.2 (sub_pos.1 h1)),
      ?_⟩
  rw [flipScale, flipPole]
  field_simp
  ring

/-- The ends of the two diameters are exchanged. -/
theorem flipReal_ends (hac : a < c) (hcb : c < b) (hbd : b < d) :
    flipReal a c b d a = c ∧ flipReal a c b d c = a ∧
      flipReal a c b d b = d ∧ flipReal a c b d d = b := by
  obtain ⟨h1, h2, -, h3⟩ := flipPole_spec hac hcb hbd
  have ha : a - flipPole a c b d ≠ 0 := (sub_neg.2 (hac.trans_le h1.le)).ne
  have hc : c - flipPole a c b d ≠ 0 := (sub_neg.2 h1).ne
  have hb : b - flipPole a c b d ≠ 0 := (sub_pos.2 h2).ne'
  have hd : d - flipPole a c b d ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [flipReal]
  · rw [flipScale, mul_div_cancel_left₀ _ ha]; exact add_sub_cancel _ _
  · rw [flipScale, mul_div_cancel_right₀ _ hc]; exact add_sub_cancel _ _
  · rw [← h3, mul_div_cancel_left₀ _ hb]; ring
  · rw [← h3, mul_div_cancel_right₀ _ hd]; exact add_sub_cancel _ _

/-- **The inversion and round circles.** -/
theorem roundForm_flipMap {x y : ℝ} (hx : x ≠ flipPole a c b d) (hy : y ≠ flipPole a c b d)
    {z : ℂ} (hz : z ≠ flipPole a c b d) :
    roundForm x y (flipMap a c b d z) * Complex.normSq (z - flipPole a c b d) =
      (x - flipPole a c b d) * (y - flipPole a c b d) *
        roundForm (flipReal a c b d x) (flipReal a c b d y) z := by
  rw [flipMap, roundForm_inversion _ _ _ _ hx hy (sub_ne_zero.2 hz)]
  congr 1
  simp only [roundForm_eq, flipReal, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, sub_zero]
  ring

/-- The inversion keeps the plane without its pole and is its own inverse there. -/
theorem flipMap_spec (hκ : flipScale a c b d ≠ 0) {z : ℂ} (hz : z ≠ flipPole a c b d) :
    flipMap a c b d z ≠ flipPole a c b d ∧ flipMap a c b d (flipMap a c b d z) = z ∧
      ContDiffAt ℝ ∞ (flipMap a c b d) z ∧ 0 < (fderiv ℝ (flipMap a c b d) z).det := by
  have hz' := sub_ne_zero.2 hz
  have hκ' : (flipScale a c b d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ
  have hd : HasDerivAt (flipMap a c b d)
      (-(flipScale a c b d : ℂ) / (z - flipPole a c b d) ^ 2) z := by
    refine ((((hasDerivAt_id z).sub_const (flipPole a c b d : ℂ)).inv hz').const_mul
      (flipScale a c b d : ℂ) |>.const_add (flipPole a c b d : ℂ)).congr_deriv ?_
      |>.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    · simp only [id_eq]; ring
    · simp [flipMap, div_eq_mul_inv]
  refine ⟨fun h => div_ne_zero hκ' hz' (by simpa [flipMap] using h), ?_, ?_, ?_⟩
  · simp only [flipMap, add_sub_cancel_left]
    field_simp
    ring
  · exact (contDiffAt_const.add (contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) hz') :
      ContDiffAt ℂ ∞ (fun u => (flipPole a c b d : ℂ) + flipScale a c b d / (u - flipPole a c b d))
        z).restrict_scalars ℝ
  · rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv,
      FloerAnalysis.HS.det_of_forall_eq_mul (c := -(flipScale a c b d : ℂ) /
        (z - flipPole a c b d) ^ 2) fun v => by simp]
    exact Complex.normSq_pos.2 (div_ne_zero (neg_ne_zero.2 hκ') (pow_ne_zero _ hz'))

/-- The crescent inside the second circle and outside the first. -/
def crescent (a c b d : ℝ) : Set ℂ :=
  {z | roundForm c d z < 0 ∧ 0 < roundForm a b z}

/-- The inversion keeps the crescent, and the pole is not in it. -/
theorem flipMap_mem_crescent (hac : a < c) (hcb : c < b) (hbd : b < d) {z : ℂ}
    (hz : z ∈ crescent a c b d) :
    z ≠ flipPole a c b d ∧ flipMap a c b d z ∈ crescent a c b d := by
  obtain ⟨h1, h2, -⟩ := flipPole_spec hac hcb hbd
  obtain ⟨ea, ec, eb, ed⟩ := flipReal_ends hac hcb hbd
  have hne : z ≠ flipPole a c b d := fun h => by
    have hz2 := hz.2
    rw [h, roundForm_eq] at hz2
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hz2
    nlinarith
  have hn : 0 < Complex.normSq (z - flipPole a c b d) := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  have e1 := roundForm_flipMap (a := a) (c := c) (b := b) (d := d) (x := c) (y := d)
    h1.ne ((h2.le.trans_lt hbd).ne') hne
  have e2 := roundForm_flipMap (a := a) (c := c) (b := b) (d := d) (x := a) (y := b)
    ((hac.trans_le h1.le).ne) h2.ne' hne
  rw [ec, ed] at e1
  rw [ea, eb] at e2
  refine ⟨hne, neg_of_mul_neg_left (e1.trans_lt ?_) hn.le, pos_of_mul_pos_left ?_ hn.le⟩
  · exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hz.2
  · rw [e2]
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith) (sub_pos.2 h2)) hz.1

/-- A family supported in a disc shrinks a smaller one. -/
theorem exists_supportedFamily_shrink {m : ℂ} {R₁ R₂ ε : ℝ} (hR₁ : R₁ < R₂) (hR₂ : 0 < R₂)
    (hε : 0 < ε) :
    ∃ Θ, Manifold.IsSupportedFamily (ball m R₂) Θ ∧ MapsTo (Θ 1) (closedBall m R₁) (ball m ε) := by
  set φ := OpenPartialHomeomorph.univBall m R₂
  have hφ : ContDiff ℝ ∞ φ := OpenPartialHomeomorph.contDiff_univBall
  have hsrc : φ.source = univ := OpenPartialHomeomorph.univBall_source m R₂
  have htgt : φ.target = ball m R₂ := OpenPartialHomeomorph.univBall_target m hR₂
  have hl : ∀ u, φ.symm (φ u) = u := fun u => φ.left_inv (hsrc ▸ mem_univ u)
  have hsd : ∀ y ∈ ball m R₂, ContDiffAt ℝ ∞ φ.symm y := fun y hy =>
    OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt (isOpen_ball.mem_nhds hy)
  obtain ⟨M, hM0, hM⟩ :=
    (((isCompact_closedBall m R₁).image_of_continuousOn fun y hy =>
        (hsd y (closedBall_subset_ball hR₁ hy)).continuousAt.continuousWithinAt).isBounded
      ).subset_closedBall_lt 0 0
  obtain ⟨ε', hε', hε'φ⟩ : ∃ ε' > 0, ∀ u, ‖u‖ < ε' → φ u ∈ ball m ε := by
    have h : φ ⁻¹' ball m ε ∈ 𝓝 (0 : ℂ) := hφ.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (by simpa [φ, OpenPartialHomeomorph.univBall_apply_zero] using hε))
    obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨e, he, fun u hu => hb (mem_ball_zero_iff.2 hu)⟩
  set s : ℝ := ε' / (2 * M) with hs
  have hs0 : 0 < s := div_pos hε' (by linarith)
  have hsmul : ∀ {t : ℝ}, t ≠ 0 → ∀ u, Bijective (fderiv ℝ (fun u : ℂ => t • u) u) :=
    fun ht u => by
      rename_i t
      rw [show (fun u : ℂ => t • u) = ⇑(t • ContinuousLinearMap.id ℝ ℂ) from rfl,
        ContinuousLinearMap.fderiv]
      exact (LinearEquiv.smulOfNeZero ℝ ℂ t ht).bijective
  obtain ⟨Λ, hΛ, hΛe⟩ := Manifold.exists_supportedFamily_eqOn_ball
    (ψ := fun u : ℂ => s • u) isOpen_ball (closedBall_subset_ball one_lt_two)
    (contDiff_id.const_smul s).contDiffOn (smul_right_injective ℂ hs0.ne').injOn
    (fun u _ => hsmul hs0.ne' u) (by
      rw [show (fun u : ℂ => s • u) = ⇑(s • ContinuousLinearMap.id ℝ ℂ) from rfl,
        ContinuousLinearMap.fderiv]
      show 0 < LinearMap.det (s • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity)
  have hder : ∀ u, Bijective (fderiv ℝ (fun u : ℂ => φ (M • u)) u) := fun u => by
    have hd1 : DifferentiableAt ℝ φ (M • u) := hφ.differentiable (by simp) _
    rw [show (fun u : ℂ => φ (M • u)) = φ ∘ (fun u : ℂ => M • u) from rfl,
      fderiv_comp u hd1 (differentiableAt_id.const_smul M)]
    refine (?_ : Bijective (fderiv ℝ φ (M • u))).comp (hsmul hM0.ne' u)
    have hmem : φ (M • u) ∈ ball m R₂ := htgt ▸ φ.map_source (hsrc ▸ mem_univ _)
    have h1 : (fderiv ℝ φ.symm (φ (M • u))).comp (fderiv ℝ φ (M • u)) =
        ContinuousLinearMap.id ℝ ℂ := by
      rw [← fderiv_comp _ ((hsd _ hmem).differentiableAt (by simp)) hd1,
        show φ.symm ∘ φ = id from funext hl, fderiv_id]
    have hinj : Injective (fderiv ℝ φ (M • u)) :=
      (LeftInverse.injective fun v => congrArg (· v) h1)
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ φ (M • u)).toLinearMap)).1 hinj⟩
  obtain ⟨Θ, hΘ, hΘe⟩ := hΛ.exists_conj isOpen_univ
    (φ := fun u : ℂ => φ (M • u)) (hφ.comp (contDiff_id.const_smul M)).contDiffOn
    (fun u _ v _ h => smul_right_injective ℂ hM0.ne' (show M • u = M • v by
      rw [← hl (M • u), show φ (M • u) = φ (M • v) from h, hl]))
    fun u _ => hder u
  refine ⟨Θ, hΘ.mono ?_, fun y hy => ?_⟩
  · rintro _ ⟨u, -, rfl⟩
    exact htgt ▸ φ.map_source (hsrc ▸ mem_univ _)
  · set v : ℂ := φ.symm y
    have hv : ‖v‖ ≤ M := mem_closedBall_zero_iff.1 (hM (mem_image_of_mem _ hy))
    have hy' : φ (M • (M⁻¹ • v)) = y := by
      rw [smul_smul, mul_inv_cancel₀ hM0.ne', one_smul]
      exact φ.right_inv (htgt ▸ closedBall_subset_ball hR₁ hy)
    rw [← hy', hΘe 1 _ (mem_univ _), hΛe.self_of_nhdsSet _ (mem_closedBall_zero_iff.2 ?_)]
    · refine hε'φ _ ?_
      rw [smul_comm, smul_smul M, mul_inv_cancel₀ hM0.ne', one_smul, norm_smul,
        Real.norm_of_nonneg hs0.le]
      calc s * ‖v‖ ≤ s * M := mul_le_mul_of_nonneg_left hv hs0.le
        _ < ε' := by rw [hs]; field_simp; linarith
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hM0.le]
      exact (inv_mul_le_iff₀ hM0).2 (by simpa using hv)

/-- **The middle map.**  Off the pole the circles with diameters `[a, b]` and `[c, d]` are
exchanged by a map that is the inversion outside their crescent and the identity on a given disc
with real centre in it. -/
theorem exists_middleMap (hac : a < c) (hcb : c < b) (hbd : b < d) {m R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) (hbm : b < m - R₂) (hmd : m + R₂ < d) :
    ∃ f g : ℂ → ℂ, (∀ z : ℂ, z ≠ flipPole a c b d →
        f z ≠ flipPole a c b d ∧ g z ≠ flipPole a c b d ∧ g (f z) = z ∧ f (g z) = z ∧
        ContDiffAt ℝ ∞ f z ∧ ContDiffAt ℝ ∞ g z ∧ 0 < (fderiv ℝ f z).det) ∧
      (∀ z ∈ crescent a c b d, f z ∈ crescent a c b d ∧ g z ∈ crescent a c b d) ∧
      (∀ z, z ∉ crescent a c b d → z ≠ flipPole a c b d →
        f z = flipMap a c b d z ∧ g z = flipMap a c b d z) ∧
      ∀ z : ℂ, ‖z - m‖ ≤ R₁ → f z = z ∧ g z = z := by
  obtain ⟨hp1, hp2, hκ, -⟩ := flipPole_spec hac hcb hbd
  set μ := flipMap a c b d with hμ
  set p : ℂ := ((flipPole a c b d : ℝ) : ℂ)
  set O := crescent a c b d with hO
  have hcont : ∀ x y, Continuous (roundForm x y) := fun x y => by unfold roundForm; fun_prop
  have hOo : IsOpen O :=
    (isOpen_lt (hcont _ _) continuous_const).inter (isOpen_lt continuous_const (hcont _ _))
  have hball : closedBall (m : ℂ) R₂ ⊆ O := fun z hz => by
    rw [mem_closedBall_iff_norm] at hz
    have h1 : (z.re - m) * (z.re - m) + z.im * z.im ≤ R₂ * R₂ := by
      have := mul_self_le_mul_self (norm_nonneg _) hz
      rw [Complex.norm_mul_self_eq_normSq, Complex.normSq_apply] at this
      simpa using this
    have h2 : -R₂ ≤ z.re - m ∧ z.re - m ≤ R₂ := by
      constructor <;> nlinarith [mul_self_nonneg z.im]
    refine ⟨?_, ?_⟩ <;> rw [roundForm_eq]
    · nlinarith
    · nlinarith [mul_self_nonneg z.im, mul_pos (show 0 < z.re - a by linarith)
        (show 0 < z.re - b by linarith)]
  have hm : (m : ℂ) ∈ O := hball (mem_closedBall_self (hR₁.le.trans hR₁₂.le))
  have hOc : IsPreconnected O := by
    have h := (FloerAnalysis.HS.euler_crescent (a := c) (b := d) (p := a) (q := b)
      (c := (a + c) / 2) (x₀ := m) (mul_pos (sub_pos.2 (add_div_two_lt_right.2 hac)) (by linarith))
      (mul_neg_of_neg_of_pos (sub_neg.2 (left_lt_add_div_two.2 hac)) (by linarith)) hm).1
    exact h
  have hpO : p ∉ O := fun h => (flipMap_mem_crescent hac hcb hbd h).1 rfl
  have hmp : ∀ z ∈ O, z ≠ p := fun z hz h => hpO (h ▸ hz)
  -- straighten the image of the centre
  have hnear : ∀ᶠ v in 𝓝 (0 : ℂ), (m : ℂ) + v ≠ p :=
    (continuous_const.add continuous_id).continuousAt.eventually_ne (by simpa using hmp _ hm)
  obtain ⟨T, hT, hTe⟩ := FloerAnalysis.MOV.exists_supportedFamily_translationGerm hOo hOc
    (ψ := fun v => μ ((m : ℂ) + v))
    (hnear.mono fun v hv => (flipMap_spec hκ.ne' hv).2.2.1.comp v
      (contDiffAt_const.add contDiffAt_id)) (by
      rw [fderiv_comp_add_left, add_zero]
      exact (flipMap_spec hκ.ne' (hmp _ hm)).2.2.2)
    (by simpa using (flipMap_mem_crescent hac hcb hbd hm).2) (a := (m : ℂ)) hm
  obtain ⟨ε, hε, hTball⟩ := Metric.eventually_nhds_iff_ball.1 hTe
  obtain ⟨H, hH, hHb⟩ := exists_supportedFamily_shrink (m := (m : ℂ)) hR₁₂ (hR₁.trans hR₁₂) hε
  have hH' := hH.mono (ball_subset_closedBall.trans hball)
  obtain ⟨H', hHi, hHinv⟩ := hH'.exists_inverse
  obtain ⟨T', hTi, hTinv⟩ := hT.exists_inverse
  have keep : ∀ {Θ : ℝ → ℂ → ℂ}, Manifold.IsSupportedFamily O Θ → ∀ z : ℂ, z ≠ p → Θ 1 z ≠ p :=
    fun hΘ z hz h => hz ((hΘ.bijective 1).1 (h.trans (hΘ.eq_of_notMem 1 hpO).symm))
  have hμp : ∀ z : ℂ, z ≠ p → μ z ≠ p := fun z hz => (flipMap_spec hκ.ne' hz).1
  have hμμ : ∀ z : ℂ, z ≠ p → μ (μ z) = z := fun z hz => (flipMap_spec hκ.ne' hz).2.1
  have hfirst : ∀ z : ℂ, ‖z - m‖ ≤ R₁ →
      H' 1 (T 1 (μ (H 1 z))) = z ∧ H' 1 (μ (T' 1 (H 1 z))) = z := fun z hz => by
    have hw : H 1 z - m ∈ ball (0 : ℂ) ε :=
      mem_ball_zero_iff.2 (mem_ball_iff_norm.1 (hHb (mem_closedBall_iff_norm.2 hz)))
    have he := hTball _ hw
    rw [add_sub_cancel] at he
    have hwp : H 1 z ≠ p := keep hH' z (hmp _ (hball
      (closedBall_subset_closedBall hR₁₂.le (mem_closedBall_iff_norm.2 hz))))
    refine ⟨by rw [he, (hHinv 1 z).1], ?_⟩
    have h2 : T' 1 (H 1 z) = μ (H 1 z) := by rw [← (hTinv 1 (μ (H 1 z))).1, he]
    rw [h2, hμμ _ hwp, (hHinv 1 z).1]
  refine ⟨fun z => H' 1 (T 1 (μ (H 1 z))), fun z => H' 1 (μ (T' 1 (H 1 z))), fun z hz => ?_,
    fun z hz => ?_, fun z hz hzp => ?_, hfirst⟩
  · have h1 := keep hH' z hz
    have h2 := hμp _ h1
    have h3 := keep hTi _ h1
    have h4 := keep hT _ h2
    refine ⟨keep hHi _ h4, keep hHi _ (hμp _ h3), ?_, ?_, ?_, ?_, ?_⟩
    · beta_reduce
      rw [(hHinv 1 _).2, (hTinv 1 _).1, hμμ _ h1, (hHinv 1 _).1]
    · beta_reduce
      rw [(hHinv 1 _).2, hμμ _ h3, (hTinv 1 _).2, (hHinv 1 _).1]
    · show ContDiffAt ℝ ∞ (H' 1 ∘ (T 1 ∘ (μ ∘ H 1))) z
      exact (hHi.contDiff 1).contDiffAt.comp z ((hT.contDiff 1).contDiffAt.comp z
        ((flipMap_spec hκ.ne' h1).2.2.1.comp z (hH'.contDiff 1).contDiffAt))
    · show ContDiffAt ℝ ∞ (H' 1 ∘ (μ ∘ (T' 1 ∘ H 1))) z
      exact (hHi.contDiff 1).contDiffAt.comp z ((flipMap_spec hκ.ne' h3).2.2.1.comp z
        ((hTi.contDiff 1).contDiffAt.comp z (hH'.contDiff 1).contDiffAt))
    · have d1 := (hH'.contDiff 1).differentiable (by simp) z
      have d2 := (flipMap_spec hκ.ne' h1).2.2.1.differentiableAt (by simp)
      have d3 := (hT.contDiff 1).differentiable (by simp) (μ (H 1 z))
      have d4 := (hHi.contDiff 1).differentiable (by simp) (T 1 (μ (H 1 z)))
      rw [show (fun z => H' 1 (T 1 (μ (H 1 z)))) = H' 1 ∘ (T 1 ∘ (μ ∘ H 1)) from rfl,
        fderiv_comp z d4 (d3.comp z (d2.comp z d1)), fderiv_comp z d3 (d2.comp z d1),
        fderiv_comp z d2 d1]
      have hcomp : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B =>
        LinearMap.det_comp _ _
      rw [hcomp, hcomp, hcomp]
      exact mul_pos (hHi.det_fderiv_pos 1 _) (mul_pos (hT.det_fderiv_pos 1 _)
        (mul_pos (flipMap_spec hκ.ne' h1).2.2.2 (hH'.det_fderiv_pos 1 z)))
  · exact ⟨(hHi.mem_iff 1 _).2 ((hT.mem_iff 1 _).2
      (flipMap_mem_crescent hac hcb hbd ((hH'.mem_iff 1 z).2 hz)).2),
      (hHi.mem_iff 1 _).2
        (flipMap_mem_crescent hac hcb hbd ((hTi.mem_iff 1 _).2 ((hH'.mem_iff 1 z).2 hz))).2⟩
  · have hμz : μ z ∉ O := fun h => hz (hμμ z hzp ▸ (flipMap_mem_crescent hac hcb hbd h).2)
    simp only [hH'.eq_of_notMem 1 hz, hTi.eq_of_notMem 1 hz]
    rw [hT.eq_of_notMem 1 hμz, hHi.eq_of_notMem 1 hμz]
    exact ⟨rfl, rfl⟩

end FloerTheory.AbsoluteGrading

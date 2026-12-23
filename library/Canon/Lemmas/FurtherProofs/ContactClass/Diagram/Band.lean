/-
A strip of a page and its half turn as one band across the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerApplications.Contact.StripEnds
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates

/-!
# Bands across the binding

A strip of the page of angle `π` that is straight in the tubes and its image under a half turn of
the pages fit together smoothly along the binding.  They form an annulus on the double of the
page, here as a band with an angle along it and a height across it.

## Main definitions

* `FurtherProofs.ContactClass.IsHalfTurn π T K`: the diffeomorphism carries the page of angle
  `π` to that of angle `0` and is the half turn in the tubes.
* `FurtherProofs.ContactClass.stripHeight`: the heights of the strip over the line.
* `FurtherProofs.ContactClass.turnBand f K`: the strip followed by its half turn.

## Main results

* `FurtherProofs.ContactClass.isImmersedAt_turnBand`: the band is smooth and immersed.
* `FurtherProofs.ContactClass.turnBand_injective`: it is embedded up to the period.
* `FurtherProofs.ContactClass.exists_isBand`: the bands on the double of the page.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The heights between `-1` and `1`, read over the line. -/
def stripHeight (v : ℝ) : ℝ :=
  2 / π * Real.arctan v

/-- The heights are those between `-1` and `1`. -/
theorem abs_stripHeight_lt (v : ℝ) : |stripHeight v| < 1 := by
  have hp := Real.pi_pos
  rw [stripHeight, abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_one hp]
  have := abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan v, Real.arctan_lt_pi_div_two v⟩
  linarith

/-- The heights increase. -/
theorem strictMono_stripHeight : StrictMono stripHeight := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)

/-- The heights are smooth. -/
theorem contDiff_stripHeight : ContDiff ℝ ∞ stripHeight :=
  contDiff_const.mul Real.contDiff_arctan

/-- The heights increase at positive speed. -/
theorem exists_hasDerivAt_stripHeight (v : ℝ) : ∃ b, 0 < b ∧ HasDerivAt stripHeight b v :=
  ⟨2 / π * (1 / (1 + v ^ 2)), by positivity, (Real.hasDerivAt_arctan v).const_mul _⟩

/-- The strip `f` over the angles with positive sine and its image under `K` over the others. -/
def turnBand {M : Type*} (f : ℝ × ℝ → M) (K : M → M) (p : ℝ × ℝ) : M :=
  if 0 ≤ Real.sin p.1 then f (Real.arccos (Real.cos p.1) / π, stripHeight p.2)
  else K (f (Real.arccos (Real.cos p.1) / π, stripHeight p.2))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The diffeomorphism `K` *turns the page of angle `π` by a half*: it carries it to the page of
angle `0` and is the half turn in the tubes. -/
structure IsHalfTurn (ρ : M → ℂ) (T : Knot.Tube L) (K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop where
  /-- The page of angle `π` goes to that of angle `0`. -/
  angle : ∀ q ∉ ⋃ i, range (L i), ρ q = -1 → ρ (K q) = 1
  /-- The complement of the binding is kept. -/
  notMem : ∀ q ∉ ⋃ i, range (L i), K q ∉ ⋃ i, range (L i)
  /-- In the tubes it is the half turn. -/
  tube : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → K (T i p) = T i (p.1, -p.2)

/-- A map that is immersed at a point stays so after an immersed change of the parameter. -/
theorem immersed_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M}
    {A : ℝ × ℝ → E} {A' : ℝ × ℝ →L[ℝ] E} {p : ℝ × ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) ∞ f (A p))
    (hf' : Injective (mfderiv 𝓘(ℝ, E) (𝓡 3) f (A p))) (hA : ContDiffAt ℝ ∞ A p)
    (hA' : HasFDerivAt A A' p) (hi : Injective A') :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (f ∘ A) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (f ∘ A) p) := by
  refine ⟨hf.comp p hA.contMDiffAt, ?_⟩
  rw [((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp p hA'.hasMFDerivAt).mfderiv]
  exact hf'.comp hi

variable {κ : Type*} {ρ : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}
  {K : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- Near an angle with sine zero the band is straight in a tube.  There the height and the angle
both grow with the coordinates of the tube, or both fall. -/
theorem exists_turnBand_eq_tube (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ)
    {θ₀ : ℝ} (h0 : Real.sin θ₀ = 0) :
    ∃ (j : Fin n) (t c k : ℝ), 0 < c * k ∧ ∀ p : ℝ × ℝ, |p.1 - θ₀| < π * δ →
      turnBand (F i) K p = T j (t + c * stripHeight p.2, ((k * (p.1 - θ₀) : ℝ) : ℂ)) := by
  have hp := Real.pi_pos
  have hδ := h.pos
  have hδ' := h.le_quarter
  have hu : ∀ v, stripHeight v ∈ Icc (-1 : ℝ) 1 := fun v => abs_le.1 (abs_stripHeight_lt v).le
  have key : ∀ (j : Fin n) (t c k : ℝ), 0 < k → k ≤ 1 →
      (∀ x ∈ Icc 0 δ, ∀ v, F i (Real.arccos (Real.cos θ₀ * Real.cos (π * x)) / π, stripHeight v) =
        T j (t + c * stripHeight v, ((-(k * x) : ℝ) : ℂ))) → ∀ p : ℝ × ℝ, |p.1 - θ₀| < π * δ →
      turnBand (F i) K p =
        T j (t + c * stripHeight p.2, ((-(Real.cos θ₀ * k / π) * (p.1 - θ₀) : ℝ) : ℂ)) := by
    intro j t c k hk hk1 hF p hpd
    obtain ⟨a, ha⟩ : ∃ a, p.1 = θ₀ + a := ⟨p.1 - θ₀, by ring⟩
    rw [ha, add_sub_cancel_left] at hpd ⊢
    have haπ : |a| < π := hpd.trans (by nlinarith)
    have hxπ : π * (|a| / π) = |a| := mul_div_cancel₀ _ hp.ne'
    have hx0 : |a| / π ∈ Icc 0 δ := ⟨by positivity, by
      rw [div_le_iff₀ hp, mul_comm]
      exact hpd.le⟩
    have e1 : Real.cos p.1 = Real.cos θ₀ * Real.cos (π * (|a| / π)) := by
      rw [hxπ, Real.cos_abs, ha, Real.cos_add, h0, zero_mul, sub_zero]
    have e2 : Real.sin p.1 = Real.cos θ₀ * Real.sin a := by
      rw [ha, Real.sin_add, h0, zero_mul, zero_add]
    have hee : Real.cos θ₀ * a = |a| ∧ 0 ≤ Real.cos θ₀ * Real.sin a ∨
        Real.cos θ₀ * a = -|a| ∧ Real.cos θ₀ * Real.sin a < 0 := by
      obtain ⟨h1, h2⟩ := abs_lt.1 haπ
      rcases lt_trichotomy a 0 with hl | rfl | hl
      · have := Real.sin_neg_of_neg_of_neg_pi_lt hl h1
        rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h | h <;> rw [h, abs_of_neg hl]
        · exact Or.inr ⟨by ring, by linarith⟩
        · exact Or.inl ⟨by ring, by linarith⟩
      · exact Or.inl ⟨by simp, by simp⟩
      · have := Real.sin_pos_of_pos_of_lt_pi hl h2
        rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h | h <;> rw [h, abs_of_pos hl]
        · exact Or.inl ⟨by ring, by linarith⟩
        · exact Or.inr ⟨by ring, by linarith⟩
    have hval : (-(Real.cos θ₀ * k / π) * a : ℝ) = -(k * (Real.cos θ₀ * a / π)) := by ring
    rw [turnBand, e1, e2, hF _ hx0, hval]
    rcases hee with ⟨ha', hs⟩ | ⟨ha', hs⟩
    · rw [if_pos hs, ha']
    · rw [if_neg hs.not_ge, ha', hK.tube]
      · congr 2
        push_cast
        ring
      · have hx1 : |a| / π ≤ 1 := hx0.2.trans (by linarith)
        have hx2 := hx0.1
        rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        nlinarith
  have hab : ∀ x ∈ Icc 0 δ, 0 ≤ π * x ∧ π * x ≤ π := fun x hx =>
    ⟨mul_nonneg hp.le hx.1, by nlinarith [hx.2]⟩
  rcases Real.sin_eq_zero_iff_cos_eq.1 h0 with h1 | h1
  · obtain ⟨j, t, c, k, hc, hk, hk1, hF⟩ := h.exists_end_zero i
    refine ⟨j, t, -c, _, ?_, key j t (-c) k hk hk1 fun x hx v => ?_⟩
    · rw [h1, one_mul, neg_mul_neg]
      positivity
    · rw [h1, one_mul, Real.arccos_cos (hab x hx).1 (hab x hx).2, mul_div_cancel_left₀ _ hp.ne',
        hF x hx _ (hu v), neg_mul, sub_eq_add_neg]
  · obtain ⟨j, t, c, k, hc, hk, hk1, hF⟩ := h.exists_end_one i
    refine ⟨j, t, c, _, ?_, key j t c k hk hk1 fun x hx v => ?_⟩
    · rw [h1, neg_one_mul, neg_div, neg_neg]
      positivity
    · rw [h1, neg_one_mul, Real.arccos_neg, Real.arccos_cos (hab x hx).1 (hab x hx).2, sub_div,
        div_self hp.ne', mul_div_cancel_left₀ _ hp.ne',
        hF (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ _ (hu v), sub_sub_cancel]

/-- **The band is smooth and immersed.** -/
theorem isImmersedAt_turnBand (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ)
    (p : ℝ × ℝ) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (turnBand (F i) K) p ∧
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (turnBand (F i) K) p) := by
  have hp := Real.pi_pos
  obtain ⟨b, hb, hbd⟩ := exists_hasDerivAt_stripHeight p.2
  have hfst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd
  by_cases h0 : Real.sin p.1 = 0
  · obtain ⟨j, t, c, k, hck, he⟩ := exists_turnBand_eq_tube h hK i h0
    have hev : turnBand (F i) K =ᶠ[𝓝 p] T j ∘ fun q : ℝ × ℝ =>
        (t + c * stripHeight q.2, ((k * (q.1 - p.1) : ℝ) : ℂ)) := by
      have hcont : Continuous fun q : ℝ × ℝ => |q.1 - p.1| := by fun_prop
      filter_upwards [hcont.tendsto p |>.eventually (Iio_mem_nhds (by
        simpa using mul_pos hp h.pos))] with q hq using he q hq
    have := immersed_comp (f := T j) (p := p)
      (A := fun q : ℝ × ℝ => (t + c * stripHeight q.2, ((k * (q.1 - p.1) : ℝ) : ℂ)))
      (A' := ((c * b) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (k • ContinuousLinearMap.fst ℝ ℝ ℝ)))
      (contMDiff_tube_self T j _) (injective_mfderiv_tube_self T j _) ?_ ?_ ?_
    · exact ⟨this.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact this.2⟩
    · exact ((contDiff_const.add (contDiff_const.mul (contDiff_stripHeight.comp
        contDiff_snd))).prodMk (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul (contDiff_fst.sub contDiff_const)))).contDiffAt
    · refine HasFDerivAt.prodMk ?_ (Complex.ofRealCLM.hasFDerivAt.comp p
        ((hfst.sub_const p.1).const_mul k))
      have := ((hbd.comp_hasFDerivAt p hsnd).const_mul c).const_add t
      rwa [smul_smul] at this
    · intro u v e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext (mul_left_cancel₀ (right_ne_zero_of_mul hck.ne')
        (Complex.ofReal_injective e2))
        (mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul hck.ne') hb.ne') e1)
  · have hcos : Real.cos p.1 ≠ 1 ∧ Real.cos p.1 ≠ -1 :=
      not_or.1 fun h => h0 (Real.sin_eq_zero_iff_cos_eq.2 h)
    obtain ⟨a, ha, had⟩ : ∃ a, a ≠ 0 ∧
        HasDerivAt (fun θ => Real.arccos (Real.cos θ) / π) a p.1 := by
      refine ⟨_, ?_, ((Real.hasDerivAt_arccos hcos.2 hcos.1).comp p.1
        (Real.hasDerivAt_cos p.1)).div_const π⟩
      have : 0 < 1 - Real.cos p.1 ^ 2 := by
        rw [← Real.sin_sq]
        positivity
      have := Real.sqrt_pos.2 this
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 (one_div_pos.2 this).ne') (neg_ne_zero.2 h0))
        hp.ne'
    set A : ℝ × ℝ → ℝ × ℝ := fun q => (Real.arccos (Real.cos q.1) / π, stripHeight q.2) with hA
    have hmem : A p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
      refine ⟨⟨div_pos (Real.arccos_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hcos.1)) hp, ?_⟩,
        abs_lt.1 (abs_stripHeight_lt _)⟩
      rw [div_lt_one hp]
      exact Real.arccos_lt_pi.2 (lt_of_le_of_ne (Real.neg_one_le_cos _) hcos.2.symm)
    have hF := immersed_comp (f := F i) (A := A) (p := p)
      (A' := (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (b • ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((h.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hmem))
      (h.mfderiv_injective i _ hmem) ?_ ?_ ?_
    · have hsin : Continuous fun q : ℝ × ℝ => Real.sin q.1 := by fun_prop
      rcases lt_or_gt_of_ne h0 with hs | hs
      · have hev : turnBand (F i) K =ᶠ[𝓝 p] K ∘ F i ∘ A := by
          filter_upwards [hsin.tendsto p |>.eventually (Iio_mem_nhds hs)] with q hq
          exact if_neg (not_le.2 hq)
        refine ⟨(K.contMDiff.contMDiffAt.comp p hF.1).congr_of_eventuallyEq hev, ?_⟩
        rw [hev.mfderiv_eq, mfderiv_comp p (K.contMDiff.mdifferentiable (by simp) _)
          (hF.1.mdifferentiableAt (by simp))]
        refine Injective.comp (g := mfderiv (𝓡 3) (𝓡 3) K ((F i ∘ A) p)) ?_ hF.2
        rw [← K.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (K.mfderivToContinuousLinearEquiv (by simp) _).injective
      · have hev : turnBand (F i) K =ᶠ[𝓝 p] F i ∘ A := by
          filter_upwards [hsin.tendsto p |>.eventually (Ioi_mem_nhds hs)] with q hq
          exact if_pos (le_of_lt hq)
        exact ⟨hF.1.congr_of_eventuallyEq hev, by rw [hev.mfderiv_eq]; exact hF.2⟩
    · exact (((Real.contDiffAt_arccos hcos.2 hcos.1).comp p
        (Real.contDiff_cos.contDiffAt.comp p contDiffAt_fst)).div_const π).prodMk
          (contDiff_stripHeight.contDiffAt.comp p contDiffAt_snd)
    · exact (had.comp_hasFDerivAt p hfst).prodMk
        (hbd.comp_hasFDerivAt p hsnd)
    · intro u v e
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext (mul_left_cancel₀ ha e1) (mul_left_cancel₀ hb.ne' e2)

/-- The point of the box read by the band. -/
theorem mem_box (p : ℝ × ℝ) : (Real.arccos (Real.cos p.1) / π, stripHeight p.2) ∈
    Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    div_le_one_of_le₀ (Real.arccos_le_pi _) Real.pi_pos.le⟩,
    abs_le.1 (abs_stripHeight_lt _).le⟩

/-- The band lies over the page of angle `π` where the sine is positive, over that of angle `0`
where it is negative, and in the binding where it is zero. -/
theorem turnBand_mem (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ) (p : ℝ × ℝ) :
    Real.sin p.1 = 0 ∧ turnBand (F i) K p ∈ ⋃ j, range (L j) ∨
      0 < Real.sin p.1 ∧ turnBand (F i) K p ∉ ⋃ j, range (L j) ∧ ρ (turnBand (F i) K p) = -1 ∨
      Real.sin p.1 < 0 ∧ turnBand (F i) K p ∉ ⋃ j, range (L j) ∧ ρ (turnBand (F i) K p) = 1 := by
  have hp := Real.pi_pos
  by_cases h0 : Real.sin p.1 = 0
  · refine Or.inl ⟨h0, ?_⟩
    obtain ⟨j, t, c, k, -, he⟩ := exists_turnBand_eq_tube h hK i h0
    rw [he p (by simpa using mul_pos hp h.pos), sub_self, mul_zero, Complex.ofReal_zero, T.core]
    exact mem_iUnion.2 ⟨j, mem_range_self _⟩
  · refine Or.inr ?_
    have hcos : Real.cos p.1 ≠ 1 ∧ Real.cos p.1 ≠ -1 :=
      not_or.1 fun h => h0 (Real.sin_eq_zero_iff_cos_eq.2 h)
    obtain ⟨h1, h2⟩ := h.mem_page i (Real.arccos (Real.cos p.1) / π, stripHeight p.2)
      ⟨⟨div_pos (Real.arccos_pos.2 (lt_of_le_of_ne (Real.cos_le_one _) hcos.1)) hp, by
        rw [div_lt_one hp]
        exact Real.arccos_lt_pi.2 (lt_of_le_of_ne (Real.neg_one_le_cos _) hcos.2.symm)⟩,
        (mem_box p).2⟩
    rcases lt_or_gt_of_ne h0 with hs | hs
    · rw [turnBand, if_neg (not_le.2 hs)]
      exact Or.inr ⟨hs, hK.notMem _ h2, hK.angle _ h2 h1⟩
    · rw [turnBand, if_pos hs.le]
      exact Or.inl ⟨hs, h2, h1⟩

/-- **The bands are disjoint and embedded up to the period.** -/
theorem turnBand_injective (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) {i j : κ}
    {p q : ℝ × ℝ} (he : turnBand (F i) K p = turnBand (F j) K q) :
    i = j ∧ p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  have hp := Real.pi_pos
  have key : (Real.sin p.1 = 0 ∧ Real.sin q.1 = 0 ∨ 0 < Real.sin p.1 ∧ 0 < Real.sin q.1 ∨
      Real.sin p.1 < 0 ∧ Real.sin q.1 < 0) := by
    have h1 := turnBand_mem h hK i p
    have h2 := turnBand_mem h hK j q
    rw [← he] at h2
    have h3 : (-1 : ℂ) ≠ 1 := by norm_num [Complex.ext_iff]
    rcases h1 with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;>
      rcases h2 with ⟨a', b'⟩ | ⟨a', b', c'⟩ | ⟨a', b', c'⟩ <;>
      first
        | exact absurd b b'
        | exact absurd b' b
        | exact absurd (c.symm.trans c') h3
        | exact absurd (c'.symm.trans c) h3
        | tauto
  have hF : F i (Real.arccos (Real.cos p.1) / π, stripHeight p.2) =
      F j (Real.arccos (Real.cos q.1) / π, stripHeight q.2) := by
    rw [turnBand, turnBand] at he
    rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · rwa [if_pos a.ge, if_pos b.ge] at he
    · rwa [if_pos a.le, if_pos b.le] at he
    · rw [if_neg a.not_ge, if_neg b.not_ge] at he
      exact K.injective he
  obtain ⟨rfl, hpq⟩ := h.eq_of_apply_eq (mem_box p) (mem_box q) hF
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hpq
  refine ⟨rfl, strictMono_stripHeight.injective h2, ?_⟩
  have hcos : Real.cos p.1 = Real.cos q.1 :=
    Real.arccos_injOn ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
      ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ ((div_left_inj' hp.ne').1 h1)
  have hsin : Real.sin p.1 = Real.sin q.1 := by
    have hsq : Real.sin p.1 ^ 2 = Real.sin q.1 ^ 2 := by rw [Real.sin_sq, Real.sin_sq, hcos]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with e | e
    · exact e
    · rcases key with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  exact ⟨k, by rw [hk]; ring⟩

/-- A half turn fixes the binding. -/
theorem IsHalfTurn.apply_of_mem (hK : IsHalfTurn ρ T K) {q : M} (hq : q ∈ ⋃ i, range (L i)) :
    K q = q := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
  have := hK.tube i (t, 0) (by simp)
  rwa [neg_zero, T.core] at this

/-- The heights are all those between `-1` and `1`. -/
theorem exists_stripHeight_eq {u : ℝ} (hu : u ∈ Ioo (-1 : ℝ) 1) : ∃ v, stripHeight v = u := by
  have hp := Real.pi_pos
  refine ⟨Real.tan (π / 2 * u), ?_⟩
  rw [stripHeight, Real.arctan_tan (by nlinarith [hu.1]) (by nlinarith [hu.2])]
  field_simp

/-- The two parts of the band over a function of the cosine. -/
theorem turnBand_pi_mul (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (v : ℝ) : turnBand (F i) K (π * s, v) = F i (s, stripHeight v) ∧
      turnBand (F i) K (-(π * s), v) = K (F i (s, stripHeight v)) := by
  have hp := Real.pi_pos
  have hs0 : 0 ≤ π * s := mul_nonneg hp.le hs.1
  have hs1 : π * s ≤ π := mul_le_of_le_one_right hp.le hs.2
  have h1 : turnBand (F i) K (π * s, v) = F i (s, stripHeight v) := by
    rw [turnBand, if_pos (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs1), Real.arccos_cos hs0 hs1,
      mul_div_cancel_left₀ _ hp.ne']
  refine ⟨h1, ?_⟩
  have h2 : Real.arccos (Real.cos (-(π * s))) / π = s := by
    rw [Real.cos_neg, Real.arccos_cos hs0 hs1, mul_div_cancel_left₀ _ hp.ne']
  rcases (Real.sin_nonneg_of_nonneg_of_le_pi hs0 hs1).eq_or_lt with h0 | h0
  · have hB : F i (s, stripHeight v) ∈ ⋃ j, range (L j) := by
      rw [← h1]
      exact ((turnBand_mem h hK i (π * s, v)).resolve_right (by simp [← h0])).2
    rw [hK.apply_of_mem hB, turnBand, if_pos (by rw [Real.sin_neg, ← h0, neg_zero]), h2]
  · rw [turnBand, if_neg (by rw [Real.sin_neg]; linarith), h2]

/-- **The circles over the functions of the cosine.**  They consist of an arc of the page of angle
`π` and its half turn. -/
theorem range_turnBand_cos (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) (i : κ)
    (η : ℝ → ℝ) : range (fun t => turnBand (F i) K (t, η (Real.cos t))) =
      (fun s => F i (s, stripHeight (η (Real.cos (π * s))))) '' Icc 0 1 ∪
        K '' ((fun s => F i (s, stripHeight (η (Real.cos (π * s))))) '' Icc 0 1) := by
  have hp := Real.pi_pos
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    have hmem := (mem_box (t, η (Real.cos t))).1
    have hcos : Real.cos (π * (Real.arccos (Real.cos t) / π)) = Real.cos t := by
      rw [mul_div_cancel₀ _ hp.ne', Real.cos_arccos (Real.neg_one_le_cos _) (Real.cos_le_one _)]
    simp only [turnBand]
    split_ifs with h0
    · exact Or.inl ⟨_, hmem, by simp only [hcos]⟩
    · exact Or.inr ⟨_, ⟨_, hmem, rfl⟩, by simp only [hcos]⟩
  · rintro (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    · exact ⟨π * s, (turnBand_pi_mul h hK i hs _).1⟩
    · refine ⟨-(π * s), ?_⟩
      simp only [Real.cos_neg]
      exact (turnBand_pi_mul h hK i hs _).2

open FloerAnalysis.Isotopy (IsBand)

/-- **The bands on the double of the page.**  On a Riemann surface embedded onto the double of the
page the strips with their half turns are disjoint bands. -/
theorem exists_isBand (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {θ : S → M}
    (hθ : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ θ) (hθi : Injective θ)
    (hr : range θ = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1})
    (hlift : ∀ g : ℝ × ℝ → S, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (θ ∘ g) →
      ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ g) :
    ∃ G : κ → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i)) ∧
      ∀ i p, θ (G i p) = turnBand (F i) K p := by
  have hmem : ∀ i p, turnBand (F i) K p ∈ range θ := fun i p => by
    rw [hr]
    rcases turnBand_mem h hK i p with ⟨-, h1⟩ | ⟨-, -, h1⟩ | ⟨-, -, h1⟩
    exacts [Or.inl h1, Or.inr (Or.inr h1), Or.inr (Or.inl h1)]
  choose G hG using hmem
  have hc : ∀ i, θ ∘ G i = turnBand (F i) K := fun i => funext (hG i)
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i) := fun i => hlift _ (by
    rw [hc]
    exact fun p => (isImmersedAt_turnBand h hK i p).1)
  have hl : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (G i) := fun i p => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hs i q) ?_
    have hi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G i) p) := by
      have h1 := (isImmersedAt_turnBand h hK i p).2
      rw [← hc, mfderiv_comp p (hθ.mdifferentiable (by simp) _)
        ((hs i).mdifferentiable (by simp) _)] at h1
      exact Injective.of_comp h1
    have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
      simp [Complex.finrank_real_complex]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (show (ℝ × ℝ) →ₗ[ℝ] ℂ from
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (G i) p).toLinearMap)) hfin).1 hi⟩
  refine ⟨G, fun i => ⟨hs i, fun s t => hθi ?_, fun p _ => hl i p, fun p q _ _ he => ?_⟩, hl, hG⟩
  · rw [hG, hG]
    simp [turnBand]
  · exact (turnBand_injective h hK (i := i) (j := i) (by rw [← hG, ← hG, he])).2

/-- A strip whose band is open in the double of the page is open in the closed page. -/
theorem exists_isOpen_strip_of_isOpen (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K)
    {S : Type} [TopologicalSpace S] {θ : S → M} (hθ : IsEmbedding θ)
    (hr : range θ = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1}) {i : κ}
    {G : ℝ × ℝ → S} (hG : IsOpen (range G)) (hGF : ∀ p, θ (G p) = turnBand (F i) K p) :
    ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1) := by
  obtain ⟨O, hO, hOG⟩ := hθ.isOpen_iff.1 hG
  refine ⟨O, hO, Set.ext fun x => ⟨fun ⟨hxO, hx⟩ => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := hr.ge (show x ∈ _ ∨ ρ x = 1 ∨ ρ x = -1 from hx.imp id Or.inr)
    obtain ⟨p, rfl⟩ := hOG.le hxO
    have hs : 0 ≤ Real.sin p.1 := by
      rcases turnBand_mem h hK i p with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨-, h1, h2⟩
      · exact h0.ge
      · exact h0.le
      · rw [← hGF] at h1 h2
        have h3 : ρ (θ (G p)) = -1 := hx.resolve_left h1
        rw [h2] at h3
        norm_num [Complex.ext_iff] at h3
    exact ⟨_, ⟨(mem_box p).1, abs_lt.1 (abs_stripHeight_lt p.2)⟩, by
      rw [hGF, turnBand, if_pos hs]⟩
  · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
    obtain ⟨v, rfl⟩ := exists_stripHeight_eq hu
    obtain ⟨h1, -⟩ := turnBand_pi_mul h hK i hs v
    refine ⟨?_, ?_⟩
    · show F i (s, stripHeight v) ∈ O
      rw [← h1, ← hGF]
      exact hOG.ge (mem_range_self _)
    · show F i (s, stripHeight v) ∈ _
      rw [← h1]
      have hs0 : 0 ≤ Real.sin (π * s) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hs.1) (mul_le_of_le_one_right Real.pi_pos.le hs.2)
      rcases turnBand_mem h hK i (π * s, v) with ⟨-, h2⟩ | ⟨-, -, h2⟩ | ⟨h2, -⟩
      exacts [Or.inl h2, Or.inr h2, absurd hs0 h2.not_ge]

/-- **The open strips are open in the closed page.** -/
theorem exists_isOpen_strip (h : IsStripSystem ρ T δ F) (hK : IsHalfTurn ρ T K) {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] {θ : S → M} (hθ : IsEmbedding θ)
    (hr : range θ = {q | q ∈ (⋃ i, range (L i)) ∨ ρ q = 1 ∨ ρ q = -1}) {i : κ}
    {G : ℝ × ℝ → S} (hG : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G)
    (hGF : ∀ p, θ (G p) = turnBand (F i) K p) :
    ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1) :=
  exists_isOpen_strip_of_isOpen h hK hθ hr hG.isOpen_range hGF

end FurtherProofs.ContactClass

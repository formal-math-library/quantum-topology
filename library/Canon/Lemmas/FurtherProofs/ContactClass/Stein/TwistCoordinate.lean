/-
The coordinate of a twist about a cut of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.AdaptedCoordinate
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PlaneTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.TwistAngle

/-!
# The coordinate of a twist

The coordinate of the transport about a cut of an open book is not continuous at the core.  It
becomes smooth if it is twisted back behind the cut.

## Main definition

* `FurtherProofs.ContactClass.IsTwistCoordinate γ r σ`: the map `σ` is such a smooth coordinate.

## Main result

* `FurtherProofs.ContactClass.exists_twistCoordinate`
-/

open scoped ContDiff Topology ComplexConjugate
open Set Complex

namespace FurtherProofs.ContactClass

/-- The rectangle `|Re ζ| < r`, `|Im ζ| < 7 / 8`. -/
def twistBox (r : ℝ) : Set ℂ := {ζ | |ζ.re| < r ∧ |ζ.im| < 7 / 8}

/-- The rectangle is open. -/
theorem isOpen_twistBox (r : ℝ) : IsOpen (twistBox r) :=
  (isOpen_lt (continuous_abs.comp continuous_re) continuous_const).inter
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const)

/-- The rectangle lies in the larger one. -/
theorem twistBox_subset {r δ : ℝ} (h : r ≤ δ) : twistBox r ⊆ cutBox δ :=
  fun _ hζ => ⟨hζ.1.trans_le h, hζ.2.trans (by norm_num)⟩

/-- The smooth map `σ` agrees with the coordinate `γ` of the transport before the cut, and with
the coordinate that is twisted back behind the cut. -/
structure IsTwistCoordinate (γ : ℝ × ℂ → ℂ) (r : ℝ) (σ : ℝ × ℂ → ℂ) : Prop where
  /-- The map is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ σ (univ ×ˢ twistBox r)
  /-- The map has the period of the angle. -/
  apply_add : ∀ a ζ, σ (a + 2 * Real.pi, ζ) = σ (a, ζ)
  /-- The values lie in the annulus. -/
  norm_mem : ∀ a, ∀ ζ ∈ twistBox r, 1 / 2 < ‖σ (a, ζ)‖ ∧ ‖σ (a, ζ)‖ < 3
  /-- The map is an immersion of the parts of the pages. -/
  eq_zero_of_fderiv : ∀ a, ∀ ζ ∈ twistBox r, ∀ e, fderiv ℝ σ (a, ζ) e = 0 → e.2.re = 0 → e = 0
  /-- Before the cut and far from the core the map is the coordinate of the transport. -/
  eq_coord : ∀ a, ∀ ζ ∈ twistBox r, ζ.re ≤ -(r / 2) ∨ 3 / 4 ≤ |ζ.im| →
    σ (a, ζ) = γ (a + ζ.arg, ζ)
  /-- Behind the cut the coordinate of the transport is twisted back. -/
  eq_twist : ∀ a, ∀ ζ ∈ twistBox r, r / 2 ≤ ζ.re →
    σ (a, ζ) = conj (planeTwist (conj (γ (a + ζ.arg, ζ))))

/-- If the differential of `g` is injective on the planes `Re ζ = const`, it stays so when the
first coordinate is sheared. -/
theorem eq_zero_of_fderiv_shear {g : ℝ × ℂ → ℂ} {Λ : ℂ → ℝ} {a : ℝ} {ζ : ℂ}
    (hg : DifferentiableAt ℝ g (a + Λ ζ, ζ)) (hΛ : DifferentiableAt ℝ Λ ζ)
    (h : (conj (fderiv ℝ g (a + Λ ζ, ζ) (0, I)) * fderiv ℝ g (a + Λ ζ, ζ) (1, 0)).im ≠ 0)
    {e : ℝ × ℂ} (he : fderiv ℝ (fun q : ℝ × ℂ => g (q.1 + Λ q.2, q.2)) (a, ζ) e = 0)
    (he' : e.2.re = 0) : e = 0 := by
  obtain ⟨s, ζ'⟩ := e
  obtain ⟨w, rfl⟩ : ∃ w : ℝ, ζ' = w * I := ⟨ζ'.im, Complex.ext (by simpa using he') (by simp)⟩
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + Λ q.2, q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℂ + (fderiv ℝ Λ ζ).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) (a, ζ) :=
    (hasFDerivAt_fst.add (hΛ.hasFDerivAt.comp (a, ζ) hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  have h2 := (hg.hasFDerivAt.comp (a, ζ) h1).fderiv
  change fderiv ℝ (g ∘ fun q : ℝ × ℂ => (q.1 + Λ q.2, q.2)) (a, ζ) (s, w * I) = 0 at he
  rw [h2] at he
  set x : ℝ := s + fderiv ℝ Λ ζ (w * I) with hx
  have h3 : fderiv ℝ g (a + Λ ζ, ζ) (x, w * I) = 0 := he
  rw [show ((x, w * I) : ℝ × ℂ) = x • (1, 0) + w • (0, I) by simp, map_add, map_smul, map_smul]
    at h3
  set p := fderiv ℝ g (a + Λ ζ, ζ) (0, I)
  set q := fderiv ℝ g (a + Λ ζ, ζ) (1, 0)
  have h4 : x * (conj p * q).im = 0 := by
    have h := congrArg (fun z => (conj p * z).im) h3
    simp only [real_smul, mul_zero, zero_im, add_im, add_re, mul_im, mul_re, conj_re, conj_im,
      ofReal_re, ofReal_im] at h ⊢
    linarith
  have hx0 : x = 0 := (mul_eq_zero.1 h4).resolve_right h
  have hw : w = 0 := by
    rw [hx0, zero_smul, zero_add] at h3
    refine (smul_eq_zero.1 h3).resolve_right fun hp => h ?_
    rw [hp]
    simp
  rw [hw, ofReal_zero, zero_mul, map_zero, add_zero] at hx
  rw [hw, ← hx, hx0]
  simp

/-- On the pages near the core a turn of the first coordinate of an adapted coordinate is the
twist. -/
theorem planeTwist_adaptedCoordinate {g : ℝ × ℂ → ℂ} (hp : ∀ b ζ, g (b + 2 * Real.pi, ζ) = g (b, ζ))
    {ζ : ℂ} (h : |ζ.im| ≤ 5 / 8 → ∀ b, g (b, ζ) = (3 / 2 - ζ.im) * exp (b * I)) {b : ℝ}
    (h' : 5 / 8 ≤ |ζ.im| → ‖g (b, ζ)‖ < 1 ∨ 2 < ‖g (b, ζ)‖) :
    planeTwist (g (b, ζ)) = g (b - 2 * Real.pi * Real.smoothTransition (1 / 2 - ζ.im), ζ) := by
  rcases le_total |ζ.im| (5 / 8) with hζ | hζ
  · have hn : ‖g (b, ζ)‖ = 3 / 2 - ζ.im := by
      rw [h hζ, norm_mul, norm_exp_ofReal_mul_I, mul_one,
        show (3 / 2 - ζ.im : ℂ) = ((3 / 2 - ζ.im : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_of_nonneg (by linarith [(abs_le.1 hζ).2])]
    rw [planeTwist, hn, h hζ, h hζ, mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring_nf
  · rw [planeTwist_eq_self ((h' hζ).imp le_of_lt le_of_lt)]
    rcases le_abs.1 hζ with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, sub_zero]
    · rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one, ← hp (b - _), sub_add_cancel]

/-- The coordinate of the transport, twisted back behind the cut, is smooth after a change near the
core. -/
theorem exists_twistCoordinate {δ : ℝ} (hδ : 0 < δ) {γ : ℝ × ℂ → ℂ}
    (hγ : ContDiffOn ℝ ∞ γ (univ ×ˢ cutBox δ)) (hp : ∀ b ζ, γ (b + 2 * Real.pi, ζ) = γ (b, ζ))
    (hI : ∀ b, ∀ w : ℝ, |w| < 1 → γ (b, w * I) = (3 / 2 - w) * exp (b * I))
    (hn : ∀ b, ∀ ζ ∈ cutBox δ, |ζ.im| ≤ 7 / 8 → 1 / 2 < ‖γ (b, ζ)‖ ∧ ‖γ (b, ζ)‖ < 3) :
    ∃ r ∈ Ioo 0 δ, ∃ σ : ℝ × ℂ → ℂ, IsTwistCoordinate γ r σ := by
  obtain ⟨r, hr, g, hg, hgp, hgγ, hgo, hgi, hgn, hgd⟩ := exists_adaptedCoordinate hδ hγ hp hI
  obtain ⟨Λ, hΛ, hΛ1, hΛ2⟩ := exists_twistAngle (half_pos hr.1)
  have hr0 := hr.1
  have hpk : ∀ (k : ℤ) b ζ, g (b + k * (2 * Real.pi), ζ) = g (b, ζ) := fun k b ζ =>
    (show Function.Periodic (fun b => g (b, ζ)) (2 * Real.pi) from fun b => hgp b ζ).int_mul k b
  let φ : ℂ → ℝ := fun ζ => 2 * Real.pi * Real.smoothTransition (1 / 2 - ζ.im)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.sub imCLM.contDiff))
  let σ₁ : ℝ × ℂ → ℂ := fun q => g (q.1 + Λ q.2, q.2)
  let σ₃ : ℝ × ℂ → ℂ := fun q => g (q.1 + (Λ q.2 - φ q.2), q.2)
  let σ₂ : ℝ × ℂ → ℂ := fun q => conj (planeTwist (conj (σ₃ q)))
  let σ : ℝ × ℂ → ℂ := fun q => if q.2.re < 0 then σ₁ q else σ₂ q
  have hgb : ∀ b, ∀ ζ ∈ twistBox r, 1 / 2 < ‖g (b, ζ)‖ ∧ ‖g (b, ζ)‖ < 3 := by
    intro b ζ hζ
    obtain ⟨ζ', hζ', hi, h⟩ := hgγ b ζ (twistBox_subset le_rfl hζ)
    rw [h]
    exact hn b ζ' ⟨hζ'.1.trans hr.2, hζ'.2⟩ (hi ▸ hζ.2.le)
  have h12 : ∀ a, ∀ ζ ∈ twistBox r, |ζ.re| ≤ r / 4 → σ₁ (a, ζ) = σ₂ (a, ζ) := by
    intro a ζ hζ h
    have h' := planeTwist_adaptedCoordinate hgp (b := a + Λ ζ) (fun h' b => hgi b ζ h h')
      fun h' => hgn _ ζ (twistBox_subset le_rfl hζ) h' hζ.2
    have h3 : σ₃ (a, ζ) = planeTwist (σ₁ (a, ζ)) := by
      rw [h']
      simp only [σ₃, φ, add_sub_assoc]
    simp only [σ₂, h3, planeTwist_conj_planeTwist, conj_conj]
  have hO : IsOpen (univ ×ˢ twistBox r : Set (ℝ × ℂ)) := isOpen_univ.prod (isOpen_twistBox r)
  have hσ1 : ∀ a ζ, ζ.re < 0 → σ =ᶠ[𝓝 (a, ζ)] σ₁ := by
    intro a ζ h
    filter_upwards [(isOpen_lt (continuous_re.comp continuous_snd) continuous_const).mem_nhds h]
      with q hq
    exact if_pos hq
  have hσ2 : ∀ a, ∀ ζ ∈ twistBox r, 0 ≤ ζ.re → σ =ᶠ[𝓝 (a, ζ)] σ₂ := by
    intro a ζ hζ h
    filter_upwards [hO.mem_nhds ⟨trivial, hζ⟩, (isOpen_lt continuous_const (continuous_re.comp
      continuous_snd)).mem_nhds (show -(r / 4) < ζ.re by linarith)] with q hq hq'
    by_cases h0 : q.2.re < 0
    · have h1 : |q.2.re| ≤ r / 4 := abs_le.2 ⟨le_of_lt hq', by linarith⟩
      exact (if_pos h0).trans (h12 q.1 q.2 hq.2 h1)
    · exact if_neg h0
  have hgd' : ∀ b, ∀ ζ ∈ twistBox r, ContDiffAt ℝ ∞ g (b, ζ) := fun b ζ hζ =>
    hg.contDiffAt ((isOpen_univ.prod (isOpen_cutBox r)).mem_nhds
      ⟨trivial, twistBox_subset le_rfl hζ⟩)
  have hs : ∀ Λ' : ℂ → ℝ, ContDiff ℝ ∞ Λ' → ∀ a, ∀ ζ ∈ twistBox r,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => g (q.1 + Λ' q.2, q.2)) (a, ζ) := fun Λ' hΛ' a ζ hζ =>
    (hgd' _ ζ hζ).comp (a, ζ)
      ((contDiff_fst.add (hΛ'.comp contDiff_snd)).prodMk contDiff_snd).contDiffAt
  have hσ2d : ∀ a, ∀ ζ ∈ twistBox r, ContDiffAt ℝ ∞ σ₂ (a, ζ) := fun a ζ hζ =>
    conjCLE.contDiff.contDiffAt.comp (a, ζ) ((contDiffAt_planeTwist (by
      rw [← norm_pos_iff, RCLike.norm_conj]
      exact one_half_pos.trans (hgb _ ζ hζ).1)).comp (a, ζ)
        (conjCLE.contDiff.contDiffAt.comp (a, ζ) (hs _ (hΛ.sub hφ) a ζ hζ)))
  refine ⟨r, hr, σ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨a, ζ⟩ ⟨-, hζ⟩
    rcases lt_or_ge ζ.re 0 with h | h
    · exact ((hs Λ hΛ a ζ hζ).congr_of_eventuallyEq (hσ1 a ζ h)).contDiffWithinAt
    · exact ((hσ2d a ζ hζ).congr_of_eventuallyEq (hσ2 a ζ hζ h)).contDiffWithinAt
  · intro a ζ
    simp only [σ, σ₁, σ₂, σ₃, add_right_comm a (2 * Real.pi), hgp]
  · intro a ζ hζ
    by_cases h : ζ.re < 0
    · simpa only [σ, if_pos h] using hgb _ ζ hζ
    · simpa only [σ, if_neg h, σ₂, RCLike.norm_conj, norm_planeTwist] using hgb _ ζ hζ
  · intro a ζ hζ e he he'
    rcases lt_or_ge ζ.re 0 with h | h
    · rw [(hσ1 a ζ h).fderiv_eq] at he
      exact eq_zero_of_fderiv_shear ((hgd' _ ζ hζ).differentiableAt (by simp))
        (hΛ.differentiable (by simp) ζ) (hgd _ ζ (twistBox_subset le_rfl hζ) hζ.2) he he'
    · rw [(hσ2 a ζ hζ h).fderiv_eq] at he
      refine eq_zero_of_fderiv_shear (a := a) (Λ := fun ζ => Λ ζ - φ ζ)
        ((hgd' _ ζ hζ).differentiableAt (by simp)) ((hΛ.sub hφ).differentiable (by simp) ζ)
        (hgd _ ζ (twistBox_subset le_rfl hζ) hζ.2) ?_ he'
      have h3 : σ₃ = planeTwist ∘ σ₂ := by
        funext q
        simp only [Function.comp_apply, σ₂, planeTwist_conj_planeTwist, conj_conj]
      change fderiv ℝ σ₃ (a, ζ) e = 0
      rw [h3, fderiv_comp _ ((contDiffAt_planeTwist ?_).differentiableAt (by simp))
        ((hσ2d a ζ hζ).differentiableAt (by simp)), ContinuousLinearMap.comp_apply, he, map_zero]
      rw [← norm_pos_iff, RCLike.norm_conj, norm_planeTwist, RCLike.norm_conj]
      exact one_half_pos.trans (hgb _ ζ hζ).1
  · intro a ζ hζ h
    by_cases h' : 3 / 4 ≤ |ζ.im|
    · have hn1 : ∀ b, ‖g (b, ζ)‖ ≤ 1 ∨ 2 ≤ ‖g (b, ζ)‖ := fun b =>
        (hgn b ζ (twistBox_subset le_rfl hζ) (by linarith) hζ.2).imp le_of_lt le_of_lt
      have h1 : Λ ζ = ζ.arg + φ ζ := hΛ2 ζ (Or.inr (by linarith))
      rw [← hgo _ ζ (Or.inr h')]
      by_cases h0 : ζ.re < 0
      · have h2 := planeTwist_adaptedCoordinate hgp (ζ := ζ) (b := a + Λ ζ)
          (fun h => absurd (h'.trans h) (by norm_num)) fun h =>
            hgn _ ζ (twistBox_subset le_rfl hζ) h hζ.2
        rw [planeTwist_eq_self (hn1 _)] at h2
        refine (if_pos h0).trans (h2.trans ?_)
        rw [h1, ← add_assoc]
        exact congrArg (fun b => g (b, ζ)) (add_sub_cancel_right _ _)
      · refine (if_neg h0).trans ?_
        simp only [σ₂, σ₃, h1, add_sub_cancel_right]
        rw [planeTwist_eq_self (by rw [RCLike.norm_conj]; exact hn1 _), conj_conj]
    · have h := h.resolve_right h'
      obtain ⟨k, hk⟩ := hΛ1 ζ h
      refine (if_pos (by linarith)).trans ?_
      simp only [σ₁, hk, ← add_assoc, hpk]
      exact hgo _ ζ (Or.inl (by linarith [neg_le_abs ζ.re]))
  · intro a ζ hζ h
    have h1 : ζ.re ≥ 0 := by linarith
    have h2 : Λ ζ - φ ζ = ζ.arg := by
      rw [hΛ2 ζ (Or.inl h)]
      exact add_sub_cancel_right _ _
    simp only [σ, if_neg (not_lt_of_ge h1), σ₂, σ₃, h2]
    rw [hgo _ ζ (Or.inl (h.trans (le_abs_self _)))]

end FurtherProofs.ContactClass

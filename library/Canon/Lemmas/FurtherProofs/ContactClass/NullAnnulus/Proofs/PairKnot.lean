/-
The flat knot about the two new binding circles of an open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PairPoint
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PartedBook
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.RoundCoordinates
import Canon.Lemmas.FurtherProofs.ContactClass.StripBook
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot

/-!
# The flat knot about the new binding circles

In the coordinates about the binding the new binding circles lie over the points `-i` and `i` of the
half plane.  The circle of radius `15` on the page of angle `π` is a knot that goes once round them.
It crosses the strip to the old binding once, and no other strip.  Pushed off the page it bounds a
flat disc.

## Main results

* `FurtherProofs.ContactClass.IsPairBook.exists_knot`
-/

open Set Filter Topology FarFloer.Contact FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n n' d : ℕ} {L : Knot.Link (𝓡 3) M n}
  {T : Knot.Tube L} {L' : Knot.Link (𝓡 3) M n'} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ t₀ σ : ℝ}
  {H H' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {j : Fin n} {e : Fin n → Fin n'} {a b : Fin n'}

/-- The strip between the new circles stays near them. -/
theorem IsPairStrip.apply_ne (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) {r : ℝ → ℝ} {f : ℝ × ℝ → M} (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ f)
    {ζ : ℂ} (h5 : 5 / 2 < ‖ζ‖) (hr : |ζ.re| ≤ 36) (hi : -40 ≤ ζ.im) (θ : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : f p ≠ roundMap T j t₀ σ ζ θ := by
  have key : ∀ (ζ' : ℂ) θ', ‖ζ'‖ ≤ 5 / 2 → roundMap T j t₀ σ ζ' θ' ≠ roundMap T j t₀ σ ζ θ := by
    intro ζ' θ' h1 h2
    have h3 := (Complex.abs_re_le_norm ζ').trans h1
    have h4 := abs_le.1 ((Complex.abs_im_le_norm ζ').trans h1)
    rw [(eq_of_roundMap_eq hσ hσ1 h2 (h3.trans (by norm_num)) (le_trans (by norm_num) h4.1) hr
        hi).1] at h1
    exact h5.not_ge h1
  obtain ⟨s, u⟩ := p
  obtain ⟨hs, hu⟩ := hp
  rcases hs.1.eq_or_lt with rfl | h0
  · rw [hf.apply_zero u hu, h.apply_right]
    exact key _ _ (by norm_num)
  rcases hs.2.eq_or_lt with rfl | h1
  · rw [hf.apply_one u hu, h.apply_left]
    exact key _ _ (by norm_num)
  rw [hf.apply_eq s ⟨h0, h1⟩ u hu]
  refine key _ _ (norm_pairPoint_le ?_ (by norm_num) ?_)
  · have h2 : r s ∈ Ioi (0 : ℝ) := hf.image_eq ▸ mem_image_of_mem r ⟨h0, h1⟩
    exact le_of_lt h2
  · have h2 : |3 * π / 4 * u| ≤ 3 * π / 4 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_le.2 hu)
    have h3 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h2
    have h4 : Real.cos (3 * π / 4) = -(√2 / 2) := by
      rw [← Real.cos_pi_div_four, ← Real.cos_pi_sub]
      ring_nf
    rw [Real.cos_abs, h4] at h3
    rw [Real.cos_pi_sub]
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The strip to the old binding crosses the circles between the radii `10` and `20` along the
radii. -/
theorem IsRadialStrip.eq_of_apply_eq {ε : ℝ} {g : ℝ × ℝ → M}
    (hg : IsRadialStrip T j t₀ σ T' ρ' ε δ g) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {ζ : ℂ}
    (h10 : 10 ≤ ‖ζ‖) (h20 : ‖ζ‖ ≤ 20) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : g p = roundMap T j t₀ σ ζ π) :
    ζ = -10 * Complex.I * ((3 * p.1 : ℝ) * Complex.exp ((ε * p.2 : ℝ) * Complex.I)) := by
  have h1 := hg.mem_of_eq p hp ζ h10 h20 h
  rw [hg.apply_eq p h1.1 h1.2, polarStrip, zero_add] at h
  have h2 : ‖-10 * Complex.I * ((3 * p.1 : ℝ) * Complex.exp ((ε * p.2 : ℝ) * Complex.I))‖ ≤ 20 := by
    rw [norm_mul, norm_mul_exp (by linarith [h1.1])]
    norm_num
    linarith [h1.2]
  have h3 := (Complex.abs_re_le_norm ζ).trans h20
  have h4 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans h20)
  have h5 := (Complex.abs_re_le_norm _).trans h2
  have h6 := abs_le.1 ((Complex.abs_im_le_norm _).trans h2)
  exact (eq_of_roundMap_eq hσ hσ1 h (h5.trans (by norm_num)) (le_trans (by norm_num) h6.1)
      (h3.trans (by norm_num))
    (le_trans (by norm_num) h4.1)).1.symm

/-- The annulus of the circle of radius `15` and its turns. -/
private def turnedCircle (T : Knot.Tube L) (j : Fin n) (t₀ σ : ℝ) (p : ℝ × ℝ) : M :=
  roundMap T j t₀ σ ((15 : ℝ) * Complex.exp (p.1 * Complex.I)) (π + p.2)

omit [IsManifold (𝓡 3) ∞ M] in
private theorem contMDiff_turnedCircle :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (turnedCircle T j t₀ σ) := by
  refine contMDiff_roundMap.comp (f := fun p : ℝ × ℝ =>
    (((15 : ℝ) : ℂ) * Complex.exp (p.1 * Complex.I), π + p.2)) (ContDiff.contMDiff ?_)
  exact (contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
    contDiff_const).cexp)).prodMk (contDiff_const.add contDiff_snd)

private theorem circle_bounds (t : ℝ) : ‖((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I)‖ = 15 ∧
    |(((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I)).re| ≤ 36 ∧
    -40 < (((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I)).im ∧
    (((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I)).im ≤ 36 := by
  have h := norm_mul_exp (by norm_num : (0 : ℝ) ≤ 15) t
  have h1 := (Complex.abs_re_le_norm _).trans_eq h
  have h2 := abs_le.1 ((Complex.abs_im_le_norm _).trans_eq h)
  exact ⟨h, h1.trans (by norm_num), lt_of_lt_of_le (by norm_num) h2.1, h2.2.trans (by norm_num)⟩

omit [IsManifold (𝓡 3) ∞ M] in
private theorem eq_of_turnedCircle_eq (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1) {s t u v : ℝ}
    (h : turnedCircle T j t₀ σ (s, u) = turnedCircle T j t₀ σ (t, v)) :
    (∃ k : ℤ, s - t = k * (2 * π)) ∧ ∃ k : ℤ, u - v = k * (2 * π) := by
  obtain ⟨-, h1, h2, -⟩ := circle_bounds s
  obtain ⟨-, h3, h4, -⟩ := circle_bounds t
  obtain ⟨h5, h6⟩ := eq_of_roundMap_eq hσ hσ1 h h1 h2.le h3 h4.le
  obtain ⟨k, hk⟩ := h6 h2.ne'
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h5)
  refine ⟨⟨m, ?_⟩, k, by linarith⟩
  have h7 : ((s - t : ℝ) : ℂ) * Complex.I = ((m * (2 * π) : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination hm
  exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h7

omit [IsManifold (𝓡 3) ∞ M] in
private theorem mfderiv_turnedCircle_ne_zero (hσ : 0 < σ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => turnedCircle T j t₀ σ (t, 0)) t ≠ 0 := fun h0 => by
  have h1 : HasFDerivAt (fun t : ℝ => (((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I), π + 0)) _ t :=
    (((Complex.ofRealCLM.hasFDerivAt (x := t)).mul_const Complex.I).cexp.const_mul _).prodMk
      (hasFDerivAt_const _ t)
  have h2 := ((contMDiff_roundMap (T := T) (j := j) (t₀ := t₀) (σ := σ)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t h1.hasMFDerivAt
  have h3 := (injective_iff_map_eq_zero _).1 (injective_mfderiv_roundMap (T := T) (j := j)
    (t₀ := t₀) (p := (((15 : ℝ) : ℂ) * Complex.exp (t * Complex.I), π + 0)) hσ.ne' hasFDerivAt_fst
      hasFDerivAt_snd (circle_bounds t).2.2.1 fun _ h4 h5 => Prod.ext h4 h5) _
      ((DFunLike.congr_fun h2.mfderiv (1 : ℝ)).symm.trans (DFunLike.congr_fun h0 (1 : ℝ)))
  have h4 : ((15 : ℝ) : ℂ) * (Complex.exp (t * Complex.I) * (Complex.I * ((1 : ℝ) : ℂ))) = 0 :=
    (Prod.mk.inj h3).1
  simp at h4

/-- The flat knot. -/
private def flatKnot [T2Space M] (T : Knot.Tube L) (j : Fin n) (t₀ : ℝ) (hσ : 0 < σ)
    (hσ1 : 76 * σ ≤ 1) : Knot.Link (𝓡 3) M 1 where
  toFun _ t := turnedCircle T j t₀ σ (t, 0)
  contMDiff' _ := contMDiff_turnedCircle.comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic' _ t := by
    simp only [turnedCircle]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  mfderiv_ne_zero' _ t := mfderiv_turnedCircle_ne_zero hσ t
  injective' i k s t h := ⟨Subsingleton.elim i k, (eq_of_turnedCircle_eq hσ hσ1 h).1⟩

/-- The velocity of the page turn. -/
private def turnField (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (x : M) : TangentSpace (𝓡 3) x :=
  show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u => H u x) 0 (1 : ℝ)

private theorem conj_mul_mfderiv_turnField (h : IsTurnedBook o T ρ H) {x : M}
    (hx : x ∉ L.carrier) : conj (ρ x) *
      (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (turnField H x)) = Complex.I := by
  have hρ : ∀ y, y = x → MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) ρ y ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ y v : ℂ) =
        mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x v := by
    rintro y rfl
    exact ⟨(h.contMDiffAt_angle y hx).mdifferentiableAt (by simp), fun v => rfl⟩
  have h1 := mfderiv_comp_apply (0 : ℝ) (hρ (H 0 x) (h.turn_zero x)).1
    ((h.contMDiff_orbit x).mdifferentiable (by simp) 0) (1 : ℝ)
  have hexp : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ) * ρ x) (Complex.I * ρ x) 0 := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).cexp.mul_const (ρ x)
    simpa [Circle.coe_exp] using this
  rw [show ρ ∘ (fun t => H t x) = fun t => (Circle.exp t : ℂ) * ρ x from
    funext fun t => h.angle_turn t hx, mfderiv_eq_fderiv, hexp.hasFDerivAt.fderiv] at h1
  have h2 : (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x (turnField H x) : ℂ) = (1 : ℝ) • (Complex.I * ρ x) :=
    ((hρ (H 0 x) (h.turn_zero x)).2 _).symm.trans h1.symm
  refine (congrArg (conj (ρ x) * ·) h2).trans ?_
  rw [one_smul, mul_left_comm, Complex.conj_mul', h.norm_angle x hx]
  simp

/-- **The flat knot about the new binding circles.**  There are a base point and a knot on the open
page, off all strips but the one to the old binding, which the knot crosses once.  The knot has a
null field that turns the pages forward. -/
theorem IsPairBook.exists_knot [T2Space M] (h : IsPairBook o T ρ H j t₀ σ T' ρ' H' e a b)
    (hT : IsTurnedBook o T ρ H) (hσ : 0 < σ) (hσ1 : 76 * σ ≤ 1)
    {r : ℝ → ℝ} {δ₁ δ₂ ε μ : ℝ} {f g : ℝ × ℝ → M} (hf : IsPairStrip T j t₀ σ T' ρ' a b r δ₁ f)
    (hg : IsRadialStrip T j t₀ σ T' ρ' ε δ₂ g) (hμ : 0 < μ) (hμ1 : μ ≤ 1)
    {F' : Fin d → ℝ × ℝ → M} (hF : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ ζ θ,
      |ζ.re| ≤ 36 → -40 ≤ ζ.im → ζ.im ≤ 36 → roundMap T j t₀ σ ζ θ ≠ F' i p) :
    ∃ (w : M) (K : Knot.Link (𝓡 3) M 1) (N : (x : M) → TangentSpace (𝓡 3) x),
      w ∈ openPage L' ρ' ∧ w ∉ range (K 0) ∧ range (K 0) ⊆ openPage L' ρ' ∧
      (∀ i, w ∉ (Fin.cons f (Fin.cons (fun p => g (p.1, μ * p.2)) F') :
        Fin (d + 2) → ℝ × ℝ → M) i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      (∀ i ≠ 1, Disjoint (range (K 0)) ((Fin.cons f (Fin.cons (fun p => g (p.1, μ * p.2)) F') :
        Fin (d + 2) → ℝ × ℝ → M) i '' (Icc 0 1 ×ˢ Icc (-1) 1))) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, g (p.1, μ * p.2) ∈ range (K 0) ↔ p.1 = 1 / 2) ∧
      (∀ x ∈ range (K 0),
        0 < (conj (ρ' x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ' x (N x))).im) ∧
      IsNullField K N := by
  have hK : ∀ t, flatKnot T j t₀ hσ hσ1 0 t =
      roundMap T j t₀ σ ((15 : ℝ) * Complex.exp (t * Complex.I)) π := fun t =>
    congrArg (roundMap T j t₀ σ _) (add_zero π)
  have hpage : ∀ ζ : ℂ, 5 ≤ ‖ζ‖ → ‖ζ‖ ≤ 15 → roundMap T j t₀ σ ζ π ∈ openPage L' ρ' := by
    intro ζ h5 h15
    have h1 := (Complex.abs_re_le_norm ζ).trans h15
    have h2 := abs_le.1 ((Complex.abs_im_le_norm ζ).trans h15)
    refine ⟨?_, h.roundMap_notMem hσ hσ1 (h1.trans (by norm_num))
        (lt_of_lt_of_le (by norm_num) h2.1) ?_ ?_ π⟩
    · rw [mem_ofPred_eq, h.angle_roundMap h5 (h15.trans_lt (by norm_num)), Complex.exp_pi_mul_I]
    · rintro rfl
      norm_num at h5
    · rintro rfl
      norm_num at h5
  have hμp : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      ((p.1, μ * p.2) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
    ⟨hp.1, by nlinarith [hp.2.1, hp.2.2], (mul_le_of_le_one_right hμ.le hp.2.2).trans hμ1⟩
  have hcos : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 ≤ Real.cos (ε * (μ * p.2)) := fun p hp => by
    have h1 : |ε * (μ * p.2)| ≤ 1 := by
      rw [abs_mul, abs_mul, abs_of_pos hg.pos, abs_of_pos hμ]
      exact mul_le_one₀ hg.le_one (by positivity)
        (mul_le_one₀ hμ1 (abs_nonneg _) (abs_le.2 ⟨hp.2.1, hp.2.2⟩))
    have h2 := abs_le.1 h1
    exact Real.cos_nonneg_of_mem_Icc
        ⟨(neg_le_neg ((one_le_div₀ zero_lt_two).2 Real.two_le_pi)).trans h2.1, h2.2.trans
        ((one_le_div₀ zero_lt_two).2 Real.two_le_pi)⟩
  have h12 : ‖((12 : ℝ) : ℂ) * Complex.I‖ = 12 := by norm_num
  refine ⟨roundMap T j t₀ σ ((12 : ℝ) * Complex.I) π, flatKnot T j t₀ hσ hσ1, turnField H', hpage _
    (by norm_num) (by norm_num), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    rw [hK] at ht
    obtain ⟨h1, h2, h3, -⟩ := circle_bounds t
    rw [(eq_of_roundMap_eq hσ hσ1 ht h2 h3.le (by norm_num) (by norm_num)).1, h12] at h1
    norm_num at h1
  · rintro _ ⟨t, rfl⟩
    rw [hK]
    exact hpage _ (by rw [(circle_bounds t).1]; norm_num) (circle_bounds t).1.le
  · refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;> rintro ⟨p, hp, hpw⟩
    · exact hf.apply_ne h hσ hσ1 (by norm_num) (by norm_num) (by norm_num) π hp hpw
    · have h1 := congrArg Complex.im
        (hg.eq_of_apply_eq hσ hσ1 (by norm_num) (by norm_num) (hμp p hp) hpw)
      have h2 : ∀ c x : ℝ, (-10 * Complex.I * ((c : ℂ) * Complex.exp ((x : ℂ) * Complex.I))).im =
          -(10 * (c * Real.cos x)) := fun c x => by
        simp [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [h2, Complex.mul_I_im, Complex.ofReal_re] at h1
      linarith [mul_nonneg hp.1.1 (hcos p hp)]
    · exact hF i p hp _ _ (by norm_num) (by norm_num) (by norm_num) hpw.symm
  · refine Fin.cases (fun _ => ?_) (Fin.cases (fun h => absurd rfl h) fun i _ => ?_) <;>
      refine disjoint_left.2 ?_ <;> rintro _ ⟨t, rfl⟩ ⟨p, hp, hpt⟩ <;> rw [hK] at hpt
    · obtain ⟨h1, h2, h3, -⟩ := circle_bounds t
      exact hf.apply_ne h hσ hσ1 (by rw [h1]; norm_num) h2 h3.le π hp hpt
    · obtain ⟨-, h2, h3, h4⟩ := circle_bounds t
      exact hF i p hp _ _ h2 h3.le h4 hpt.symm
  · refine fun p hp => ⟨?_, fun h1 => ⟨ε * (μ * p.2) - π / 2, ?_⟩⟩
    · rintro ⟨t, ht⟩
      rw [hK] at ht
      obtain ⟨h1, -⟩ := circle_bounds t
      have h2 := congrArg norm (hg.eq_of_apply_eq hσ hσ1 (by rw [h1]; norm_num)
        (by rw [h1]; norm_num) (hμp p hp) ht.symm)
      rw [h1, norm_mul, norm_mul_exp (mul_nonneg (by norm_num) hp.1.1)] at h2
      norm_num at h2
      linarith
    · rw [hK, hg.apply_eq _ (by rw [h1]; norm_num) (by rw [h1]; norm_num), polarStrip, h1]
      congr 1
      have h2 : Complex.exp (((ε * (μ * p.2) - π / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((ε * (μ * p.2) : ℝ) : ℂ) * Complex.I) * -Complex.I := by
        rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
        push_cast
        ring_nf
      rw [h2]
      push_cast
      ring
  · rintro _ ⟨t, rfl⟩
    rw [conj_mul_mfderiv_turnField h.isTurnedBook]
    · norm_num
    · rw [hK]
      exact (hpage _ (by rw [(circle_bounds t).1]; norm_num) (circle_bounds t).1.le).2
  · refine ⟨turnedCircle T j t₀ σ, contMDiff_turnedCircle, fun u s => ?_, fun u => rfl, fun u => ?_,
      ?_⟩
    · simp only [turnedCircle]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    · obtain ⟨h1, h2, h3, h4⟩ := circle_bounds u
      have h5 : (fun s => H' s (flatKnot T j t₀ hσ hσ1 0 u)) =
          turnedCircle T j t₀ σ ∘ fun s => (u, s) := funext fun s => by
        rw [hK, h.turn_roundMap hT hσ hσ1 (by rw [h1]; norm_num) h2 h3.le h4]
        rfl
      have h6 : HasFDerivAt (fun s : ℝ => (u, s)) ((0 : ℝ →L[ℝ] ℝ).prod (.id ℝ ℝ)) 0 :=
        (hasFDerivAt_const u (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))
      have h7 := ((contMDiff_turnedCircle (T := T) (j := j) (t₀ := t₀) (σ := σ)).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp (0 : ℝ) h6.hasMFDerivAt
      rw [← h5] at h7
      exact (DFunLike.congr_fun h7.mfderiv (1 : ℝ)).symm
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.two_pi_pos)] with s hs hs'
      refine ⟨fun z => roundMap T j t₀ σ ((15 : ℝ) * (((max 1 ‖z‖)⁻¹ : ℝ) * z)) (π + s), ?_, ?_, ?_⟩
      · refine contMDiff_roundMap.continuous.comp (f := fun z : ℂ =>
          (((15 : ℝ) : ℂ) * (((max 1 ‖z‖)⁻¹ : ℝ) * z), π + s)) ?_
        have h1 : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ :=
          (continuous_const.max continuous_norm).inv₀
            fun z => (zero_lt_one.trans_le (le_max_left _ _)).ne'
        exact (continuous_const.mul ((Complex.continuous_ofReal.comp h1).mul continuous_id)).prodMk
          continuous_const
      · intro u
        simp only [Complex.norm_exp_ofReal_mul_I, max_self, inv_one, Complex.ofReal_one, one_mul]
        rfl
      · intro z u h1
        have h2 : ‖((15 : ℝ) : ℂ) * (((max 1 ‖z‖)⁻¹ : ℝ) * z)‖ ≤ 15 := by
          have h3 : 0 < max 1 ‖z‖ := zero_lt_one.trans_le (le_max_left _ _)
          rw [norm_mul, norm_mul, Complex.norm_of_nonneg (by norm_num),
            Complex.norm_of_nonneg (inv_pos.2 h3).le]
          have h4 := inv_mul_le_one_of_le₀ (le_max_right 1 ‖z‖) h3.le
          exact mul_le_of_le_one_right (by norm_num) h4
        have h3 := (Complex.abs_re_le_norm _).trans h2
        have h4 := abs_le.1 ((Complex.abs_im_le_norm _).trans h2)
        obtain ⟨-, h5, h6, -⟩ := circle_bounds u
        obtain ⟨k, hk⟩ := (eq_of_roundMap_eq hσ hσ1 h1 (h3.trans (by norm_num))
            (le_trans (by norm_num) h4.1) h5
          h6.le).2 ((lt_of_lt_of_le (by norm_num) h4.1).ne')
        rw [mem_Ioi] at hs
        rw [mem_Iio] at hs'
        have h7 : s = k * (2 * π) := by linarith
        have h8 : (0 : ℝ) < k := by nlinarith [Real.two_pi_pos]
        have h9 : (k : ℝ) < 1 := by nlinarith [Real.two_pi_pos]
        norm_cast at h8 h9
        omega

end FurtherProofs.ContactClass

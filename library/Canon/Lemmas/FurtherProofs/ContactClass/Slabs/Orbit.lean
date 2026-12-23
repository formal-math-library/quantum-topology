/-
The orbits of the Liouville field of the disc with bands have constant directions.
-/
import Canon.Lemmas.Analysis.TangentInvariance
import Canon.Lemmas.FurtherProofs.ContactClass.BandedSkeleton
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Direction

/-!
# The directions of orbits

Along an orbit of the Liouville field of the disc with bands the direction is constant, and the size
grows exponentially.  In particular an orbit does not reach the middle of a band in a finite time.

Route: in the charts of the disc and of the bands the field is explicit.  There the direction and
the size solve linear equations, and so does, up to a bounded factor, the distance from the middles
of the disc and of the bands.  Hence near each parameter the orbit has one direction or none, and an
interval is connected.

## Main results

* `FurtherProofs.ContactClass.exists_hasDirection_of_field`: the direction is constant.
-/

open Set Function Filter Topology Complex ContactClass FarFloer.Contact.BandedDisc TangentFlow
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] {B : BandedPlane e Y}

/-- The direction in the disc is the angle. -/
theorem hasDirection_disc {ζ : ℂ} (h0 : ζ ≠ 0) (h : normSq ζ < 9 / 2) :
    HasDirection B (B.disc ζ) ζ.arg (normSq ζ) := by
  have hn : 0 < normSq ζ := normSq_pos.2 h0
  refine ⟨0, ⟨ζ.arg, 5 - normSq ζ⟩, ⟨by simp only; linarith, by simp only; linarith⟩,
    fun h' => absurd h' (by simp only; linarith), congrArg B.disc ?_, ?_, ?_⟩
  · rw [endMap, exp_add, sub_sub_cancel, ← ofReal_exp, normSq_eq_norm_sq, Real.log_pow,
      Nat.cast_two, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (norm_pos_iff.2 h0)]
    simp
  · rw [contraction_of_le (by simp only; linarith) (by simp only; linarith)]
    simp
  · rw [exitSize_of_le (by simp only; linarith) (by simp only; linarith)]
    ring

/-- In the middle of the disc there is no direction. -/
theorem not_hasDirection_disc {y v : ℝ} : ¬HasDirection B (B.disc 0) y v := by
  rintro ⟨j, z, hz, -, hq, -⟩
  refine exp_ne_zero _ (B.injOn_disc (?_ : normSq (endMap d j z) < 5) (by simp) hq)
  rw [normSq_endMap hz.2]
  linarith [hz.1]

/-- In the middle of a band there is no direction. -/
theorem not_hasDirection_strip {i : Fin d} {z : ℂ} (hz : z ∈ band d) (h0 : z.im = 0) {y v : ℝ} :
    ¬HasDirection B (B.strip i z) y v := by
  rintro ⟨j, w, hw, -, hq, -⟩
  refine ((B.disc_eq_strip_iff _ ?_ i z hz).1 hq).1 h0
  rw [normSq_endMap hw.2]
  linarith [hw.1]

variable [IsManifold (𝓡 2) ∞ Y] {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  {γ : ℝ → Y} {c : ℝ}

/-- An orbit of the field that a one-form determines, in the coordinates of a chart. -/
theorem exists_eventually_hasDerivAt {X : ℂ → ℂ} {g : ℂ → Y} {U : Set ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hU : IsOpen U) (hg : ∀ z ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ g z)
    (ha : ∀ z ∈ U, ∀ v : ℂ, lam (g z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z v] =
      κ * ((X z).re * v.im - (X z).im * v.re))
    (hD : ∀ z ∈ U, ∀ u v : ℂ, Manifold.extDeriv (𝓡 2) lam (g z) ![mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z u,
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) g z v] = κ * (u.re * v.im - u.im * v.re))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) {I : Set ℝ} {u : ℝ}
    (heq : ∀ s ∈ I, ∀ w : TangentSpace (𝓡 2) (γ s), Manifold.extDeriv (𝓡 2) lam (γ s)
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ), w] = c * lam (γ s) ![w]) {z : ℂ} (hz : z ∈ U)
    (h : g z = γ u) : ∃ x : ℝ → ℂ, x u = z ∧ ContinuousAt x u ∧
      ∀ᶠ s in 𝓝[I] u, x s ∈ U ∧ g (x s) = γ s ∧ HasDerivAt x (c * X (x s)) s := by
  obtain ⟨x, hx, rfl, hxγ⟩ := exists_lift (hg z hz) hγ.contMDiffAt h.symm
  refine ⟨x, rfl, hx.continuousAt, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [(hx.of_le (m := 1) (by simp)).eventually (by simp),
    eventually_eventually_nhds.2 hxγ, hx.continuousAt.eventually (hU.mem_nhds hz)]
    with s h1 h2 h3 hs
  have h4 := h2.self_of_nhds.symm
  obtain ⟨x', hx', hd, he⟩ := exists_hasDerivAt_of_field (hg _ h3) hκ (ha _ h3) (hD _ h3)
    (hγ.mdifferentiableAt (by simp)) (heq s hs) h4
  refine ⟨h3, h4, hd.congr_of_eventuallyEq ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : Y → ℂ, ∀ᶠ w in 𝓝 (x s), F (g w) = w :=
    ⟨_, (hg _ h3).localInverse_eventuallyEq_left⟩
  filter_upwards [h2, he, h1.continuousAt.eventually hF, hd.continuousAt.eventually (hx' ▸ hF)]
    with r h5 h6 h7 h8
  exact h7.symm.trans ((congrArg F (h5.symm.trans h6.symm)).trans h8)

/-- Near each of its points an orbit of the Liouville field has one direction or none. -/
theorem eventually_hasDirection_or (hB : B.IsLiouville lam) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    {a b u : ℝ} (hu : u ∈ Icc a b) (h0 : 0 ≤ B.height (γ u))
    (heq : ∀ s ∈ Icc a b, ∀ w : TangentSpace (𝓡 2) (γ s), Manifold.extDeriv (𝓡 2) lam (γ s)
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ), w] = c * lam (γ s) ![w]) :
    (∀ᶠ s in 𝓝[Icc a b] u, ∀ y v, ¬HasDirection B (γ s) y v) ∨
      ∃ y v, ∀ᶠ s in 𝓝[Icc a b] u, HasDirection B (γ s) y (v * Real.exp (c * s)) := by
  rcases B.exists_eq_of_nonneg h0 with ⟨ζ, hζ, h⟩ | ⟨i, z, hz, hcos, h⟩
  · -- in the disc
    obtain ⟨x, rfl, -, hx⟩ := exists_eventually_hasDerivAt (X := fun ζ => (1 / 2 : ℝ) * ζ) two_pos
      (isOpen_lt continuous_normSq continuous_const : IsOpen {ζ | normSq ζ < 9 / 2})
      (fun z hz => B.isLocalDiffeomorphAt_disc z (by linarith [mem_ofPred.1 hz]))
      (fun z hz v => (hB.apply_disc z (le_of_lt hz) v).trans (by
        rw [re_ofReal_mul, im_ofReal_mul]; ring))
      (fun z hz => hB.extDeriv_disc hz) hγ heq hζ h
    have hexp : ∀ᶠ s in 𝓝[Icc a b] u, x s - Real.exp (c / 2 * (s - u)) • x u = 0 := by
      refine eventually_eq_zero_of_norm_deriv_le (K := |c / 2|)
        (f' := fun s => (c / 2) • (x s - Real.exp (c / 2 * (s - u)) • x u)) hu ?_ (by simp)
      filter_upwards [hx] with s hs
      refine ⟨(hs.2.2.sub ((((hasDerivAt_id s).sub_const u).const_mul
        (c / 2)).exp.smul_const _)).congr_deriv ?_, (norm_smul _ _).le⟩
      simp only [real_smul, id_eq]
      push_cast
      ring
    rcases eq_or_ne (x u) 0 with h' | h'
    · left
      filter_upwards [hx, hexp] with s hs hs' y v hd
      rw [h', smul_zero, sub_zero] at hs'
      rw [← hs.2.1, hs'] at hd
      exact not_hasDirection_disc hd
    · refine Or.inr ⟨(x u).arg, normSq (x u) * Real.exp (-(c * u)), ?_⟩
      filter_upwards [hx, hexp] with s hs hs'
      have hxs := (sub_eq_zero.1 hs').trans (real_smul ..)
      have hd := hasDirection_disc (B := B) (ζ := x s)
        (by rw [hxs]; exact mul_ne_zero (by simp) h') hs.1
      rwa [hs.2.1, hxs, arg_real_mul _ (Real.exp_pos _), map_mul, normSq_ofReal, ← Real.exp_add,
        show c / 2 * (s - u) + c / 2 * (s - u) = -(c * u) + c * s by ring, Real.exp_add, mul_comm,
        ← mul_assoc] at hd
  · -- in a band
    obtain ⟨x, rfl, hxc, hx⟩ := exists_eventually_hasDerivAt
      (X := fun z => ⟨5 * deriv saddleProfile z.im * z.re, -spread z.im⟩) one_pos
      ((isOpen_band d).inter (isOpen_lt continuous_const
        (Real.continuous_cos.comp (continuous_const.mul continuous_re))) :
          IsOpen (band d ∩ {z | -1 / 2 < Real.cos (2 * d * z.re)}))
      (fun z hz => B.isLocalDiffeomorphAt_strip i z hz.1)
      (fun z hz v => (hB.apply_strip i z hz.1 hz.2 v).trans (by simp only [spread]; ring))
      (fun z hz u v => (hB.extDeriv_strip i hz.1 hz.2 u v).trans (one_mul _).symm) hγ heq
      ⟨hz, hcos⟩ h
    by_cases h' : (x u).im = 0
    · left
      obtain ⟨K, t, ht, hK⟩ := (contDiff_spread.contDiffAt.of_le (m := 1)
        (by simp)).exists_lipschitzOnWith (x := (0 : ℝ))
      have him : ∀ᶠ s in 𝓝[Icc a b] u, (x s).im = 0 := by
        refine eventually_eq_zero_of_norm_deriv_le (K := |c| * K)
          (f' := fun s => c * -spread (x s).im) hu ?_ h'
        filter_upwards [hx, hxc.continuousWithinAt.eventually (continuous_im.continuousAt.eventually
          (h' ▸ ht : ∀ᶠ r in 𝓝 (x u).im, r ∈ t))] with s hs hst
        refine ⟨(imCLM.hasFDerivAt.comp_hasDerivAt s hs.2.2).congr_deriv (im_ofReal_mul _ _), ?_⟩
        have := hK.norm_sub_le hst (mem_of_mem_nhds ht)
        rw [spread_zero, sub_zero, sub_zero] at this
        rw [norm_mul, norm_neg, mul_assoc]
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      filter_upwards [hx, him] with s hs hs' y v hd
      rw [← hs.2.1] at hd
      exact not_hasDirection_strip hs.1.1 hs' hd
    · right
      -- the coordinates of the end
      obtain ⟨p, hp⟩ : ∃ p, 0 < ((sideSign p : ℂ) * x u).im := by
        rcases lt_or_gt_of_ne h' with h | h
        · exact ⟨false, by simpa [sideSign] using h⟩
        · exact ⟨true, by simpa [sideSign] using h⟩
      set w : ℝ → ℂ := fun s => (sideSign p : ℂ) * x s with hw
      have hwc : ContinuousAt w u := continuousAt_const.mul hxc
      have hev : ∀ᶠ s in 𝓝[Icc a b] u, w s ∈ band d ∧ 0 < (w s).im ∧
          γ s = B.disc (endMap d (e (i, p)) (w s)) ∧
          HasDerivAt w (c * ⟨5 * deriv saddleProfile (w s).im * (w s).re, -spread (w s).im⟩) s := by
        filter_upwards [hx, hwc.continuousWithinAt.eventually (continuous_im.continuousAt.eventually
          (lt_mem_nhds hp))] with s hs hs0
        have hmem : w s ∈ band d := by
          cases p
          · simpa [hw, sideSign] using neg_mem_band hs.1.1
          · simpa [hw, sideSign] using hs.1.1
        refine ⟨hmem, hs0, ?_, (hs.2.2.const_mul (sideSign p : ℂ)).congr_deriv ?_⟩
        · rw [B.disc_endMap (i, p) hmem hs0, hw, ← mul_assoc, ← ofReal_mul, sideSign_mul_self,
            ofReal_one, one_mul, hs.2.1]
        · refine Complex.ext ?_ ?_
          · cases p <;> simp [hw, sideSign, deriv_saddleProfile_neg]
          · cases p <;> simp [hw, sideSign, spread, saddleProfile_neg]
            ring
      have h5 : ∀ {s}, w s ∈ band d → (w s).im < 5 := fun h => by linarith [(abs_lt.1 h.2).2]
      have hdir : ∀ᶠ s in 𝓝[Icc a b] u,
          contraction (w s).im * (w s).re - contraction (w u).im * (w u).re = 0 := by
        refine eventually_eq_zero_of_norm_deriv_le (K := 0) (f' := fun _ => 0) hu
          (hev.mono fun s ⟨h1, h2, _, h3⟩ => ⟨?_, by simp⟩) (sub_self _)
        refine (((((hasDerivAt_contraction h2 (h5 h1)).comp s
          (imCLM.hasFDerivAt.comp_hasDerivAt s h3)).mul
            (reCLM.hasFDerivAt.comp_hasDerivAt s h3))).sub_const _).congr_deriv ?_
        simp [contraction]
        ring
      have hsize : ∀ᶠ s in 𝓝[Icc a b] u,
          exitSize (w s).im - exitSize (w u).im * Real.exp (c * (s - u)) = 0 := by
        refine eventually_eq_zero_of_norm_deriv_le (K := |c|)
          (f' := fun s => c * (exitSize (w s).im - exitSize (w u).im * Real.exp (c * (s - u)))) hu
          (hev.mono fun s ⟨h1, h2, _, h3⟩ => ⟨?_, (norm_mul _ _).le⟩) (by simp)
        refine (((hasDerivAt_exitSize h2 (h5 h1)).comp s
          (imCLM.hasFDerivAt.comp_hasDerivAt s h3)).sub
            ((((hasDerivAt_id s).sub_const u).const_mul c).exp.const_mul _)).congr_deriv ?_
        have := spread_pos h2 (h5 h1)
        simp
        field_simp
      refine ⟨Real.pi * e (i, p) / d + contraction (w u).im * (w u).re,
        exitSize (w u).im * Real.exp (-(c * u)), ?_⟩
      filter_upwards [hev, hdir, hsize] with s ⟨h1, h2, h3, _⟩ h4 h6
      refine ⟨e (i, p), w s, ⟨h2, h5 h1⟩, fun _ => h1.1, h3.symm, by rw [sub_eq_zero.1 h4], ?_⟩
      rw [sub_eq_zero.1 h6, mul_assoc, ← Real.exp_add]
      ring_nf

/-- **The orbits of the Liouville field have constant directions**, and their sizes grow
exponentially. -/
theorem exists_hasDirection_of_field (hB : B.IsLiouville lam) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ)
    {b : ℝ} (hb : 0 ≤ b) (h0 : ∀ s ∈ Icc 0 b, 0 ≤ B.height (γ s))
    (heq : ∀ s ∈ Icc 0 b, ∀ w : TangentSpace (𝓡 2) (γ s), Manifold.extDeriv (𝓡 2) lam (γ s)
      ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ s (1 : ℝ), w] = c * lam (γ s) ![w]) {y v : ℝ}
    (hd : HasDirection B (γ 0) y v) :
    ∃ y' : ℝ, (y : Real.Angle) = y' ∧ HasDirection B (γ b) y' (v * Real.exp (c * b)) := by
  refine (isPreconnected_Icc.induction₂ (fun s t : ℝ =>
    (∃ y' : ℝ, (y : Real.Angle) = y' ∧ HasDirection B (γ s) y' (v * Real.exp (c * s))) ↔
      ∃ y' : ℝ, (y : Real.Angle) = y' ∧ HasDirection B (γ t) y' (v * Real.exp (c * t)))
    (fun s hs => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) (left_mem_Icc.2 hb)
    (right_mem_Icc.2 hb)).1 ⟨y, rfl, by simpa using hd⟩
  rcases eventually_hasDirection_or hB hγ hs (h0 s hs) heq with h | ⟨y₀, v₀, h⟩
  · filter_upwards [h] with t ht
    exact iff_of_false (fun ⟨y', _, h'⟩ => h.self_of_nhdsWithin hs _ _ h')
      fun ⟨y', _, h'⟩ => ht _ _ h'
  · have key : ∀ {t}, HasDirection B (γ t) y₀ (v₀ * Real.exp (c * t)) →
        ((∃ y' : ℝ, (y : Real.Angle) = y' ∧ HasDirection B (γ t) y' (v * Real.exp (c * t))) ↔
          (y : Real.Angle) = y₀ ∧ v = v₀) := fun {t} ht =>
      ⟨fun ⟨y', hy, h'⟩ => ⟨hy.trans (h'.unique ht).1,
        mul_right_cancel₀ (Real.exp_pos _).ne' (h'.unique ht).2⟩, fun ⟨hy, h'⟩ => ⟨y₀, hy, h' ▸ ht⟩⟩
    filter_upwards [h] with t ht
    rw [key (h.self_of_nhdsWithin hs), key ht]

end FurtherProofs.ContactClass

/-
Normal charts of arcs of a side which bound singular half discs with their shadows.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ChordChart
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.ChordNullDisc
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PushedHalfDisc
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ChordDisc
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.NormalChartThicken
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.ShadowSquash

/-!
# Existence of normal charts

An arc of a side which stands on collar lines at its ends and bounds, with a segment of a
parametrisation of the surface, a singular half disc meeting it only in the upper edge has a
normal chart inside every open set containing the half disc.  A chart about a circle made of the
arc and an arch of the collar and the loop theorem give an embedded disc in the chord model, which
is a half plane over the shadow after a change of coordinates, and this is thickened.

## Main results

* `FloerAnalysis.MOV.exists_normalChart`: normal charts exist.
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis.MOV

@[reducible] private def E2 := EuclideanSpace ℝ (Fin 2)

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- A point of the unit circle at height at most `s` is in the lower arc. -/
private theorem exists_arcAngle {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {z : ℂ} (hz : ‖z‖ = 1)
    (him : z.im ≤ s) :
    ∃ θ ∈ Icc (π - Real.arcsin s) (2 * π + Real.arcsin s), Complex.exp (θ * Complex.I) = z := by
  have he : Complex.exp (z.arg * Complex.I) = z := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this
  have he' : Complex.exp (((z.arg + 2 * π : ℝ) : ℂ) * Complex.I) = z := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, he]
  have hsin : Real.sin z.arg = z.im := by rw [Complex.sin_arg, hz, div_one]
  have ha := Complex.arg_le_pi z
  have ha' := Complex.neg_pi_lt_arg z
  have hπ := Real.pi_pos
  have h0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.2 hs
  have hh : Real.arcsin s ≤ π / 2 := Real.arcsin_le_pi_div_two s
  rcases le_or_gt z.arg (π / 2) with h | h
  · refine ⟨z.arg + 2 * π, ⟨by linarith, ?_⟩, he'⟩
    by_contra hlt
    push Not at hlt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) h
      (show Real.arcsin s < z.arg by linarith)
    rw [hsin, Real.sin_arcsin (by linarith) hs1] at this
    linarith
  · refine ⟨z.arg, ⟨?_, by linarith⟩, he⟩
    by_contra hlt
    push Not at hlt
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith)
      (show π - z.arg ≤ π / 2 by linarith) (show Real.arcsin s < π - z.arg by linarith)
    rw [Real.sin_pi_sub, hsin, Real.sin_arcsin (by linarith) hs1] at this
    linarith

/-- The ends of the lower arc at height `s`. -/
private theorem exp_arcEnds {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    Complex.exp (((π - Real.arcsin s : ℝ) : ℂ) * Complex.I) = ⟨-√(1 - s ^ 2), s⟩ ∧
      Complex.exp (((2 * π + Real.arcsin s : ℝ) : ℂ) * Complex.I) = ⟨√(1 - s ^ 2), s⟩ := by
  have hsin := Real.sin_arcsin (by linarith : -1 ≤ s) hs1
  have hcos := Real.cos_arcsin s
  constructor <;> apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, hcos]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub, hsin]
  · rw [Complex.exp_ofReal_mul_I_re, add_comm, Real.cos_add_two_pi, hcos]
  · rw [Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_two_pi, hsin]

variable {M : Type} [TopologicalSpace M] [T2Space M]

/-- The lower arc at a smaller height, read in the parameter of the arc. -/
private theorem exists_arcParameter {α : ℝ → M} (hα : ContinuousOn α (Icc (-1) 1))
    (hαi : InjOn α (Icc (-1) 1)) {g : E3 → M} {s s' d : ℝ} (hs' : 0 ≤ s') (hss : s' ≤ s)
    (hs : s ≤ 1 / 4) (hd : d ∈ Ioo (0 : ℝ) 1)
    (hgc : ContinuousOn (fun z : ℂ => g (planePoint z)) (sphere 0 1))
    (hgi : InjOn (fun z : ℂ => g (planePoint z)) (sphere 0 1))
    (harc : (fun t : ℝ => g (planePoint (Complex.exp (t * Complex.I)))) ''
      Icc (π - Real.arcsin s) (2 * π + Real.arcsin s) = α '' Icc (-1) 1)
    (hl : g (planePoint ⟨-√(1 - s' ^ 2), s'⟩) = α (-1 + d))
    (hr : g (planePoint ⟨√(1 - s' ^ 2), s'⟩) = α (1 - d)) :
    ∃ ξ : ℝ → ℝ, ContinuousOn ξ (Icc (-1) 1) ∧ MapsTo ξ (Icc (-1) 1) (Icc (-1) 1) ∧
      ξ (-1) = -1 ∧ ξ 1 = 1 ∧ ∀ x ∈ Icc (-1 : ℝ) 1, α (ξ x * (1 - d)) =
        g (planePoint (Complex.exp ((((1 - x) / 2 * (π - Real.arcsin s') +
          (1 + x) / 2 * (2 * π + Real.arcsin s') : ℝ) : ℂ) * Complex.I))) := by
  set γ : ℝ → M := fun t => g (planePoint (Complex.exp (t * Complex.I)))
  set J := Icc (π - Real.arcsin s) (2 * π + Real.arcsin s)
  set inv : M → ℝ := invFunOn α (Icc (-1) 1)
  have hinv : ∀ y ∈ α '' Icc (-1) 1, inv y ∈ Icc (-1) 1 ∧ α (inv y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hinvα : ∀ t ∈ Icc (-1 : ℝ) 1, inv (α t) = t := fun t ht => by
    obtain ⟨h1, h2⟩ := hinv _ (mem_image_of_mem α ht)
    exact hαi h1 ht h2
  have hinvc : ContinuousOn inv (α '' Icc (-1) 1) := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨α '' (Icc (-1) 1 ∩ C), ((isCompact_Icc.inter_right hC).image_of_continuousOn
      (hα.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyI⟩
      obtain ⟨h1, h2⟩ := hinv y hyI
      exact ⟨⟨inv y, ⟨h1, hy⟩, h2⟩, hyI⟩
    · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, hyI⟩
      exact ⟨show inv (α t) ∈ C by rwa [hinvα t ht], hyI⟩
  have hmem : ∀ t ∈ J, γ t ∈ α '' Icc (-1) 1 := fun t ht => harc ▸ mem_image_of_mem γ ht
  have hγc : ContinuousOn γ J := hgc.comp (Continuous.continuousOn (by fun_prop))
    fun t _ => by simp
  set h : ℝ → ℝ := inv ∘ γ
  have hh : ContinuousOn h J := hinvc.comp hγc hmem
  have hπ := Real.pi_pos
  have hasn : 0 ≤ Real.arcsin s' := Real.arcsin_nonneg.2 hs'
  have hmono : Real.arcsin s' ≤ Real.arcsin s := Real.monotone_arcsin hss
  have hlt : Real.arcsin s < π / 2 := Real.arcsin_lt_pi_div_two.2 (by linarith)
  have hsub : Icc (π - Real.arcsin s') (2 * π + Real.arcsin s') ⊆ J :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hhi : InjOn h J := fun a ha b hb e => by
    have h1 : γ a = γ b := by
      rw [← (hinv _ (hmem a ha)).2, ← (hinv _ (hmem b hb)).2]
      exact congrArg α e
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (hgi (show Complex.exp ((a : ℂ) * Complex.I) ∈ sphere 0 1 by simp)
        (show Complex.exp ((b : ℂ) * Complex.I) ∈ sphere 0 1 by simp) h1)
    have h2 : a = b + n * (2 * π) := by simpa using congrArg Complex.im hn
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by linarith)
    have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right (a := 2 * π) (by linarith) (by linarith)
    norm_cast at h3 h4
    obtain rfl : n = 0 := by omega
    simpa using h2
  have hends := exp_arcEnds hs' (by linarith : s' ≤ 1)
  have hd1 : (-1 + d) ∈ Icc (-1 : ℝ) 1 ∧ (1 - d) ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h1, h2⟩ := hd
    constructor <;> constructor <;> linarith
  have hl' : h (π - Real.arcsin s') = -1 + d := by
    show inv (g (planePoint _)) = _
    rw [hends.1, hl, hinvα _ hd1.1]
  have hr' : h (2 * π + Real.arcsin s') = 1 - d := by
    show inv (g (planePoint _)) = _
    rw [hends.2, hr, hinvα _ hd1.2]
  have hm := (hh.mono hsub).strictMonoOn_of_injOn_Icc (by linarith)
    (by rw [hl', hr']; linarith [hd.2]) (hhi.mono hsub)
  set θ : ℝ → ℝ := fun x =>
    (1 - x) / 2 * (π - Real.arcsin s') + (1 + x) / 2 * (2 * π + Real.arcsin s')
  have hθ : MapsTo θ (Icc (-1) 1) (Icc (π - Real.arcsin s') (2 * π + Real.arcsin s')) :=
    fun x hx => by constructor <;> simp only [θ] <;> nlinarith [hx.1, hx.2]
  have hd' : 0 < 1 - d := by linarith [hd.2]
  refine ⟨fun x => h (θ x) / (1 - d), ?_, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ((hh.mono hsub).comp (Continuous.continuousOn (by fun_prop)) hθ).div_const _
  · have hb := hθ hx
    have h1 := hm.monotoneOn (left_mem_Icc.2 (by linarith)) hb hb.1
    have h2 := hm.monotoneOn hb (right_mem_Icc.2 (by linarith)) hb.2
    rw [hl'] at h1
    rw [hr'] at h2
    constructor
    · rw [le_div_iff₀ hd']; linarith
    · rw [div_le_one hd']; exact h2
  · simp only [θ]
    rw [show (1 - -1 : ℝ) / 2 = 1 by norm_num, one_mul, show (1 + -1 : ℝ) / 2 = 0 by norm_num,
      zero_mul, add_zero, hl', div_eq_iff hd'.ne']
    ring
  · simp only [θ]
    rw [show (1 - 1 : ℝ) / 2 = 0 by norm_num, zero_mul, zero_add,
      show (1 + 1 : ℝ) / 2 = 1 by norm_num, one_mul, hr', div_self hd'.ne']
  · show α (h (θ x) / (1 - d) * (1 - d)) = γ (θ x)
    rw [div_mul_cancel₀ _ hd'.ne']
    exact (hinv _ (hmem _ (hsub (hθ hx)))).2

/-- The square of the norm of a point of the chord model over a point of the strip. -/
private theorem norm_sq_stretch {x w : ℝ} (hw : |w| ≤ 1 / 2) :
    ‖(⟨x / capStretch w, w⟩ : ℂ)‖ ^ 2 = x ^ 2 * (1 - w ^ 2) + w ^ 2 := by
  have h2 : w ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs w, abs_nonneg w]
  have h := capStretch_mul_sqrt hw
  rw [Complex.sq_norm, Complex.normSq_apply,
    show x / capStretch w = x * √(1 - w ^ 2) by
      rw [div_eq_iff (capStretch_pos w).ne', mul_assoc, mul_comm (√(1 - w ^ 2)), h, mul_one]]
  have h3 := Real.mul_self_sqrt (show 0 ≤ 1 - w ^ 2 by linarith)
  simp only
  linear_combination x ^ 2 * h3

variable [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S]
  [ChartedSpace E2 S]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace E2 S] in
/-- **The half plane of a disc of the chord model.** A disc which is the collar in the stretched
coordinates above the height `s - μ` and is inside under the chord is, after the changes of
coordinates, a half plane over the shadow which carries the profile onto the lower arc. -/
private theorem exists_halfPlane {A : Set M} {u : S × ℝ → M} {σ : E2 → S} {μ s c : ℝ}
    (hμ : 0 < μ) (hμ' : μ ≤ 1 / 4) (hs : 0 < s) (hs' : s ≤ 1 / 4) (hc : 0 < c) {Ψ : ℂ → M}
    (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ Ψ (ball 0 (1 + μ))) (hΨi : InjOn Ψ (ball 0 (1 + μ)))
    (hΨd : ∀ z ∈ ball (0 : ℂ) (1 + μ), Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Ψ z))
    (hband : ∀ z ∈ ball (0 : ℂ) (1 + μ), s - μ < z.im →
      Ψ z = u (σ !₂[z.re * capStretch z.im, 0], c * (z.im - s)))
    (hA : ∀ z ∈ ball (0 : ℂ) (1 + μ), z.im < s → Ψ z ∈ interior A) :
    ∃ (η : ℝ) (P : ℝ × ℝ → M) (W : Set (ℝ × ℝ)), 0 < η ∧ IsOpen W ∧
      Icc (-1 : ℝ) 1 ×ˢ Icc (-5 : ℝ) 0 ⊆ W ∧ ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ P W ∧
      (∀ p ∈ W, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) P p)) ∧ InjOn P W ∧
      (∀ p ∈ W, -η < p.2 → P p = u (σ !₂[p.1, 0], p.2)) ∧
      (∀ p ∈ W, p.2 ≤ -η → P p ∈ interior A) ∧
      P '' W ⊆ Ψ '' ball 0 (1 + μ) ∧
      (fun q : E3 => P (q 0, q 2)) '' arcProfile = Ψ '' {z | ‖z‖ = 1 ∧ z.im ≤ s} := by
  obtain ⟨Q, hQ, hQi, hQd, hQid, hQb, hQk⟩ :=
    exists_radialSquash (show 0 < 1 + μ / 2 by linarith) (show 1 + μ / 2 < 1 + μ by linarith)
  obtain ⟨φ, δ, hδ, hδ1, hφ, hφ', hφlo, hφhi⟩ := exists_chartHeight hs hs' hc
  have hφm : StrictMono φ := strictMono_of_deriv_pos hφ'
  have hφ0 : φ 0 = s := by rw [hφhi 0 ⟨by linarith, hc.le⟩, zero_div, add_zero]
  have hφ4 : φ (-4) = 0 := by rw [hφlo _ ⟨by norm_num, le_rfl⟩]; norm_num
  set Z : ℝ × ℝ → ℂ := fun p => ⟨p.1 / capStretch (φ p.2), φ p.2⟩
  set P : ℝ × ℝ → M := fun p => Ψ (Q (Z p))
  set e := min (μ / 2) (c / 4)
  have he : 0 < e := lt_min (by linarith) (by linarith)
  have heμ : e ≤ μ / 2 := min_le_left _ _
  have hec : e ≤ c / 4 := min_le_right _ _
  set η := min δ (c * μ / 2)
  have hη : 0 < η := lt_min hδ (by positivity)
  set W : Set (ℝ × ℝ) := Ioo (-1 - e) (1 + e) ×ˢ Ioo (-6) e
  have hQm : ∀ z, Q z ∈ ball (0 : ℂ) (1 + μ) := fun z => mem_ball_zero_iff.2 (hQb z)
  have hhigh : ∀ p ∈ W, -4 ≤ p.2 → |φ p.2| ≤ 1 / 2 ∧ 0 ≤ φ p.2 ∧ Q (Z p) = Z p := by
    intro p hp h4
    have hh : φ p.2 ≤ 1 / 2 := by
      refine (hφm.monotone hp.2.2.le).trans ?_
      rw [hφhi e ⟨by linarith, by linarith⟩]
      have : e / c ≤ 1 / 4 := by rw [div_le_iff₀ hc]; linarith
      linarith
    have h0 : 0 ≤ φ p.2 := hφ4 ▸ hφm.monotone h4
    have hw : |φ p.2| ≤ 1 / 2 := by rwa [abs_of_nonneg h0]
    refine ⟨hw, h0, hQid _ ((pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 ?_)⟩
    rw [norm_sq_stretch hw]
    have hx : p.1 ^ 2 ≤ (1 + μ / 2) ^ 2 :=
      sq_le_sq' (by linarith [hp.1.1]) (by linarith [hp.1.2])
    have hw2 : φ p.2 ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hw2),
      mul_nonneg (sq_nonneg (φ p.2)) (show 0 ≤ (1 + μ / 2) ^ 2 - 1 by nlinarith)]
  have hZc : ContDiff ℝ ∞ Z :=
    Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_fst.div (contDiff_capStretch.comp (hφ.comp contDiff_snd))
        fun p => (capStretch_pos _).ne').prodMk (hφ.comp contDiff_snd))
  have hZd : ∀ p, Injective (fderiv ℝ Z p) := fun p =>
    (injective_iff_map_eq_zero _).2 fun v hv => by
      have him := ((Complex.imCLM.hasFDerivAt).comp p (hZc.differentiable (by simp) p).hasFDerivAt)
        |>.unique (((hφ.differentiable (by simp) p.2).hasDerivAt).comp_hasFDerivAt p
          hasFDerivAt_snd)
      have h2 : v.2 = 0 := by
        have := DFunLike.congr_fun him v
        simpa [hv, (hφ' p.2).ne'] using this.symm
      have h1 : HasDerivAt (fun t : ℝ => (Z (p.1 + t, p.2)).re) (1 / capStretch (φ p.2)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add p.1).div_const (capStretch (φ p.2))
      have h3 : HasDerivAt (fun t : ℝ => (Z (p.1 + t, p.2)).re) (fderiv ℝ Z p (1, 0)).re 0 :=
        (Complex.reCLM.hasFDerivAt.comp p (hZc.differentiable (by simp) p).hasFDerivAt
          ).comp_hasDerivAt_of_eq 0
          (((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const 0 p.2)) (by simp)
      have he : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [h2]
      rw [he, map_smul, smul_eq_zero] at hv
      rcases hv with hv | hv
      · rw [he, hv, zero_smul]
      · have := h3.unique h1
        rw [hv, Complex.zero_re] at this
        exact absurd this.symm (one_div_pos.2 (capStretch_pos _)).ne'
  have hsm : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ P p := fun p =>
    (hΨ.contMDiffAt (isOpen_ball.mem_nhds (hQm _))).comp p
      ((hQ.comp hZc).contMDiff.contMDiffAt)
  refine ⟨η, P, W, hη, isOpen_Ioo.prod isOpen_Ioo,
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith)) (Icc_subset_Ioo (by norm_num) he),
    fun p _ => (hsm p).contMDiffWithinAt, fun p _ => ?_, ?_, fun p hp hz => ?_, fun p hp hz => ?_,
    image_subset_iff.2 fun p _ => ⟨_, hQm (Z p), rfl⟩, ?_⟩
  · have hd := mfderiv_comp p ((hΨ.contMDiffAt (isOpen_ball.mem_nhds (hQm (Z p)))).mdifferentiableAt
      (by simp)) ((hQ.comp hZc).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    rw [show P = Ψ ∘ (Q ∘ Z) from rfl, hd]
    refine (hΨd _ (hQm _)).comp ?_
    rw [mfderiv_eq_fderiv, fderiv_comp p (hQ.differentiable (by simp) _)
      (hZc.differentiable (by simp) p)]
    exact (hQd _).comp (hZd p)
  · intro p _ q _ h
    have hZ := hQi (hΨi (hQm _) (hQm _) h)
    have h2 : p.2 = q.2 := hφm.injective (congrArg Complex.im hZ)
    have h1 := congrArg Complex.re hZ
    simp only [Z, h2, div_left_inj' (capStretch_pos _).ne'] at h1
    exact Prod.ext h1 h2
  · have hδ4 : -4 ≤ p.2 := by
      linarith [min_le_left δ (c * μ / 2)]
    obtain ⟨hw, -, hQ'⟩ := hhigh p hp hδ4
    have hφp : φ p.2 = s + p.2 / c :=
      hφhi _ ⟨by linarith [min_le_left δ (c * μ / 2)], by linarith [hp.2.2]⟩
    have hb := hQm (Z p)
    rw [hQ'] at hb
    show Ψ (Q (Z p)) = _
    rw [hQ', hband _ hb ?_]
    · simp only [Z, div_mul_cancel₀ _ (capStretch_pos _).ne', hφp, add_sub_cancel_left]
      rw [mul_div_cancel₀ _ hc.ne']
    · show s - μ < φ p.2
      have : -(μ / 2) ≤ p.2 / c := by
        rw [le_div_iff₀ hc]; linarith [min_le_right δ (c * μ / 2)]
      linarith
  · have hlt : φ p.2 < s := hφ0 ▸ hφm (show p.2 < 0 by linarith)
    refine hA _ (hQm _) ?_
    rcases le_or_gt (φ p.2) 0 with hw | hw
    · obtain ⟨k, hk, hk'⟩ := hQk (Z p)
      rw [hk', Complex.smul_im, smul_eq_mul]
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hk.le hw) hs
    · have h4 : -4 ≤ p.2 := (hφm.lt_iff_lt.1 (hφ4 ▸ hw)).le
      rw [(hhigh p hp h4).2.2]
      exact hlt
  · have hcirc : ∀ z : ℂ, ‖z‖ = 1 → Q z = z := fun z hz => hQid z (by linarith)
    apply subset_antisymm
    · rintro _ ⟨q, hq, rfl⟩
      suffices h : ‖Z (q 0, q 2)‖ = 1 ∧ φ (q 2) ≤ s by
        exact ⟨Z (q 0, q 2), ⟨h.1, h.2⟩, congrArg Ψ (hcirc _ h.1).symm⟩
      have hz0 : q 2 ≤ 0 := (bounds_of_mem_arcProfile hq).2.2.2
      have hle : φ (q 2) ≤ s := hφ0 ▸ hφm.monotone hz0
      refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_, hle⟩
      obtain ⟨-, ⟨hx, h4, -⟩ | ⟨h4, heq⟩⟩ := hq
      · have h0 : 0 ≤ φ (q 2) := hφ4 ▸ hφm.monotone h4
        rw [norm_sq_stretch (by rw [abs_of_nonneg h0]; linarith), ← sq_abs (q 0), hx]
        ring
      · have h5 : -8 ≤ q 2 := by
          nlinarith [sq_nonneg (q 0 / capStretch (q 2 + 4))]
        simp only [Z, Complex.sq_norm, Complex.normSq_apply, ← sq, hφlo _ ⟨h5, h4⟩]
        exact heq
    · rintro _ ⟨z, ⟨hz, him⟩, rfl⟩
      have hb : |z.im| ≤ 1 := hz ▸ Complex.abs_im_le_norm z
      have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
        rw [sq, sq, ← Complex.normSq_apply, ← Complex.sq_norm, hz, one_pow]
      suffices h : ∃ q ∈ arcProfile, Z (q 0, q 2) = z by
        obtain ⟨q, hq, hqz⟩ := h
        exact ⟨q, hq, by show Ψ (Q (Z (q 0, q 2))) = Ψ z; rw [hqz, hcirc _ hz]⟩
      rcases le_or_gt z.im 0 with h0 | h0
      · refine ⟨!₂[z.re * capStretch z.im, 0, z.im - 4], ⟨by simp,
          .inr ⟨by simp; linarith, ?_⟩⟩, ?_⟩
        · simp [mul_div_cancel_right₀ _ (capStretch_pos _).ne', hsq]
        · have hφz : φ (z.im - 4) = z.im := by
            rw [hφlo _ ⟨by linarith [(abs_le.1 hb).1], by linarith⟩]; ring
          refine Complex.ext ?_ ?_ <;>
            simp [Z, hφz, mul_div_cancel_right₀ _ (capStretch_pos _).ne']
      · obtain ⟨t, ht, hφt⟩ := intermediate_value_Icc (show (-4 : ℝ) ≤ 0 by norm_num)
          hφ.continuous.continuousOn (show z.im ∈ Icc (φ (-4)) (φ 0) by
            rw [hφ4, hφ0]; exact ⟨h0.le, him⟩)
        refine ⟨!₂[z.re * capStretch z.im, 0, t], ⟨by simp, .inl ⟨?_, by simpa using ht⟩⟩, ?_⟩
        · have hre : |z.re| = √(1 - z.im ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
          simp only [Matrix.cons_val_zero]
          rw [abs_mul, abs_of_pos (capStretch_pos _), hre, mul_comm,
            capStretch_mul_sqrt (abs_le.2 ⟨by linarith, by linarith⟩)]
        · refine Complex.ext ?_ ?_ <;>
            simp [Z, hφt, mul_div_cancel_right₀ _ (capStretch_pos _).ne']

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A chart of the manifold, read in an open submanifold where its values lie there. -/
private theorem exists_opensChart (V : TopologicalSpace.Opens M)
    (g : OpenPartialHomeomorph E3 M) (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target) (hne : Nonempty V) :
    ∃ gV : OpenPartialHomeomorph E3 V, gV.source = g.source ∩ g ⁻¹' V ∧
      (∀ p ∈ gV.source, (gV p : M) = g p) ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ gV gV.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ gV.symm gV.target := by
  set e := V.openPartialHomeomorphSubtypeCoe hne
  have het : e.target = V := TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target ..
  set gV := g.trans e.symm
  have hsrc : gV.source = g.source ∩ g ⁻¹' V := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, het]
  have hval : ∀ p ∈ gV.source, (gV p : M) = g p := fun p hp => e.right_inv hp.2
  refine ⟨gV, hsrc, hval, fun p hp => ?_, fun y hy => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ((ContMDiffAt.subtypeVal_comp_iff V gV p).1 ?_)
    refine (hg.contMDiffAt (g.open_source.mem_nhds hp.1)).congr_of_eventuallyEq ?_
    filter_upwards [gV.open_source.mem_nhds hp] with x hx
    exact hval x hx
  · exact ((hg'.contMDiffAt (g.open_target.mem_nhds hy.2)).comp y
      contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt

/-- The embedded disc of the chord model inside the open submanifold: a chart about the circle,
the fill of the lower arc by the pushed half disc and the loop theorem. -/
private theorem exists_chordDisc {V : TopologicalSpace.Opens M} {g : OpenPartialHomeomorph E3 M}
    {τ s : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 8) (hs : 0 < s) (hs' : s ≤ 1 / 4)
    (hsub : chordDomain τ ⊆ g.source) (hg : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g g.source)
    (hg' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ g.symm g.target) (hgV : g '' chordDomain τ ⊆ V) {D : M → ℝ}
    (hD : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ D)
    (hDg : ∀ p ∈ chordDomain τ, D (g p) = chordHeight s (p 1))
    (hDreg : ∀ x, 0 < D x → D x < 1 / 2 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D x ≠ 0)
    {α : ℝ → M} {A : Set M} (hDA : ∀ x, 0 < D x ↔ x ∈ interior A)
    (harc : (fun t : ℝ => g (planePoint (Complex.exp (t * Complex.I)))) ''
      Icc (π - Real.arcsin s) (2 * π + Real.arcsin s) = α '' Icc (-1) 1)
    (hα : ContinuousOn α (Icc (-1) 1)) (hαi : InjOn α (Icc (-1) 1))
    {s' d : ℝ} (hs'0 : 0 < s') (hs's : s' < s) (hd : d ∈ Ioo (0 : ℝ) 1) {G : ℝ × ℝ → M}
    (hG : ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1))
    (hGV : MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) (↑V ∩ interior A))
    (hl : g (planePoint ⟨-√(1 - s' ^ 2), s'⟩) = α (-1 + d))
    (hr : g (planePoint ⟨√(1 - s' ^ 2), s'⟩) = α (1 - d))
    (hG0 : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 0) = α (x * (1 - d)))
    (hG1 : ∀ x ∈ Icc (-1 : ℝ) 1,
      G (x, 1) = g (planePoint (x * √(1 - s' ^ 2) + s' * Complex.I)))
    (hGe : ∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = G (-1, 0) ∧ G (1, t) = G (1, 0))
    (hGα : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, G (x, t) ∉ α '' Icc (-1) 1) :
    ∃ (μ : ℝ) (Ψ : ℂ → M), 0 < μ ∧ μ < τ / 2 ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ Ψ (ball 0 (1 + μ)) ∧ InjOn Ψ (ball 0 (1 + μ)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 + μ), Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) Ψ z)) ∧
      Ψ '' ball 0 (1 + μ) ⊆ V ∧
      (∀ z ∈ ball (0 : ℂ) (1 + μ), s - μ < z.im →
        planePoint z ∈ chordDomain τ ∧ Ψ z = g (planePoint z)) ∧
      (∀ z : ℂ, ‖z‖ = 1 → Ψ z = g (planePoint z)) ∧
      ∀ z ∈ ball (0 : ℂ) (1 + μ), z.im < s → Ψ z ∈ interior A := by
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → planePoint z ∈ chordDomain τ := fun z hz => .inl (by
    show ‖tubeVec (planePoint z)‖ < τ
    rw [norm_tubeVec_planePoint, hz]; simpa using hτ)
  have hgc : ContinuousOn (fun z : ℂ => g (planePoint z)) (sphere 0 1) :=
    g.continuousOn.comp contDiff_planePoint.continuous.continuousOn
      fun z hz => hsub (hcirc z (mem_sphere_zero_iff_norm.1 hz))
  have hgi : InjOn (fun z : ℂ => g (planePoint z)) (sphere 0 1) := fun z hz w hw h => by
    have := g.injOn (hsub (hcirc z (mem_sphere_zero_iff_norm.1 hz)))
      (hsub (hcirc w (mem_sphere_zero_iff_norm.1 hw))) h
    exact Complex.ext (by simpa [planePoint] using congrArg (fun q : E3 => q 0) this)
      (by simpa [planePoint] using congrArg (fun q : E3 => q 1) this)
  obtain ⟨ξ, hξ, hξI, hξl, hξr, hξα⟩ :=
    exists_arcParameter hα hαi hs'0.le hs's.le hs' hd hgc hgi harc hl hr
  -- the fill of the lower arc
  set k : ℝ × ℝ → ℝ × ℝ := fun q => ((1 - q.2) * ξ q.1 + q.2 * q.1, q.2)
  have hk : MapsTo k (Icc (-1) 1 ×ˢ Icc 0 1) (Icc (-1) 1 ×ˢ Icc 0 1) := fun q hq => by
    obtain ⟨h1, h2⟩ := hξI hq.1
    refine ⟨?_, hq.2⟩
    constructor <;> nlinarith [hq.1.1, hq.1.2, hq.2.1, hq.2.2]
  have hkc : ContinuousOn k (Icc (-1) 1 ×ˢ Icc 0 1) :=
    ((((continuous_const.sub continuous_snd).continuousOn).mul
      (hξ.comp continuous_fst.continuousOn fun q hq => hq.1)).add
        (continuous_snd.mul continuous_fst).continuousOn).prodMk continuous_snd.continuousOn
  have hne : Nonempty V := ⟨⟨_, hgV (mem_image_of_mem g (hcirc 1 norm_one))⟩⟩
  obtain ⟨gV, hgVs, hgVv, hgVd, hgVd'⟩ := exists_opensChart V g hg hg' hne
  have hsubV : chordDomain τ ⊆ gV.source := fun p hp =>
    hgVs.ge ⟨hsub hp, hgV (mem_image_of_mem g hp)⟩
  classical
  set GV : ℝ × ℝ → V := fun q => if h : G (k q) ∈ V then ⟨G (k q), h⟩ else hne.some
  have hGVval : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (GV q : M) = G (k q) := fun q hq => by
    simp only [GV, dif_pos (show G (k q) ∈ V from (hGV (hk hq)).1)]
  have hGVc : ContinuousOn GV (Icc (-1) 1 ×ˢ Icc 0 1) :=
    (IsEmbedding.subtypeVal.continuousOn_iff).2 ((hG.comp hkc hk).congr hGVval)
  set DV : V → ℝ := fun x => D x
  have hDV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ DV := hD.comp contMDiff_subtype_val
  have hDVg : ∀ p ∈ chordDomain τ, DV (gV p) = chordHeight s (p 1) := fun p hp => by
    show D (gV p : M) = _
    rw [hgVv p (hsubV hp), hDg p hp]
  have hoff : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 →
      GV (x, t) ≠ gV (planePoint z) := fun x hx t ht z hz h => by
    have hq : (x, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨hx.1.le, hx.2.le⟩, ht.1.le, ht.2⟩
    have h' : G (k (x, t)) = g (planePoint z) := by
      rw [← hGVval _ hq, h, hgVv _ (hsubV (hcirc z hz))]
    rcases le_or_gt z.im s with him | him
    · obtain ⟨θ, hθ, rfl⟩ := exists_arcAngle hs.le (by linarith) hz him
      refine hGα _ ?_ t ht (show G (k (x, t)) ∈ α '' Icc (-1) 1 from
        h' ▸ harc ▸ mem_image_of_mem _ hθ)
      obtain ⟨h1, h2⟩ := hξI hq.1
      constructor <;> nlinarith [hx.1, hx.2, ht.1, ht.2]
    · have hpos := (hDA _).2 (hGV (hk hq)).2
      rw [h', hDg _ (hcirc z hz), chordHeight_pos_iff hs] at hpos
      exact absurd (show z.im < s by simpa [planePoint] using hpos) (not_lt.2 him.le)
  have hQ0 : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (x, t) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun x hx t ht => ⟨hx, ht⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨g', τ', F, hτ'0, hττ, hsub', hg'd, hg'd', hsame, hsame', -, hD'g, hFc, hF, hF1⟩ :=
    exists_twist_nullDisc (g := gV) hτ hτ' hs hs' hsubV hgVd hgVd' (D := DV)
      (fun p hp => by rw [hDVg p hp]; exact chordHeight_pos_iff hs) hs'0 hs's (G := GV) hGVc
      (fun q hq => by show 0 < D (GV q : M); rw [hGVval q hq]; exact (hDA _).2 (hGV (hk hq)).2)
      (fun x hx => Subtype.ext (by
        rw [hGVval _ (hQ0 x hx 0 h01.1), hgVv _ (hsubV (hcirc _ (Complex.norm_exp_ofReal_mul_I _))),
          ← hξα x hx, ← hG0 _ (hξI hx)]
        simp [k]))
      (fun x hx => Subtype.ext (by
        rw [hGVval _ (hQ0 x hx 1 h01.2),
          show k (x, 1) = (x, 1) by simp [k], hG1 x hx, hgVv _ (hsubV (.inr ⟨?_, ?_, ?_⟩))]
        · have h1 : √(1 - s' ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
          simp [planePoint, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          nlinarith [abs_le.2 (show -1 ≤ x ∧ x ≤ 1 from hx), abs_nonneg x,
            Real.sqrt_nonneg (1 - s' ^ 2)]
        · simp [planePoint]
          constructor <;> linarith
        · simpa [planePoint] using hτ))
      (fun t ht => Subtype.ext (by
        rw [hGVval _ (hQ0 _ (left_mem_Icc.2 (by norm_num)) t ht),
          hGVval _ (hQ0 _ (left_mem_Icc.2 (by norm_num)) 0 h01.1)]
        simp only [k, hξl]
        ring_nf
        rw [(hGe t ht).1]))
      (fun t ht => Subtype.ext (by
        rw [hGVval _ (hQ0 _ (right_mem_Icc.2 (by norm_num)) t ht),
          hGVval _ (hQ0 _ (right_mem_Icc.2 (by norm_num)) 0 h01.1)]
        simp only [k, hξr]
        ring_nf
        rw [(hGe t ht).2])) hoff
  have hdom : chordDomain τ' ⊆ chordDomain τ := by
    rintro p (hp | ⟨h0, h1, h2⟩)
    exacts [.inl (lt_of_lt_of_le hp hττ), .inr ⟨h0, h1, h2.trans_le hττ⟩]
  have hDV' : ∀ p ∈ chordDomain τ', DV (g' p) = chordHeight s (p 1) := fun p hp => by
    rcases le_or_gt (-(1 / 4)) (p 1) with h | h
    · rw [hsame p hp h, hDVg p (hdom hp)]
    · obtain ⟨q, hq, hgq, hqp⟩ := hD'g p hp
      rw [hgq, hDVg q hq]
      rcases hqp with rfl | hq1
      · rfl
      · rw [chordHeight_eq_one hs (by linarith), chordHeight_eq_one hs (by linarith)]
  have hval : ∀ x : V, Bijective (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : V → M) x) := fun x =>
    ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) V
      x).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  have hDVreg : ∀ x : V, 0 < DV x → DV x < 1 / 2 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) DV x ≠ 0 :=
    fun x h0 h1 h => hDreg x h0 h1 <| by
      have hc := mfderiv_comp x ((hD x).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (U := V) (n := ∞) x).mdifferentiableAt (I := 𝓡 3) (by simp))
      rw [show D ∘ (Subtype.val : V → M) = DV from rfl, h] at hc
      ext v
      obtain ⟨w, rfl⟩ := (hval x).2 v
      exact (DFunLike.congr_fun hc w).symm
  obtain ⟨μ, Ψ, hμ, hμτ, hΨ, hΨi, hΨd, hband, hpos⟩ :=
    exists_disc_chordRim hτ'0 (lt_of_le_of_lt hττ hτ') hs hs' hsub' hg'd hg'd' hDV hDV' hDVreg hFc
      (fun w hw => ⟨(hF w hw).1, fun z hz => by rw [hsame' z hz]; exact (hF w hw).2 z hz⟩) hF1
  refine ⟨μ, fun z => (Ψ z : M), hμ, hμτ.trans_le (by linarith),
    contMDiff_subtype_val.comp_contMDiffOn hΨ,
    fun z hz w hw h => hΨi hz hw (Subtype.ext h), fun z hz => ?_,
    image_subset_iff.2 fun z _ => (Ψ z).2, fun z hz him => ?_, fun z hz => ?_, fun z hz him => ?_⟩
  · have hc := mfderiv_comp z ((contMDiff_subtype_val (U := V) (n := ∞) (Ψ z)).mdifferentiableAt
      (I := 𝓡 3) (by simp)) ((hΨ.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
    rw [show (fun z => (Ψ z : M)) = Subtype.val ∘ Ψ from rfl, hc]
    exact (hval (Ψ z)).1.comp (hΨd z hz)
  · obtain ⟨hmem, hΨz⟩ := hband z hz (.inr him)
    refine ⟨hdom hmem, ?_⟩
    show (Ψ z : M) = _
    rw [hΨz, hsame _ hmem (by simp [planePoint]; linarith), hgVv _ (hsubV (hdom hmem))]
  · obtain ⟨-, hΨz⟩ := hband z (mem_ball_zero_iff.2 (by linarith)) (.inl (by linarith))
    show (Ψ z : M) = _
    rw [hΨz, hsame' z hz, hgVv _ (hsubV (hcirc z hz))]
  · exact (hDA _).1 ((hpos z hz).2 him)

variable [CompactSpace S]

/-- **Normal charts exist.** A smooth arc of a side which stands on collar lines at its ends and
bounds with a segment of a parametrised plane of the surface a singular half disc meeting it only
in the upper edge has a normal chart over that parametrisation inside any open set about the half
disc. -/
theorem exists_normalChart (o : Manifold.Orientation (𝓡 3) M) {A : Set M} {u : S × ℝ → M}
    (hu : Bridge.IsSideBicollar A u) {σ : E2 → S} (hσ : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ σ)
    (hσi : Injective σ) {η : ℝ} (hη : 0 < η) {α : ℝ → M}
    (hα : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ α) (hαi : InjOn α (Icc (-1) 1))
    (hαd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α t ≠ 0)
    (hend : ∀ t ∈ Ico (0 : ℝ) η,
      α (-1 + t) = u (σ !₂[-1, 0], -t) ∧ α (1 - t) = u (σ !₂[1, 0], -t))
    (hαA : MapsTo α (Ioo (-1) 1) (interior A)) {G : ℝ × ℝ → M}
    (hG : ContinuousOn G (Icc (-1) 1 ×ˢ Icc 0 1))
    (hG0 : ∀ x ∈ Icc (-1 : ℝ) 1, G (x, 0) = α x ∧ G (x, 1) = u (σ !₂[x, 0], 0))
    (hG1 : ∀ t ∈ Icc (0 : ℝ) 1, G (-1, t) = α (-1) ∧ G (1, t) = α 1)
    (hGA : MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) A)
    (hGα : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1, G (x, t) ∉ α '' Icc (-1) 1)
    {U : Set M} (hU : IsOpen U) (hGU : MapsTo G (Icc (-1) 1 ×ˢ Icc 0 1) U) :
    ∃ η' ψ, IsNormalChart u A σ η' (α '' Icc (-1) 1) ψ ∧ range ψ ⊆ U := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hαU : α '' Icc (-1) 1 ⊆ U := image_subset_iff.2 fun x hx => by
    show α x ∈ U
    rw [← (hG0 x hx).1]
    exact hGU ⟨hx, h01.1⟩
  -- the collar over a neighbourhood of the shadow stays in the open set
  have hcol : Continuous fun q : E2 × ℝ => u (σ q.1, q.2) :=
    hu.isLocalDiffeomorph.contMDiff.continuous.comp (hσ.contMDiff.continuous.prodMap continuous_id)
  have hseg : Continuous fun x : ℝ => (!₂[x, 0] : E2) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  obtain ⟨N, T, hN, hT, hKN, h0T, hNT⟩ := generalized_tube_lemma
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hseg) (isCompact_singleton (x := (0 : ℝ)))
    (hU.preimage hcol) (by
      rintro ⟨v, t⟩ ⟨⟨x, hx, rfl⟩, rfl : t = 0⟩
      show u (σ !₂[x, 0], 0) ∈ U
      rw [← (hG0 x hx).2]
      exact hGU ⟨hx, h01.2⟩)
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT 0 (h0T rfl)
  obtain ⟨κ, ε, hε, hκ, hκi, hκN, hκid⟩ :=
    exists_shadowSquash hN fun x hx => hKN ⟨x, hx, rfl⟩
  have hσ' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (σ ∘ κ) := fun v =>
    (hκ v).comp (𝓡 2) S (hσ (κ v))
  set η₁ := min η δ
  have hη₁ : 0 < η₁ := lt_min hη hδ
  have hfix : ∀ x ∈ Icc (-1 : ℝ) 1, (σ ∘ κ) !₂[x, 0] = σ !₂[x, 0] := fun x hx =>
    congrArg σ (hκid _ (by simp; linarith [abs_le.2 (show -1 ≤ x ∧ x ≤ 1 from hx)])
      (by simpa using hε))
  have hl1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have hend' : ∀ t ∈ Ico (0 : ℝ) η₁, α (-1 + t) = u ((σ ∘ κ) !₂[-1, 0], -t) ∧
      α (1 - t) = u ((σ ∘ κ) !₂[1, 0], -t) := fun t ht => by
    rw [hfix _ hl1.1, hfix _ hl1.2]
    exact hend t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  obtain ⟨g, τ, s, c, D, hτ, hτ', hs, hs', hc, hcη, hsub, hg, hg', hgU, hD, hDA, hDreg, hDg,
      hgbox, harc⟩ :=
    exists_chordChart o hu hσ' (hσi.comp hκi) hη₁ hα hαi hαd hend' hαA hU hαU fun v t ht =>
      hNT (a := (κ v, t)) ⟨hκN (mem_range_self v),
        hδT (by simpa using ht.trans_le (min_le_right η δ))⟩
  -- the half disc pushed below the surface
  obtain ⟨d₀, hd₀, hpush⟩ := exists_pushedHalfDisc hu hη₁ hα.continuous.continuousOn hend' hαA hG
    (fun x hx => by rw [hfix x hx]; exact hG0 x hx) hG1 hGA hGα hU hGU
  set d := min (min d₀ (c * s)) 1 / 2
  have hm : 0 < min (min d₀ (c * s)) 1 := lt_min (lt_min hd₀ (by positivity)) one_pos
  have hd : 0 < d ∧ d < d₀ ∧ d < c * s ∧ d < 1 := by
    refine ⟨half_pos hm, ?_, ?_, ?_⟩ <;> simp only [d] <;>
      linarith [half_lt_self hm, min_le_left (min d₀ (c * s)) 1, min_le_right (min d₀ (c * s)) 1,
        min_le_left d₀ (c * s), min_le_right d₀ (c * s)]
  obtain ⟨hd0, hdd, hdc, hd1⟩ := hd
  obtain ⟨G', hG'c, hG'm, hG'0, hG'1, hG'α⟩ := hpush d ⟨hd0, hdd⟩
  set s' := s - d / c
  have hdiv : d / c < s ∧ 0 < d / c := ⟨by rw [div_lt_iff₀ hc]; linarith, div_pos hd0 hc⟩
  have hs'0 : 0 < s' := by linarith
  have hs's : s' < s := by linarith
  have hdη : d ∈ Ico 0 η₁ := ⟨hd0.le, by
    nlinarith [mul_le_mul_of_nonneg_left hs' hc.le]⟩
  have hchord : ∀ x ∈ Icc (-1 : ℝ) 1,
      g (planePoint ⟨x * √(1 - s' ^ 2), s'⟩) = u ((σ ∘ κ) !₂[x, 0], -d) := fun x hx => by
    have hsq : √(1 - s' ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
    have hmem : planePoint ⟨x * √(1 - s' ^ 2), s'⟩ ∈ chordDomain τ := .inr ⟨by
      simp only [planePoint, Matrix.cons_val_zero]
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [abs_le.2 (show -1 ≤ x ∧ x ≤ 1 from hx), abs_nonneg x,
        Real.sqrt_nonneg (1 - s' ^ 2)],
      by simp [planePoint]; constructor <;> linarith, by simp [planePoint, hτ]⟩
    rw [hgbox _ hmem (by simp [planePoint]; linarith)]
    simp only [planePoint, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_assoc, mul_comm (√(1 - s' ^ 2)),
      capStretch_mul_sqrt (abs_le.2 ⟨by linarith, by linarith⟩),
      mul_one, show c * (s' - s) = -d by simp only [s']; field_simp; ring]
  obtain ⟨μ, Ψ, hμ, hμτ, hΨ, hΨi, hΨd, hΨU, hband, hΨc, hΨA⟩ :=
    exists_chordDisc (V := ⟨U, hU⟩) hτ hτ' hs hs' hsub hg hg' hgU hD hDg hDreg hDA harc
      hα.continuous.continuousOn hαi hs'0 hs's ⟨hd0, hd1⟩ hG'c hG'm
      (by
        rw [show (⟨-√(1 - s' ^ 2), s'⟩ : ℂ) = ⟨(-1) * √(1 - s' ^ 2), s'⟩ by simp,
          hchord _ hl1.1, (hend' d hdη).1])
      (by
        rw [show (⟨√(1 - s' ^ 2), s'⟩ : ℂ) = ⟨1 * √(1 - s' ^ 2), s'⟩ by simp,
          hchord _ hl1.2, (hend' d hdη).2])
      (fun x hx => (hG'0 x hx).1)
      (fun x hx => by
        rw [(hG'0 x hx).2, ← hchord x hx]
        congr 2
        apply Complex.ext <;> simp)
      (fun t ht => ⟨by rw [(hG'1 t ht).1, (hG'1 0 h01.1).1],
        by rw [(hG'1 t ht).2, (hG'1 0 h01.1).2]⟩) hG'α
  -- the half plane and its thickening
  obtain ⟨η₂, P, W, hη₂, hW, hWR, hP, hPd, hPi, hbox, hlow, hPW, ha⟩ :=
    exists_halfPlane (A := A) (u := u) (σ := σ ∘ κ) hμ (by linarith) hs hs' hc hΨ hΨi hΨd
      (fun z hz him => by
        obtain ⟨hmem, he⟩ := hband z hz him
        rw [he, hgbox _ hmem (by simp [planePoint]; linarith)]
        simp [planePoint])
      hΨA
  have ha' : (fun q : E3 => P (q 0, q 2)) '' arcProfile = α '' Icc (-1) 1 := by
    rw [ha, ← harc]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, him⟩, rfl⟩
      obtain ⟨θ, hθ, rfl⟩ := exists_arcAngle hs.le (by linarith) hz him
      exact ⟨θ, hθ, (hΨc _ hz).symm⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨Complex.exp (θ * Complex.I), ⟨Complex.norm_exp_ofReal_mul_I θ, ?_⟩,
        hΨc _ (Complex.norm_exp_ofReal_mul_I θ)⟩
      rw [Complex.exp_ofReal_mul_I_im]
      have hπ := Real.pi_pos
      have h0 : 0 ≤ Real.arcsin s := Real.arcsin_nonneg.2 hs.le
      have hh : Real.arcsin s ≤ π / 2 := Real.arcsin_le_pi_div_two s
      have hle : ∀ a, 0 ≤ a → a ≤ Real.arcsin s → Real.sin a ≤ s := fun a ha ha' =>
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hh ha').trans_eq
          (Real.sin_arcsin (by linarith) (by linarith))
      rcases le_or_gt θ π with h | h
      · rw [← Real.sin_pi_sub]
        exact hle _ (by linarith) (by linarith [hθ.1])
      · rcases le_or_gt θ (2 * π) with h' | h'
        · rw [← Real.sin_sub_two_pi]
          exact (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)).trans hs.le
        · rw [← Real.sin_sub_two_pi]
          exact hle _ (by linarith) (by linarith [hθ.2])
  obtain ⟨η₃, ψ, hψ, hψU⟩ := exists_normalChart_of_halfPlane hu hσ' hη₂ hW hWR hP hPd hPi hbox
    hlow ha' hU (((image_mono hWR).trans hPW).trans hΨU)
  refine ⟨min η₃ ε, ψ, ⟨lt_min hψ.eta_pos hε, hψ.contMDiff, hψ.isOpen_range,
    hψ.exists_leftInverse, hψ.mem_iff, fun q h0 h1 h2 => ?_, hψ.image_eq⟩, hψU⟩
  rw [hψ.eq_box q (h0.trans_le (by linarith [min_le_left η₃ ε]))
    (h1.trans_le (min_le_left _ _)) (h2.trans_le (min_le_left _ _)),
    Function.comp_apply, hκid (horizontal q)
      (by simpa [horizontal] using h0.trans_le (show 1 + min η₃ ε ≤ 1 + ε by
        linarith [min_le_right η₃ ε]))
      (by simpa [horizontal] using h1.trans_le (min_le_right η₃ ε))]

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end

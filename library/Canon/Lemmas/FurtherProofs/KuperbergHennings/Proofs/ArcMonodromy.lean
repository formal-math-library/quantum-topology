/-
An isotopy of the page of a pure braid whose arcs cross horizontally.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCode
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageTurning
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.UnderArcAngle

/-!
# The arcs of the monodromy of a pure braid

The images of the lines beside the slots under the monodromy of a pure braid cross the lines above
the slots transversely, if the distance from the slots is generic.  The isotopy of the braid can be
changed so that the same crossings belong to the lines through the slots, and so that they are
horizontal: the page is first moved to the right by this distance, away from the slots, and finally
moved along the vertical lines.  The open book does not change.

## Main results

* `FurtherProofs.KuperbergHennings.exists_isArcCode`: the isotopy, with the code of its arcs.
-/

open scoped ContDiff Manifold Topology NNReal
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ}

/-! ### The slide -/

/-- A cut-off function on the lower half of the box, which vanishes near the slots. -/
def lowerCut (n : ℕ) (η : ℝ) (p : ℂ) : ℝ :=
  smoothTransition ((p.im + 1) / η) * smoothTransition ((-(1 / 15) - p.im) / η) *
    (smoothTransition (4 * (p.re + 1)) * smoothTransition (4 * (n - 1 / 2 - p.re)))

theorem contDiff_lowerCut (η : ℝ) : ContDiff ℝ ∞ (lowerCut n η) := by
  have hre : ContDiff ℝ ∞ fun p : ℂ => p.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun p : ℂ => p.im := Complex.imCLM.contDiff
  refine ((Real.smoothTransition.contDiff.comp ((him.add contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub him).div_const _))).mul
    ((Real.smoothTransition.contDiff.comp (contDiff_const.mul (hre.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub hre))))

variable {η : ℝ}

theorem lowerCut_mem (p : ℂ) : lowerCut n η p ∈ Icc (0 : ℝ) 1 := by
  have h0 := fun t => Real.smoothTransition.nonneg t
  have h1 := fun t => Real.smoothTransition.le_one t
  exact ⟨mul_nonneg (mul_nonneg (h0 _) (h0 _)) (mul_nonneg (h0 _) (h0 _)),
    mul_le_one₀ (mul_le_one₀ (h1 _) (h0 _) (h1 _)) (mul_nonneg (h0 _) (h0 _))
      (mul_le_one₀ (h1 _) (h0 _) (h1 _))⟩

theorem lowerCut_of_im (hη : 0 < η) {p : ℂ} (h : p.im ≤ -1 ∨ -(1 / 15) ≤ p.im) :
    lowerCut n η p = 0 := by
  rcases h with h | h
  · rw [lowerCut, Real.smoothTransition.zero_of_nonpos (x := (p.im + 1) / η)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), zero_mul, zero_mul]
  · rw [lowerCut, Real.smoothTransition.zero_of_nonpos (x := (-(1 / 15) - p.im) / η)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le), mul_zero, zero_mul]

theorem lowerCut_of_notMem_box (hη : 0 < η) {p : ℂ} (h : p ∉ box n) : lowerCut n η p = 0 := by
  by_cases h1 : p.im ≤ -1 ∨ -(1 / 15) ≤ p.im
  · exact lowerCut_of_im hη h1
  · push Not at h1
    rcases le_or_gt p.re (-1) with h2 | h2
    · rw [lowerCut, Real.smoothTransition.zero_of_nonpos (x := 4 * (p.re + 1)) (by linarith),
        zero_mul, mul_zero]
    · rw [lowerCut, Real.smoothTransition.zero_of_nonpos (x := 4 * (n - 1 / 2 - p.re)) ?_,
        mul_zero, mul_zero]
      by_contra h3
      exact h ⟨h2, by linarith [not_le.1 h3], abs_lt.2 ⟨h1.1, by linarith⟩⟩

theorem lowerCut_of_near (hη : 0 < η) {p : ℂ} {k : Fin n} (h : ‖p - k.val‖ ≤ 1 / 15) :
    lowerCut n η p = 0 := by
  refine lowerCut_of_im hη (Or.inr ?_)
  have := (abs_le.1 ((abs_im_le_norm_sub p k.val).trans h)).1
  linarith

theorem lowerCut_of_mem (hη : 0 < η) {p : ℂ} (h1 : -(3 / 4) ≤ p.re) (h2 : p.re ≤ n - 3 / 4)
    (h3 : -1 + η ≤ p.im) (h4 : p.im ≤ -(1 / 15) - η) : lowerCut n η p = 1 := by
  rw [lowerCut, Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)),
    Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith)),
    Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem exists_lipschitzWith_lowerCut (hη : 0 < η) :
    ∃ C : ℝ≥0, LipschitzWith C (lowerCut n η) := by
  have hK : IsCompact (Icc (-1 : ℝ) n ×ℂ Icc (-1 : ℝ) 1) := isCompact_Icc.reProdIm isCompact_Icc
  refine ((contDiff_lowerCut η).of_le (by simp) : ContDiff ℝ 1 _).lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro hK fun p hp => lowerCut_of_notMem_box hη fun h => hp ?_) one_ne_zero
  have h1 := abs_lt.1 h.2.2
  exact ⟨⟨h.1.le, by linarith [h.2.1]⟩, h1.1.le, h1.2.le⟩

/-- Near the slots and near the lower edge of the box the monodromy keeps the points below the
slots. -/
theorem PageIsotopy.exists_margin (Ψ : PageIsotopy n) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 100 ∧ ∀ (k : Fin n) (c s : ℝ), 0 ≤ c → c ≤ η → s < 0 →
      (-(1 / 15) - η < s ∨ s < -1 + η) → (Ψ.toFun 1 (k.val + c + s * I)).im < 0 := by
  have hnear : ∀ (k : Fin n) (o : ℂ), ‖o‖ ≤ 1 / 15 → Ψ.toFun 1 (k.val + o) = k.val + o :=
    fun k o ho => by rw [Ψ.toFun_slot_add k 1 o ho, Ψ.slot_one]
  have hfar : ∀ p : ℂ, 1 ≤ |p.im| → Ψ.toFun 1 p = p := fun p hp =>
    Ψ.toFun_of_notMem_box 1 p fun h => hp.not_gt h.2.2
  have hloc : ∀ (k : Fin n) (s₀ : ℝ), (Ψ.toFun 1 (k.val + s₀ * I)).im < 0 → ∃ δ : ℝ, 0 < δ ∧
      ∀ c s : ℝ, |c| < δ → |s - s₀| < δ → (Ψ.toFun 1 (k.val + c + s * I)).im < 0 := fun k s₀ h => by
    have hc : Continuous fun x : ℝ × ℝ => (Ψ.toFun 1 (k.val + x.1 + x.2 * I)).im :=
      Complex.continuous_im.comp ((Ψ.contDiff_toFun_apply 1).continuous.comp (by fun_prop))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
      ((hc.continuousAt (x := (0, s₀))).eventually_lt_const (show _ < (0 : ℝ) by simpa using h))
    refine ⟨δ, hδ, fun c s h1 h2 => hδ' (y := (c, s)) ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
    exact ⟨h1, h2⟩
  choose δ₁ hδ₁ h₁ using fun k : Fin n => hloc k (-(1 / 15)) (by
    have := hnear k ((-(1 / 15) : ℝ) * I) (by
      rw [norm_mul, Complex.norm_I, Complex.norm_real]
      norm_num)
    rw [this]
    simp)
  choose δ₂ hδ₂ h₂ using fun k : Fin n => hloc k (-1) (by
    rw [hfar _ (by simp)]
    simp)
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ δ ≤ 1 / 100 ∧ ∀ k, δ < δ₁ k ∧ δ < δ₂ k := by
    have hlt : ∀ {a : ℝ}, 0 < a → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < a := fun ha =>
      nhdsWithin_le_nhds (gt_mem_nhds ha)
    exact eventually_mem_nhdsWithin.and (((hlt (by norm_num : (0 : ℝ) < 1 / 100)).mono
      fun _ h => h.le).and (eventually_all.2 fun k => (hlt (hδ₁ k)).and (hlt (hδ₂ k))))
  obtain ⟨δ, hδ, hδ', hk⟩ := hev.exists
  refine ⟨δ / 2, by positivity, by linarith, fun k c s hc hc' hs h => ?_⟩
  have hcabs : |c| < δ := by rw [abs_of_nonneg hc]; linarith
  rcases h with h | h
  · by_cases h3 : |s - -(1 / 15)| < δ₁ k
    · exact h₁ k c s (hcabs.trans (hk k).1) h3
    · have h4 : -(1 / 15) + δ ≤ s := by
        by_contra h5
        refine h3 ((abs_lt.2 ⟨?_, ?_⟩).trans (hk k).1) <;> linarith
      have h5 := hnear k (c + s * I) ?_
      · rw [add_assoc, h5]
        simpa using hs
      · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
          Complex.normSq_add_mul_I]
        nlinarith
  · rcases le_or_gt s (-1) with h3 | h3
    · rw [hfar _ (by simpa using (le_abs.2 (Or.inr (by linarith))))]
      simpa using hs
    · exact h₂ k c s (hcabs.trans (hk k).2) ((abs_lt.2 ⟨by linarith, by linarith⟩).trans (hk k).2)

/-! ### The open book -/

/-- The open set outside the closed box. -/
theorem eventually_notMem_box {p : ℂ} (h : p ∉ box n) :
    ∃ u : ℂ, ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 (p + ε * u), q ∉ box n := by
  have key : ∀ {f : ℂ → ℝ} {a : ℝ} {q : ℂ}, Continuous f → a < f q → (∀ q, a < f q → q ∉ box n) →
      ∀ᶠ q in 𝓝 q, q ∉ box n := fun hf hq hb => (hf.continuousAt.eventually_const_lt hq).mono hb
  simp only [box, mem_ofPred_eq, not_and_or, not_lt] at h
  rcases h with h | h | h
  · refine ⟨-1, fun ε hε => key (f := fun q => -q.re) (a := 1) (by fun_prop) (by simp; linarith)
      fun q hq hb => by linarith [hb.1]⟩
  · refine ⟨1, fun ε hε => key (f := fun q => q.re) (a := n - 1 / 2) (by fun_prop)
      (by simp; linarith) fun q hq hb => by linarith [hb.2.1]⟩
  · rcases le_abs.1 h with h | h
    · refine ⟨I, fun ε hε => key (f := fun q => q.im) (a := 1) (by fun_prop) (by simp; linarith)
        fun q hq hb => by linarith [(abs_lt.1 hb.2.2).2]⟩
    · refine ⟨-I, fun ε hε => key (f := fun q => -q.im) (a := 1) (by fun_prop) (by simp; linarith)
        fun q hq hb => by linarith [(abs_lt.1 hb.2.2).1]⟩

/-- A point outside the interior of the page is outside the box or near a slot. -/
theorem eq_zero_of_notMem_pageInterior {g : ℂ → ℝ} (hbox : ∀ p ∉ box n, g p = 0)
    (hslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → g p = 0) {p : ℂ}
    (hp : p ∉ pageInterior n) : g p = 0 := by
  by_cases hb : p ∈ box n
  · by_contra h0
    refine hp ⟨norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le, fun k => ?_⟩
    by_contra hk
    exact h0 (hslot k p ((not_lt.1 hk).trans (by norm_num)))
  · exact hbox p hb

/-- A slide of the page before the monodromy and a shift along the vertical lines after it do not
change the open book. -/
theorem IsOrientedBook.of_shift_slide {H M : Type*} [TopologicalSpace H]
    {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] {o : Manifold.Orientation J M} {φ : ℂ → ℂ} {g h : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I))
    (hgbox : ∀ p ∉ box n, g p = 0)
    (hgslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → g p = 0)
    (hh : ContDiff ℝ ∞ h) (hh' : LipschitzWith (1 / 2) h) (hhbox : ∀ p ∉ box n, h p = 0)
    (hhslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → h p = 0)
    (hb : IsOrientedBook n (fun p => verticalShift g 1 (φ (sideShift h 1 p))) o) :
    IsOrientedBook n φ o := by
  obtain ⟨Φ, hΦ, y₀, hy₀, hbox, ht, hy⟩ := hb
  obtain ⟨V, hV, hV1, hV2⟩ := exists_contDiff_inverse_verticalShift hg hg'
  obtain ⟨T, hT, hT1, hT2⟩ := exists_contDiff_inverse_sideShift hh hh'
  have hT0 : ∀ t p, h p = 0 → T t p = p := fun t p hp => by
    conv_lhs => rw [← sideShift_of_eq_zero hp t, hT1]
  let R : ℝ → ℂ → ℂ := fun t p => verticalShift g (1 - 2 * t) (T (2 * t - 1) p)
  have hR0 : ∀ t p, g p = 0 → h p = 0 → R t p = p := fun t p h1 h2 => by
    simp only [R]
    rw [hT0 _ p h2, verticalShift_of_eq_zero h1]
  have hR : Continuous fun z : ℂ × ℝ => R z.2 z.1 :=
    (contDiff_verticalShift hg (s := fun z : ℂ × ℝ => 1 - 2 * z.2)
      (f := fun z => T (2 * z.2 - 1) z.1) (contDiff_const.sub (contDiff_const.mul contDiff_snd))
      (hT.comp (((contDiff_const.mul contDiff_snd).sub contDiff_const).prodMk
        contDiff_fst))).continuous
  have hbook := hΦ.isotopy (R := R) (S := fun t p => sideShift h (2 * t - 1) (V (1 - 2 * t) p)) hR
    (fun t p => by simp only [R]; rw [hV1, hT2]) (fun t p => by simp only [R]; rw [hT1, hV2])
    fun t p hp => hR0 t p (eq_zero_of_notMem_pageInterior hgbox hgslot hp)
      (eq_zero_of_notMem_pageInterior hhbox hhslot hp)
  have hφ : (fun p => sideShift h (2 * 0 - 1) (V (1 - 2 * 0)
      (verticalShift g 1 (φ (sideShift h 1 (R 1 p)))))) = φ := funext fun p => by
    have h1 : R 1 p = T 1 p := by
      simp only [R]
      rw [verticalShift_of_nonpos (by norm_num)]
      norm_num
    rw [h1, hT2, sideShift_of_nonpos (by norm_num), mul_zero, sub_zero, hV1]
  rw [hφ] at hbook
  obtain ⟨u, hu⟩ := eventually_notMem_box hbox
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε => y₀ + ε • !₂[u.re, u.im, 0]
  have hc : Tendsto c (𝓝[>] 0) (𝓝 y₀) := by
    have h1 : Continuous c := by fun_prop
    simpa [c] using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslab : ∀ ε, (slab (c ε)).1 = (slab y₀).1 + ε * u := fun ε =>
    Complex.ext (by simp [slab, c]) (by simp [slab, c])
  have hev : ∀ᶠ y in 𝓝 y₀, (slab y).1 ∈ pageInterior n ∧ (slab y).2 ∈ Ioo (0 : ℝ) 1 ∧
      ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) J ∞ (fun y => Φ (slab y)) z ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (-o) (fun y => Φ (slab y)) z :=
    (continuous_slab.fst.continuousAt.eventually_mem ((isOpen_pageInterior n).mem_nhds hy₀)).and
      ((continuous_slab.snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht)).and
        hy.eventually_nhds)
  obtain ⟨ε, hε, h1, h2, h3⟩ := (eventually_mem_nhdsWithin.and (hc.eventually hev)).exists
  have h4 : ∀ᶠ y in 𝓝 (c ε), (slab y).1 ∉ box n := by
    have h5 := hu ε hε
    rw [← hslab] at h5
    exact continuous_slab.fst.continuousAt.eventually h5
  refine ⟨fun z => Φ (R z.2 z.1, z.2), hbook, c ε, h1, h4.self_of_nhds, h2, ?_⟩
  filter_upwards [h3, h4.eventually_nhds] with y h5 h6
  have h7 : (fun y => Φ (R (slab y).2 (slab y).1, (slab y).2)) =ᶠ[𝓝 y] fun y => Φ (slab y) := by
    filter_upwards [h6] with z hz
    rw [hR0 _ _ (hgbox _ hz) (hhbox _ hz)]
  exact ⟨h5.1.congr_of_eventuallyEq h7, h5.2.congr_of_eventuallyEq h7.symm⟩

/-! ### The arcs -/

variable {w : List (Fin (n - 1) × Bool)}

/-- The monodromy of a pure braid with the framings `0` is the end of its isotopy. -/
theorem toFun_ofBraid_one (hw : Braid.strandPerm w = 1) (p : ℂ) :
    (PageIsotopy.ofBraid w hw).toFun 1 p = framedMonodromy w 0 p := by
  have h : holeTurn (0 : Fin n → ℤ) 1 p = p := by simp [holeTurn, turnFactor]
  rw [← pageFlow_one, pageFlow, h]
  rfl

/-- **The angle of the image of the line through a slot**, after the page has been moved to the
right by `h` and before it is moved along the vertical lines by `g`. -/
theorem PageIsotopy.exists_angle (Ψ : PageIsotopy n) {Δ : ℂ × ℝ → ℝ} (hΔ : Continuous Δ)
    (hΔ1 : ∀ (p : ℂ) (θ : ℝ), fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I)) =
      ‖fderiv ℝ (Ψ.toFun 1) p (Complex.exp (θ * I))‖ * Complex.exp ((θ + Δ (p, θ) : ℝ) * I))
    (hΔ2 : ∀ (p : ℂ) (θ : ℝ), (∀ t, fderiv ℝ (Ψ.toFun t) p = ContinuousLinearMap.id ℝ ℂ) →
      Δ (p, θ) = 0) {g h : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I))
    (hgbox : ∀ p ∉ box n, g p = 0)
    (hgslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → g p = 0)
    (hh : ContDiff ℝ ∞ h) (hhbox : ∀ p ∉ box n, h p = 0)
    (hhslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → h p = 0) (k : Fin n) :
    ∃ b : ℝ → ℝ, Continuous b ∧
      (∀ s : ℝ, deriv (fun s : ℝ => verticalShift g 1
          (Ψ.toFun 1 (k.val + s * I + h (k.val + s * I)))) s =
        ‖deriv (fun s : ℝ => verticalShift g 1
          (Ψ.toFun 1 (k.val + s * I + h (k.val + s * I)))) s‖ * Complex.exp (b s * I)) ∧
      (∀ s, 1 < |s| → b s = Real.pi / 2) ∧ (∀ s, |s| < 1 / 15 → b s = Real.pi / 2) ∧
      ∀ s d : ℝ, (∀ᶠ q in 𝓝 (k.val + s * I : ℂ), h q = d) →
        (deriv (fun s : ℝ => Ψ.toFun 1 ((k.val + d : ℝ) + s * I)) s).re ≠ 0 →
        (deriv (fun s : ℝ => verticalShift g 1 (Ψ.toFun 1 ((k.val + d : ℝ) + s * I))) s).im = 0 →
        b s = -(Real.pi * ⌊1 / 2 -
          (Real.pi / 2 + Δ ((k.val + d : ℝ) + s * I, Real.pi / 2)) / Real.pi⌋) := by
  let l : ℝ → ℂ := fun s => k.val + s * I
  let v : ℝ → ℂ := fun s => I + (fderiv ℝ h (l s) I : ℝ)
  have hl : ∀ s, HasDerivAt l I s := fun s => by simpa [l] using hasDerivAt_column k.val s
  have hls : ContDiff ℝ ∞ l := by
    simpa [l] using contDiff_column (x := fun _ : ℝ => (k.val : ℝ)) contDiff_const contDiff_id
  have hc : ∀ s, HasDerivAt (fun s => l s + h (l s)) (v s) s := fun s =>
    (hl s).add (((hh.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hl s)).ofReal_comp
  have hvim : ∀ s, (v s).im = 1 := fun s => by simp [v]
  have hv : Continuous v := continuous_const.add (Complex.continuous_ofReal.comp
    (((hh.continuous_fderiv (by simp)).comp hls.continuous).clm_apply continuous_const))
  have hθ : Continuous fun s => (v s).arg := continuous_iff_continuousAt.2 fun s =>
    (Complex.continuousAt_arg (Or.inr (by rw [hvim]; exact one_ne_zero))).comp hv.continuousAt
  have hcs : ContDiff ℝ ∞ fun s => l s + h (l s) :=
    hls.add (Complex.ofRealCLM.contDiff.comp (hh.comp hls))
  have hf : ContDiff ℝ ∞ fun s => Ψ.toFun 1 (l s + h (l s)) := (Ψ.contDiff_toFun_apply 1).comp hcs
  have hfd : ∀ s, deriv (fun s => Ψ.toFun 1 (l s + h (l s))) s ≠ 0 := fun s => by
    have h0 := (((Ψ.contDiff_toFun_apply 1).differentiable (by simp))
      _).hasFDerivAt.comp_hasDerivAt s (hc s)
    exact h0.deriv ▸ Ψ.fderiv_ne_zero _ _ fun h0 => by simpa [h0] using hvim s
  obtain ⟨β, hβ, h1, h2, h3⟩ := exists_angle_verticalShift hg hg' hf hfd
    (α := fun s => (v s).arg + Δ (l s + h (l s), (v s).arg))
    (hθ.add (hΔ.comp (hcs.continuous.prodMk hθ)))
    fun s => deriv_toFun_comp hΔ1 (hc s) (Complex.norm_mul_exp_arg_mul_I _).symm
  -- where `h` is constant
  have hconst : ∀ s d : ℝ, (∀ᶠ q in 𝓝 (l s), h q = d) → (v s).arg = Real.pi / 2 := fun s d hs => by
    have h4 : fderiv ℝ h (l s) = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := h) (f := fun _ => d) hs]
      simp
    simp [v, h4]
  have hzero : ∀ s, (∀ᶠ q in 𝓝 (l s), g q = 0 ∧ h q = 0) → Ψ.toFun 1 (l s) = l s →
      (∀ t, fderiv ℝ (Ψ.toFun t) (l s) = ContinuousLinearMap.id ℝ ℂ) → β s = Real.pi / 2 :=
      fun s hs hfix hid => by
    have h4 : h (l s) = 0 := hs.self_of_nhds.2
    rw [h2, hconst s 0 (hs.mono fun q hq => hq.2), h4, Complex.ofReal_zero, add_zero, hΔ2 _ _ hid,
      add_zero]
    rw [h4, Complex.ofReal_zero, add_zero, hfix, Filter.EventuallyEq.fderiv_eq (f₁ := g)
      (f := fun _ => 0) (hs.mono fun q hq => hq.1)]
    simp
  refine ⟨β, hβ, h1, fun s hs => hzero s ?_ ?_ fun t => Ψ.fderiv_of_notMem t fun h => ?_,
    fun s hs => hzero s ?_ ?_ fun t => Ψ.fderiv_of_notMem t fun h => ?_,
    fun s d hs hre him => ?_⟩
  · have h4 : ∀ᶠ q in 𝓝 (l s), 1 < |q.im| :=
      Complex.continuous_im.abs.continuousAt.eventually_const_lt (by simpa [l] using hs)
    filter_upwards [h4] with q hq
    exact ⟨hgbox q fun hb => hq.not_gt hb.2.2, hhbox q fun hb => hq.not_gt hb.2.2⟩
  · exact Ψ.toFun_of_notMem_box _ _ fun hb => (hs.trans_le (by simp [l])).not_gt hb.2.2
  · exact hs.not_ge (by simpa [l] using h.2.2.1)
  · have hcn : ContinuousAt (fun q : ℂ => ‖q - k.val‖) (l s) := by fun_prop
    have h4 : ∀ᶠ q : ℂ in 𝓝 (l s), ‖q - k.val‖ < 1 / 15 :=
      hcn.eventually_lt_const (by simpa [l] using hs)
    filter_upwards [h4] with q hq
    exact ⟨hgslot k q hq.le, hhslot k q hq.le⟩
  · rw [Ψ.toFun_slot_add k 1 _ (by simpa using hs.le), Ψ.slot_one]
  · exact hs.not_ge (by simpa [l] using h.2.2.2 k)
  · have h4 : (fun s : ℝ => Ψ.toFun 1 (l s + h (l s))) =ᶠ[𝓝 s]
        fun s => Ψ.toFun 1 ((k.val + d : ℝ) + s * I) := by
      filter_upwards [hls.continuous.continuousAt.eventually hs] with u hu
      rw [hu]
      congr 1
      simp only [l]
      push_cast
      ring
    have h5 : l s + h (l s) = (k.val + d : ℝ) + s * I := by
      rw [hs.self_of_nhds]
      simp only [l]
      push_cast
      ring
    have h6 : deriv (fun s => verticalShift g 1 (Ψ.toFun 1 (l s + h (l s)))) s = _ :=
      (h4.fun_comp (verticalShift g 1)).deriv_eq
    have h6 := h3 s (by rwa [h4.deriv_eq]) (h6 ▸ him)
    rw [h6, hconst s d hs, h5]

/-- **An isotopy of the page of a pure braid whose arcs cross horizontally.**  The crossings are
those of the images of the lines at a generic distance `d` from the slots, and the directions are
those of these images, rounded to a multiple of a half-turn. -/
theorem exists_isArcCode (hw : Braid.strandPerm w = 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 30 ∧ (∀ (k j : Fin n) (s : ℝ),
      (underArc w 0 (k.val + d) s).re = j.val → (deriv (underArc w 0 (k.val + d)) s).re ≠ 0) ∧
    ∃ (m : ℕ) (A : ArcCrossings w 0 d m) (a : Fin n → ℝ → ℝ) (Ψ : PageIsotopy n) (N : Fin m → ℤ),
      (∀ k, IsArcAngle w 0 d k (a k)) ∧
      IsArcCode Ψ A.line A.image A.height A.depth A.lineList A.imageList N ∧
      (∀ x, N x = ⌊1 / 2 - a (A.image x) (-A.depth x) / Real.pi⌋) ∧
      ∀ N : BordismB.ClosedOrientedManifold 3, IsOrientedBook n (Ψ.toFun 1) N.orientation →
        IsOrientedBook n (framedMonodromy w 0) N.orientation := by
  set Ψ₀ := PageIsotopy.ofBraid w hw with hΨ₀
  have hφ : ∀ p, Ψ₀.toFun 1 p = framedMonodromy w 0 p := toFun_ofBraid_one hw
  obtain ⟨η, hη, hη', hmar⟩ := Ψ₀.exists_margin
  obtain ⟨C, hC⟩ := exists_lipschitzWith_lowerCut (n := n) (half_pos hη)
  obtain ⟨Δ, hΔ, hΔ1, hΔ2⟩ := Ψ₀.exists_turning
  obtain ⟨d, hd, hd', hgen⟩ := exists_shift w 0 (ε := min η (1 / (2 * (C + 1)))) (by positivity)
  have hdη : d < η := hd'.trans_le (min_le_left _ _)
  have hdC : d * (2 * (C + 1)) < 1 := by
    rw [← lt_div_iff₀ (by positivity)]
    exact hd'.trans_le (min_le_right _ _)
  obtain ⟨m, ⟨A⟩⟩ := exists_arcCrossings hd (by linarith) hgen
  obtain ⟨g, hg, hg', hgbox, hgslot, hgim, hgx⟩ := A.exists_horizontal hw hd (by linarith) hgen
  -- the slide
  let h : ℂ → ℝ := fun p => d * lowerCut n (η / 2) p
  have hh : ContDiff ℝ ∞ h := contDiff_const.mul (contDiff_lowerCut _)
  have hh' : LipschitzWith (1 / 2) h := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    have h1 := hC.dist_le_mul p q
    rw [Real.dist_eq] at h1 ⊢
    rw [← mul_sub, abs_mul, abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left h1 hd.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    push_cast
    nlinarith
  have hhbox : ∀ p ∉ box n, h p = 0 := fun p hp => by
    simp only [h, lowerCut_of_notMem_box (half_pos hη) hp, mul_zero]
  have hhslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → h p = 0 := fun k p hp => by
    simp only [h, lowerCut_of_near (half_pos hη) hp, mul_zero]
  let Ψ := (Ψ₀.slide hh hh' hhbox hhslot).shift hg hg' hgbox hgslot
  have hΨ : ∀ p, Ψ.toFun 1 p = verticalShift g 1 (Ψ₀.toFun 1 (p + h p)) := fun p => by
    change verticalShift g (2 * 1 - 1)
      (Ψ₀.toFun (smoothTransition (2 * smoothTransition (2 * 1) - 1))
        (sideShift h (2 * smoothTransition (2 * 1)) p)) = _
    rw [Real.smoothTransition.one_of_one_le (x := 2 * 1) (by norm_num),
      sideShift_of_one_le (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num,
      Real.smoothTransition.one]
  have hund : ∀ x s : ℝ, underArc w 0 x s = Ψ₀.toFun 1 (x + s * I) := fun x s => (hφ _).symm
  -- the points of the lines below the slots
  have hout : ∀ (k : Fin n) (s : ℝ), s < 0 → (-(1 / 15) - η < s ∨ s < -1 + η) →
      (Ψ₀.toFun 1 (k.val + s * I + h (k.val + s * I))).im < 0 := fun k s hs hs' => by
    have h1 := lowerCut_mem (n := n) (η := η / 2) (k.val + s * I)
    have h2 := hmar k (h (k.val + s * I)) s (mul_nonneg hd.le h1.1)
      ((mul_le_of_le_one_right hd.le h1.2).trans hdη.le) hs hs'
    rwa [add_right_comm] at h2
  have hcut : ∀ (k : Fin n) (p : ℂ), |p.re - k.val| < 1 / 4 → -1 + η / 2 ≤ p.im →
      p.im ≤ -(1 / 15) - η / 2 → h p = d := fun k p h1 h2 h3 => by
    have h4 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    have h5 := abs_lt.1 h1
    simp only [h]
    rw [lowerCut_of_mem (half_pos hη) (by linarith [Nat.cast_nonneg (α := ℝ) k.val]) (by linarith)
      h2 h3, mul_one]
  have hline : ∀ (k : Fin n) (s : ℝ), -1 + η / 2 ≤ s → s ≤ -(1 / 15) - η / 2 →
      (k.val : ℂ) + s * I + h (k.val + s * I) = ((k.val + d : ℝ) : ℂ) + s * I := fun k s h1 h2 => by
    rw [hcut k _ (by simp) (by simpa using h1) (by simpa using h2)]
    push_cast
    ring
  have hwin : ∀ x, -1 + η ≤ -A.depth x ∧ -A.depth x ≤ -(1 / 15) - η := fun x => by
    by_contra hcon
    have h1 : -(1 / 15) - η < -A.depth x ∨ -A.depth x < -1 + η := by
      by_contra h2
      push Not at h2
      exact hcon ⟨h2.2, h2.1⟩
    have h2 := hmar (A.image x) d (-A.depth x) hd.le hdη.le (by linarith [A.depth_pos x]) h1
    have h3 := A.underArc_eq x
    rw [hund] at h3
    push_cast at h2 h3
    rw [h3] at h2
    have h4 := A.height_pos x
    simp at h2
    linarith
  have hI : I = ‖I‖ * Complex.exp ((Real.pi / 2 : ℝ) * I) := by
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.norm_I, Complex.ofReal_one, one_mul]
  have hund' : ∀ x : ℝ, underArc w 0 x = fun s : ℝ => Ψ₀.toFun 1 (x + s * I) := fun x =>
    funext (hund x)
  have him : ∀ x s : ℝ, ((x : ℂ) + s * I).im = s := fun x s => by simp
  have hneg : ∀ (k : ℕ) (t : ℝ), (k : ℂ) - t * I = k + (-t : ℝ) * I := fun k t => by
    push_cast
    ring
  let a : Fin n → ℝ → ℝ := fun k s =>
    Real.pi / 2 + Δ (((k.val + d : ℝ) : ℂ) + s * I, Real.pi / 2)
  refine ⟨d, hd, by linarith, hgen, m, A, a, Ψ,
    fun x => ⌊1 / 2 - a (A.image x) (-A.depth x) / Real.pi⌋,
    fun k => ⟨?_, fun s => ?_, fun s hs => ?_⟩, ?_, fun x => rfl, fun N hN => ?_⟩
  · exact continuous_const.add (hΔ.comp (by fun_prop))
  · rw [hund']
    exact PageIsotopy.deriv_toFun_comp hΔ1 (hasDerivAt_column _ s) hI
  · simp only [a]
    rw [hΔ2 _ _ fun t => Ψ₀.fderiv_of_notMem t fun h => hs.not_ge (by simpa [him] using h.2.2.1),
      add_zero]
  · refine ⟨A.height_pos, A.depth_pos, fun x => ?_, A.label_injective, fun j k s t hs ht hst => ?_,
      A.pairwise_lineList, A.mem_lineList, A.pairwise_imageList, A.mem_imageList, fun k => ?_⟩
    · rw [hneg, hΨ, hline _ _ (by linarith [(hwin x).1]) (by linarith [(hwin x).2]), ← hund,
        A.underArc_eq, verticalShift_of_eq_zero (hgx x).1]
    · rw [hneg, hΨ] at hst
      by_cases h1 : -(1 / 15) - η < -t ∨ -t < -1 + η
      · have h2 := hout k (-t) (by linarith) h1
        rw [verticalShift_of_eq_zero (hgim _ h2.le)] at hst
        rw [hst] at h2
        simp at h2
        linarith
      · push Not at h1
        rw [hline _ _ (by linarith) (by linarith), ← hund, A.verticalShift_underArc_eq_iff hgim
          (fun x => (hgx x).1) ht] at hst
        exact A.exists_label j k s t hs ht hst
    · obtain ⟨b, hb, hb1, hb2, hb3, hb4⟩ :=
        Ψ₀.exists_angle hΔ hΔ1 hΔ2 hg hg' hgbox hgslot hh hhbox hhslot k
      refine ⟨b, hb, fun s => ?_, hb2, hb3, fun x hx => ?_⟩
      · simp only [hΨ]
        exact hb1 s
      · subst hx
        refine hb4 _ d ?_ ?_ ?_
        · have h1 : ∀ᶠ q : ℂ in 𝓝 ((A.image x).val + (-A.depth x : ℝ) * I),
              |q.re - (A.image x).val| < 1 / 4 ∧ -1 + η / 2 < q.im ∧ q.im < -(1 / 15) - η / 2 := by
            have hre : Continuous fun q : ℂ => |q.re - (A.image x).val| := by fun_prop
            have h2 := him (A.image x).val (-A.depth x)
            push_cast at h2
            refine (hre.continuousAt.eventually_lt_const (by simp)).and
              ((Complex.continuous_im.continuousAt.eventually_const_lt ?_).and
                (Complex.continuous_im.continuousAt.eventually_lt_const ?_)) <;>
              push_cast <;> rw [h2] <;> linarith [(hwin x).1, (hwin x).2]
          exact h1.mono fun q hq => hcut _ q hq.1 hq.2.1.le hq.2.2.le
        · have h1 := hgen (A.image x) (A.line x) (-A.depth x) (by rw [A.underArc_eq]; simp)
          rwa [hund'] at h1
        · have h1 := (hgx x).2
          simpa only [hund] using h1
  · refine IsOrientedBook.of_shift_slide hg hg' hgbox hgslot hh hh' hhbox hhslot ?_
    convert hN using 2 with p
    rw [hΨ, sideShift_of_one_le le_rfl, hφ]

end FurtherProofs.KuperbergHennings

end

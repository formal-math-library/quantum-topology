/-
Isotopies which squeeze a leaf in a node towards a parallel of the core of its solid torus.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Bounds
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Pull
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Room

/-!
# Squeezing a leaf

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.barCurve`, `capCurve`: the pieces of the parallel, continued.
* `FurtherNotions.NullClaspers.LoopCut.barWeight`, `capWeight`: the weights of the motions towards them.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_vertical`, `exists_horizontal`: the motions.
-/

open Set Clasper Clasper.TreeSurgery FurtherTheory.HomologyCylinders
open SmoothReparam (step contDiff_step step_of_le step_of_ge step_nonneg step_le_one)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

variable {ρ τ θ ε : ℝ} {e : ℝ → ℝ}

/-- The upper or the lower half of the parallel, continued along the axis. -/
def barCurve (ρ τ ε x : ℝ) : ℝ × ℂ :=
  (ringHeight ρ (ε * arcRoot ρ τ (x - 1)),
    (x : ℂ) + ((ε * arcRoot ρ τ (x - 1) : ℝ) : ℂ) * Complex.I)

/-- The left half of the parallel. -/
def capCurve (ρ τ y : ℝ) : ℝ × ℂ :=
  (ringHeight ρ y, ((1 - arcRoot ρ τ y : ℝ) : ℂ) + (y : ℂ) * Complex.I)

/-- The upper and the lower half of the parallel, continued, are smooth curves. -/
theorem contDiff_barCurve (hτ : 0 < τ) : ContDiff ℝ ∞ (barCurve ρ τ ε) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ => arcRoot ρ τ (x - 1) :=
    (contDiff_arcRoot hτ).comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold barCurve ringHeight
  fun_prop

/-- The left half of the parallel, continued, is a smooth curve. -/
theorem contDiff_capCurve (hτ : 0 < τ) : ContDiff ℝ ∞ (capCurve ρ τ) := by
  have h1 := contDiff_arcRoot (ρ := ρ) hτ
  have h2 : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold capCurve ringHeight
  fun_prop

/-- The weight of the vertical motions. -/
def barWeight (x : ℝ) : ℝ := step (-(3 / 5)) (-(1 / 2)) x * (1 - step (37 / 5) (15 / 2) x)

/-- The weight of the horizontal motion. -/
def capWeight (y : ℝ) : ℝ := 1 - step ((3 / 2) ^ 2) ((8 / 5) ^ 2) (y ^ 2)

/-- The weight of the vertical motions lies between `0` and `1`. -/
theorem barWeight_mem (x : ℝ) : barWeight x ∈ Icc (0 : ℝ) 1 := by
  have h1 := step_nonneg (-(3 / 5)) (-(1 / 2)) x
  have h2 := step_le_one (-(3 / 5)) (-(1 / 2)) x
  have h3 := step_nonneg (37 / 5) (15 / 2) x
  have h4 := step_le_one (37 / 5) (15 / 2) x
  exact ⟨mul_nonneg h1 (sub_nonneg.2 h4), mul_le_one₀ h2 (sub_nonneg.2 h4) (by linarith)⟩

/-- The weight of the horizontal motion lies between `0` and `1`. -/
theorem capWeight_mem (y : ℝ) : capWeight y ∈ Icc (0 : ℝ) 1 := by
  have h3 := step_nonneg ((3 / 2) ^ 2) ((8 / 5) ^ 2) (y ^ 2)
  have h4 := step_le_one ((3 / 2) ^ 2) ((8 / 5) ^ 2) (y ^ 2)
  exact ⟨sub_nonneg.2 h4, by rw [capWeight]; linarith⟩

/-- The points near the ring form a compact set. -/
theorem isCompact_closedRing (η : ℝ) : IsCompact (closedRing η) := by
  have h5 : Continuous heightPoly := by
    have := Complex.continuous_im
    unfold heightPoly
    fun_prop
  have h6 : Continuous fun p : ℝ × ℂ => Complex.normSq (p.2 - 1) :=
    Complex.continuous_normSq.comp (by fun_prop)
  have h7 : Continuous fun p : ℝ × ℂ => |p.1 - heightPoly p.2| := by fun_prop
  refine ((isCompact_Icc (a := -(1 + η)) (b := 1 + η)).prod
    (isCompact_closedBall (1 : ℂ) (208 / 100))).of_isClosed_subset
      ((isClosed_le continuous_const h6).inter
        ((isClosed_le h6 continuous_const).inter (isClosed_le h7 continuous_const))) ?_
  rintro p ⟨-, h1, h2⟩
  have h3 := abs_le.1 h2
  have h4 : |heightPoly p.2| ≤ 3 / 10 := by
    rw [heightPoly_eq_coreHeight]
    refine abs_coreHeight_le ?_
    rw [Complex.normSq_apply] at h1
    simpa [sq] using h1
  have h5 := abs_le.1 h4
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  rw [← Complex.sq_norm] at h1
  exact le_of_pow_le_pow_left₀ two_ne_zero (by norm_num) h1

/-- The closed ring in real coordinates. -/
theorem mem_closedRing_iff {η : ℝ} {p : ℝ × ℂ} : p ∈ closedRing η ↔
    (192 / 100) ^ 2 ≤ (p.2.re - 1) ^ 2 + p.2.im ^ 2 ∧
      (p.2.re - 1) ^ 2 + p.2.im ^ 2 ≤ (208 / 100) ^ 2 ∧
        |p.1 - coreHeight (p.2.re - 1) p.2.im| ≤ η := by
  have e : Complex.normSq (p.2 - 1) = (p.2.re - 1) ^ 2 + p.2.im ^ 2 := by
    simp [Complex.normSq_apply, sq]
  rw [closedRing, mem_ofPred_eq, e, heightPoly_eq_coreHeight]

/-- The continued ordinate is at most the radius. -/
theorem arcRoot_le {x : ℝ} (hρ : 2 ≤ ρ) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100) : arcRoot ρ τ x ≤ ρ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by linarith) ?_
  rcases le_total (2 * τ) (ρ ^ 2 - x ^ 2) with h | h
  · rw [arcRoot_sq hτ h]
    linarith [sq_nonneg x]
  · exact (arcRoot_sq_le hτ h).trans (by nlinarith)

/-- The points of the closed ring have bounded coordinates. -/
theorem abs_le_of_mem_closedRing {η : ℝ} {p : ℝ × ℂ} (hp : p ∈ closedRing η) :
    |p.1| ≤ η + 3 / 10 ∧ |p.2.im| ≤ 208 / 100 := by
  obtain ⟨-, h1, h2⟩ := mem_closedRing_iff.1 hp
  have h3 := abs_add_le (p.1 - coreHeight (p.2.re - 1) p.2.im) (coreHeight (p.2.re - 1) p.2.im)
  rw [sub_add_cancel] at h3
  exact ⟨h3.trans (add_le_add h2 (abs_coreHeight_le h1)),
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (p.2.re - 1)]) (by norm_num)⟩

/-- **Vertical motions.**  An isotopy in the room pulls the upper or the lower half of the stretched
ring towards the parallel and the axis beyond it. -/
theorem exists_vertical (hε : ε = 1 ∨ ε = -1) (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hτ : 0 < τ)
    (hτ' : τ ≤ 1 / 100) (hθ : θ ∈ Ico (0 : ℝ) 1) (he : Continuous e) (hem : Monotone e)
    (he0 : ∀ x ≤ 311 / 200, e x = x) (he1 : e (63 / 40) = 303 / 40) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ room ∩ {p | 0 < ε * p.2.im} ∧
      (∀ t p, barWeight p.2.re = 0 → ψ.toFun t p = p) ∧
      ∀ p ∈ closedRing (1 / 5), 0 ≤ ε * p.2.im → p.2.re ∈ Icc (-(3 / 5)) (63 / 40) →
        ψ.toFun 1 (updRe (fun p => e p.2.re) p) = updRe (fun p => e p.2.re) p +
          (θ * barWeight (e p.2.re)) •
            (barCurve ρ τ ε (e p.2.re) - updRe (fun p => e p.2.re) p) := by
  let K : Set (ℝ × ℂ) :=
    {p | p ∈ closedRing (1 / 5) ∧ 0 ≤ ε * p.2.im ∧ p.2.re ∈ Icc (-(3 / 5) : ℝ) (63 / 40)}
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  have hK : IsCompact K := (isCompact_closedRing _).inter_right
    ((isClosed_le continuous_const (continuous_const.mul him)).inter (isClosed_Icc.preimage hre))
  have hst : Continuous (updRe fun p => e p.2.re) := by
    have := he.comp hre
    unfold updRe
    fun_prop
  have hμ : ContDiff ℝ ∞ barWeight :=
    (contDiff_step _ _).mul (contDiff_const.sub (contDiff_step _ _))
  obtain ⟨ψ, h1, h2, h3⟩ := exists_pull (ℓ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    (contDiff_barCurve (ρ := ρ) (ε := ε) hτ) (fun a => by simp [barCurve]) hμ barWeight_mem hθ
    (hK.image hst) (V := room ∩ {p | 0 < ε * p.2.im})
    (isOpen_room.inter (isOpen_lt continuous_const (continuous_const.mul him))) (by
      rintro _ ⟨p, ⟨hp, hp0, hp1, hp2⟩, rfl⟩ z ⟨a, s, ha, hs, has, rfl⟩
      obtain rfl : a = 1 - s := by linarith
      obtain ⟨h1, h2, h3⟩ := mem_closedRing_iff.1 hp
      obtain ⟨h4, h5⟩ := abs_le_of_mem_closedRing hp
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.reCLM_apply,
        updRe_snd_re]
      set X := e p.2.re with hX
      set Y := arcRoot ρ τ (X - 1) with hY
      have hY0 : 0 < Y := arcRoot_pos hτ
      have hYρ : Y ≤ ρ := arcRoot_le hρ hτ hτ'
      have hεY : |ε * Y| ≤ ρ := by
        rcases hε with rfl | rfl <;> simpa [abs_of_pos hY0] using hYρ
      have e1 : ((1 - s) • updRe (fun p => e p.2.re) p + s • barCurve ρ τ ε X).1 =
          (1 - s) * p.1 + s * ringHeight ρ (ε * Y) := rfl
      have e2 : ((1 - s) • updRe (fun p => e p.2.re) p + s • barCurve ρ τ ε X).2.re = X := by
        simp [updRe, barCurve]; ring
      have e3 : ((1 - s) • updRe (fun p => e p.2.re) p + s • barCurve ρ τ ε X).2.im =
          (1 - s) * p.2.im + s * (ε * Y) := by
        simp [updRe, barCurve, hY]
      have hu : (p.2.re - 1) ^ 2 ≤ 64 / 25 := by nlinarith
      refine ⟨mem_room ?_ ?_ ?_ fun h => ?_, ?_⟩
      · rw [e1]
        have h6 := abs_ringHeight_le (by linarith) hεY
        have h7 := abs_combo_sub_le (a := p.1) (b := ringHeight ρ (ε * Y)) (c := 0) (η := 1 / 2) hs'
          (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
        rw [sub_zero] at h7
        linarith
      · rw [e3]
        have h7 := abs_combo_sub_le (a := p.2.im) (b := ε * Y) (c := 0) (η := 208 / 100) hs'
          (by rwa [sub_zero]) (by rw [sub_zero]; linarith)
        rw [sub_zero] at h7
        linarith
      · rw [e2]
        have := hem hp2
        linarith
      · rw [e2] at h
        have h6 : p.2.re ≤ 311 / 200 := by
          by_contra h6
          have h7 := hem (not_le.1 h6).le
          rw [he0 _ le_rfl] at h7
          linarith
        have hXp : X = p.2.re := he0 _ h6
        have hYs : (p.2.re - 1) ^ 2 + Y ^ 2 = ρ ^ 2 := by
          rw [hY, arcRoot_sq hτ (by rw [hXp]; nlinarith), hXp]; ring
        rw [mem_closedRing_iff, e1, e2, e3, hXp]
        obtain ⟨a1, a2, a3⟩ := vertical_mem' hε hρ hρ' hu h1 h2 hp0 h3 hY0.le hYs hs'
        exact ⟨a1, a2, a3.trans (by norm_num)⟩
      · have h6 : 0 < ε * p.2.im := by
          refine hp0.lt_of_ne fun h6 => ?_
          have h7 : p.2.im = 0 := by
            rcases hε with rfl | rfl <;> linarith
          rw [h7] at h1
          linarith
        have h7 : ε * ((1 - s) * p.2.im + s * (ε * Y)) = (1 - s) * (ε * p.2.im) + s * Y := by
          rcases hε with rfl | rfl <;> ring
        rw [mem_ofPred_eq, e3, h7]
        rcases hs.eq_or_lt with rfl | hs
        · simpa using h6
        · exact add_pos_of_nonneg_of_pos (mul_nonneg ha h6.le) (mul_pos hs hY0))
  exact ⟨ψ, h1, h2, fun p hp h4 h5 => by
    simpa using h3 _ (mem_image_of_mem (updRe fun p => e p.2.re) (show p ∈ K from ⟨hp, h4, h5⟩))⟩

/-- **The horizontal motion.**  An isotopy in the room pulls the left half of the ring towards the
parallel. -/
theorem exists_horizontal (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hτ : 0 < τ) (hτ' : τ ≤ 1 / 100)
    (hθ : θ ∈ Ico (0 : ℝ) 1) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ room ∩ {p | p.2.re < 1 / 4} ∧
      (∀ t p, capWeight p.2.im = 0 → ψ.toFun t p = p) ∧
      ∀ p ∈ closedRing (27 / 100), p.2.re ≤ 0 → |p.2.im| ≤ 8 / 5 →
        ψ.toFun 1 p = p + (θ * capWeight p.2.im) • (capCurve ρ τ p.2.im - p) := by
  let K : Set (ℝ × ℂ) := {p | p ∈ closedRing (27 / 100) ∧ p.2.re ≤ 0 ∧ |p.2.im| ≤ 8 / 5}
  have hre : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun p : ℝ × ℂ => p.2.im := Complex.continuous_im.comp continuous_snd
  have hK : IsCompact K := (isCompact_closedRing _).inter_right
    ((isClosed_le hre continuous_const).inter (isClosed_le him.abs continuous_const))
  have hμ : ContDiff ℝ ∞ capWeight :=
    contDiff_const.sub ((contDiff_step _ _).comp (contDiff_id.pow 2))
  obtain ⟨ψ, h1, h2, h3⟩ := exists_pull (ℓ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
    (contDiff_capCurve (ρ := ρ) hτ) (fun a => by simp [capCurve]) hμ capWeight_mem hθ hK
    (V := room ∩ {p | p.2.re < 1 / 4}) (isOpen_room.inter (isOpen_lt hre continuous_const)) (by
      rintro p ⟨hp, hp0, hp1⟩ z ⟨a, s, ha, hs, has, rfl⟩
      obtain rfl : a = 1 - s := by linarith
      obtain ⟨h1, h2, h3⟩ := mem_closedRing_iff.1 hp
      obtain ⟨h4, h5⟩ := abs_le_of_mem_closedRing hp
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
      have hy2 : p.2.im ^ 2 ≤ (8 / 5) ^ 2 := sq_le_sq' (by linarith [abs_le.1 hp1]) (abs_le.1 hp1).2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', Complex.imCLM_apply]
      set v := arcRoot ρ τ p.2.im with hv
      have hv2 : v ^ 2 + p.2.im ^ 2 = ρ ^ 2 := by
        rw [hv, arcRoot_sq hτ (by nlinarith)]; ring
      have e1 : ((1 - s) • p + s • capCurve ρ τ p.2.im).1 =
          (1 - s) * p.1 + s * ringHeight ρ p.2.im := rfl
      have e2 : ((1 - s) • p + s • capCurve ρ τ p.2.im).2.re =
          1 + ((1 - s) * (p.2.re - 1) - s * v) := by
        simp [capCurve, hv]; ring
      have e3 : ((1 - s) • p + s • capCurve ρ τ p.2.im).2.im = p.2.im := by
        simp [capCurve]; ring
      obtain ⟨a1, a2, a3, a4⟩ := horizontal_mem hρ hρ' (by linarith) h1 h2 hp1 h3
        (arcRoot_pos hτ).le hv2 hs'
      refine ⟨mem_room ?_ ?_ ?_ fun _ => ?_, ?_⟩
      · rw [e1]
        have h6 := abs_ringHeight_le (ρ := ρ) (y := p.2.im) (by linarith) (by linarith)
        have h7 := abs_combo_sub_le (a := p.1) (b := ringHeight ρ p.2.im) (c := 0) (η := 57 / 100)
          hs' (by rw [sub_zero]; linarith) (by rw [sub_zero]; linarith)
        rw [sub_zero] at h7
        linarith
      · rw [e3]; linarith
      · rw [e2]; linarith
      · rw [mem_closedRing_iff, e1, e2, e3, add_sub_cancel_left]
        exact ⟨a2, a3, a4⟩
      · rw [mem_ofPred_eq, e2]; linarith)
  exact ⟨ψ, h1, h2, fun p hp h4 h5 => h3 p ⟨hp, h4, h5⟩⟩

end FurtherNotions.NullClaspers.LoopCut

end

/-
A loop round the feet of the cap slides over it and contracts.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.CurveFamilies
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.CapLayer
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Opposite.Fit

/-!
# Sliding a loop over the cap

Let the innermost strand directed against the component go round the feet of the cap of the
innermost one directed like it, below the radius `1/2`.  Raise the loop until it surrounds the
whole cap, move it to radii above the cap, where only the other strands and the start of the
return are left, and contract it.  So the loop followed by the cap has the map of the cap.

## Main definitions and results

* `FurtherProofs.LasagnaBraid.Opposite.slideLoop`: the moving strand at each stage.
* `FurtherProofs.LasagnaBraid.Opposite.totalMap_cap_comp_loop`: the loop disappears.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter Function
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} {l : Fin m}

/-- The function under the loop at the stage `s`. -/
def stageBottom (ν δ₀ s x : ℝ) : ℝ :=
  δ₀ * ((1 - Real.smoothTransition (4 * s - 2)) * bottomArc ν x +
    Real.smoothTransition (4 * s - 2) * (x + 1 / 2) ^ 2)

/-- How high the loop is raised at the stage `s`. -/
def stageLift (δ₀ s : ℝ) : ℝ := 5 * δ₀ + (3 - 5 * δ₀) * Real.smoothTransition (4 * s)

/-- The radius at which the loop starts at the stage `s`. -/
def stageBand (s : ℝ) : ℝ := 1 / 3 + 7 / 20 * Real.smoothTransition (4 * s - 1)

/-- The strand that goes round, at the stage `s` and the radius `ρ`. -/
def slideLoop (X ν δ₀ s ρ : ℝ) : ℂ :=
  ((1 - Real.smoothTransition (4 * s - 3) : ℝ) : ℂ) *
    (loopPlace X (11 / 20) (stageBottom ν δ₀ s) (stageLift δ₀ s) (20 * (ρ - stageBand s)) + 1 / 2) -
    1 / 2

/-- The paths of the strands at the stage `s`: the innermost negative one goes round. -/
def slidePaths (hn : 0 < k.2 l) (X ν δ₀ s : ℝ) : Strand k → ℝ → ℂ :=
  update (Shape.constPath k) (innerNeg hn) (slideLoop X ν δ₀ s)

variable {X ν δ₀ δ β : ℝ} {hp : 0 < k.1 l} {hn : 0 < k.2 l}

/-- The sliding loop is smooth in stage and radius. -/
theorem contDiff_slideLoop (X ν δ₀ : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => slideLoop X ν δ₀ q.1 q.2 := by
  have st : ∀ c : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.smoothTransition (4 * q.1 - c) :=
    fun c => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hu : ContDiff ℝ ∞ fun q : ℝ × ℝ => 20 * (q.2 - stageBand q.1) :=
    contDiff_const.mul (contDiff_snd.sub (contDiff_const.add (contDiff_const.mul (st 1))))
  have hx := (contDiff_loopRe X (11 / 20)).comp hu
  have hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => stageLift δ₀ q.1 :=
    contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)))
  have hQ : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      stageBottom ν δ₀ q.1 (loopRe X (11 / 20) (20 * (q.2 - stageBand q.1))) :=
    contDiff_const.mul (((contDiff_const.sub (st 2)).mul ((contDiff_bottomArc ν).comp hx)).add
      ((st 2).mul ((hx.add contDiff_const).pow 2)))
  have hi := hQ.add (hA.mul (contDiff_loopRise.comp hu))
  have hL : ContDiff ℝ ∞ fun q : ℝ × ℝ => loopPlace X (11 / 20) (stageBottom ν δ₀ q.1)
      (stageLift δ₀ q.1) (20 * (q.2 - stageBand q.1)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hx.prodMk hi)
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (st 3))).mul
    (hL.add contDiff_const)).sub contDiff_const

/-- Outside its band of radii the strand stands still. -/
theorem slideLoop_eq_of_outside (X ν δ₀ : ℝ) {s ρ : ℝ}
    (h : ρ ≤ stageBand s ∨ stageBand s + 1 / 20 ≤ ρ) :
    slideLoop X ν δ₀ s ρ = -(1 / 2) := by
  rw [slideLoop, loopPlace_of_le (by simp [stageBottom, bottomArc]) _ (by
    rcases h with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith))]
  ring

/-- The bands start between `1/3` and `41/60`. -/
theorem stageBand_mem (s : ℝ) : stageBand s ∈ Icc (1 / 3 : ℝ) (41 / 60) := by
  have := Real.smoothTransition.nonneg (4 * s - 1)
  have := Real.smoothTransition.le_one (4 * s - 1)
  constructor <;> simp only [stageBand] <;> linarith

/-- At the last stage the loop is constant. -/
theorem slideLoop_one (X ν δ₀ ρ : ℝ) : slideLoop X ν δ₀ 1 ρ = -(1 / 2) := by
  rw [slideLoop, Real.smoothTransition.one_of_one_le (by norm_num)]
  simp

variable (hfit : LoopFit hp β X ν δ₀ δ)
include hfit

/-- The function under the loop is small. -/
theorem abs_stageBottom_le (s : ℝ) {x : ℝ} (hx : x ∈ Icc X (11 / 20)) :
    |stageBottom ν δ₀ s x| ≤ 3 * δ₀ := by
  have hX := hfit.left_mem
  have hν := hfit.root_mem
  have hR := copyRadius_mem_Ico (k.2 l)
  have h3 := abs_bottomArc_le (ν := ν) (x := x) ⟨by linarith [hν.1, hR.2], by linarith [hν.2]⟩
    ⟨by linarith [hX.1, hx.1], by linarith [hx.2]⟩
  have hsq : |(x + 1 / 2) ^ 2| ≤ 3 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hX.1, hx.1, hx.2]
  have h0 := Real.smoothTransition.nonneg (4 * s - 2)
  have h1 := Real.smoothTransition.le_one (4 * s - 2)
  rw [stageBottom, abs_mul, abs_of_pos hfit.scale_mem.1, mul_comm 3 δ₀]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hfit.scale_mem.1.le
  obtain ⟨a1, a2⟩ := abs_le.1 h3
  obtain ⟨b1, b2⟩ := abs_le.1 hsq
  constructor <;> nlinarith

/-- The bounds of the raising. -/
theorem stageLift_mem (s : ℝ) : stageLift δ₀ s ∈ Icc (5 * δ₀) 3 := by
  have h0 := Real.smoothTransition.nonneg (4 * s)
  have h1 := Real.smoothTransition.le_one (4 * s)
  have := hfit.scale_le
  constructor <;> simp only [stageLift] <;> nlinarith

/-- The moving strand stays left of `11/20`. -/
theorem re_slideLoop_le (s ρ : ℝ) : (slideLoop X ν δ₀ s ρ).re ≤ 11 / 20 := by
  have hX : X ≤ -(1 / 2) := by
    linarith [hfit.left_mem.2, (copyRadius_mem_Ico (k.2 l)).1]
  obtain ⟨⟨-, h2⟩, -⟩ := loopPlace_cases hX (show -(1 / 2 : ℝ) ≤ 11 / 20 by norm_num)
    (Q := stageBottom ν δ₀ s) (A := stageLift δ₀ s) (u := 20 * (ρ - stageBand s)) rfl
  have h0 := Real.smoothTransition.nonneg (4 * s - 3)
  have h1 := Real.smoothTransition.le_one (4 * s - 3)
  simp only [slideLoop, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re]
  norm_num
  nlinarith

/-- The moving strand meets no other strand. -/
theorem slideLoop_ne_point {c : Strand k} (hc : c.1 = l) (hcP : c ≠ innerPos hp)
    (hca : c ≠ innerNeg hn) (s ρ : ℝ) : slideLoop X ν δ₀ s ρ ≠ c.point := by
  intro e
  have hX : X ≤ -(1 / 2) := by
    linarith [hfit.left_mem.2, (copyRadius_mem_Ico (k.2 l)).1]
  have hδ := hfit.scale_mem.1
  have hca' : c.point ≠ -(1 / 2) := fun h => hca (Strand.point_injective hc (by
    rw [point_innerNeg, h]; push_cast; ring))
  have him : c.point.im = 0 := by rw [← Strand.ofReal_re_point, Complex.ofReal_im]
  rcases hfit.others c hc hcP with h | h
  · linarith [re_slideLoop_le hfit s ρ, congrArg Complex.re e]
  set L := loopPlace X (11 / 20) (stageBottom ν δ₀ s) (stageLift δ₀ s) (20 * (ρ - stageBand s))
    with hL
  rcases le_or_gt s (3 / 4) with hs | hs
  · have e' : L = c.point := by
      rw [← e, slideLoop, Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp [L]
    obtain ⟨-, g⟩ := loopPlace_cases hX (by norm_num) e'
    have hmem : c.point.re ∈ Ioo X (11 / 20) :=
      ⟨by linarith [hfit.left_mem.2, hfit.root_mem.1, h.1], by linarith [h.2]⟩
    have hlt : c.point.re < -(1 / 2) := lt_of_le_of_ne h.2 fun h' => hca' (by
      rw [← Strand.ofReal_re_point, h']; push_cast; ring)
    have hq : 0 < stageBottom ν δ₀ s c.point.re := by
      have h0 := Real.smoothTransition.nonneg (4 * s - 2)
      have h1 := Real.smoothTransition.le_one (4 * s - 2)
      refine mul_pos hδ ?_
      have hb : 0 < bottomArc ν c.point.re :=
        mul_pos_of_neg_of_neg (by linarith) (by linarith [h.1])
      have hsq : 0 < (c.point.re + 1 / 2) ^ 2 := pow_two_pos_of_ne_zero (by linarith)
      rcases eq_or_lt_of_le h0 with hh | hh
      · rw [← hh]; simpa using hb
      · nlinarith [mul_pos hh hsq, mul_nonneg (sub_nonneg.2 h1) hb.le]
    rcases g hmem with g' | g' <;> rw [him] at g'
    · linarith
    · linarith [(stageLift_mem hfit s).1]
  · have h2 : Real.smoothTransition (4 * s - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have e2 : (1 - Real.smoothTransition (4 * s - 3)) * L.im = 0 := by
      have := congrArg Complex.im e
      rw [him, slideLoop, ← hL] at this
      simpa [Complex.im_ofReal_mul] using this
    rcases mul_eq_zero.1 e2 with g | g
    · apply hca'
      rw [← e, slideLoop, g]
      simp
    · simp only [L, loopPlace, stageBottom, h2] at g
      set x := loopRe X (11 / 20) (20 * (ρ - stageBand s))
      have hx : x + 1 / 2 = 0 := by
        have g1 := mul_nonneg (hδ.le.trans (by linarith [(stageLift_mem hfit s).1] :
          δ₀ ≤ stageLift δ₀ s)) (loopRise_mem (20 * (ρ - stageBand s))).1
        have g2 : δ₀ * (x + 1 / 2) ^ 2 = 0 := by nlinarith [mul_nonneg hδ.le (sq_nonneg (x + 1 / 2))]
        simpa [hδ.ne'] using g2
      apply hca'
      have hre : L.re = -(1 / 2) := by
        show x = _
        linarith
      have him' : L.im = 0 := by
        simp only [L, loopPlace, stageBottom, h2]
        exact g
      have eL : L = -(1 / 2) := Complex.ext (by rw [hre]; norm_num) (by rw [him']; norm_num)
      rw [← e, slideLoop, ← hL, eL]
      ring

/-- Before the band is above the cap the moving strand avoids the places above the parabola and
below height `1`, which are below the axis until it has risen. -/
theorem slideLoop_ne_of_low {s : ℝ} (hs : s ≤ 1 / 2) {z : ℂ} (hre : z.re ∈ Ioo X (11 / 20))
    (hb : δ₀ * bottomArc ν z.re < z.im) (hh : z.im ≤ 0 ∨ 1 / 4 ≤ s ∧ z.im < 1) (ρ : ℝ) :
    slideLoop X ν δ₀ s ρ ≠ z := by
  intro e
  have hX : X ≤ -(1 / 2) := by
    linarith [hfit.left_mem.2, (copyRadius_mem_Ico (k.2 l)).1]
  have h2 : Real.smoothTransition (4 * s - 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have e' : loopPlace X (11 / 20) (stageBottom ν δ₀ s) (stageLift δ₀ s)
      (20 * (ρ - stageBand s)) = z := by
    rw [← e, slideLoop, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  obtain ⟨-, g⟩ := loopPlace_cases hX (by norm_num) e'
  have hq : stageBottom ν δ₀ s z.re = δ₀ * bottomArc ν z.re := by simp [stageBottom, h2]
  have habs := abs_le.1 (abs_stageBottom_le hfit s (Ioo_subset_Icc_self hre))
  have hδ := hfit.scale_mem.1
  rcases g hre with g' | g'
  · linarith
  · rcases hh with hh | ⟨hs', hh⟩
    · linarith [(stageLift_mem hfit s).1]
    · have h3 : stageLift δ₀ s = 3 := by
        simp only [stageLift, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s by linarith)]
        ring
      linarith [hfit.scale_le]

/-- **The strands of each stage keep off the cap.** -/
theorem isCapStrands_slidePaths (hβ : β ∈ Ioc (0 : ℝ) (1 / 16)) (s : ℝ) :
    IsCapStrands (innerPos hp) β δ (slidePaths hn X ν δ₀ s) := by
  set P := innerPos hp with hPdef
  set a := innerNeg hn with hadef
  have hπ := Real.pi_gt_three
  obtain ⟨hδ, hδβ⟩ := hfit.tail_mem
  have haP : a ≠ P := innerNeg_ne_innerPos hp hn
  have ha : slidePaths hn X ν δ₀ s a = slideLoop X ν δ₀ s := update_self ..
  have hne : ∀ c, c ≠ a → slidePaths hn X ν δ₀ s c = Shape.constPath k c := fun c hc =>
    update_of_ne hc ..
  have hneg : (-(1 / 2) : ℂ) = a.point := by
    rw [hadef, point_innerNeg]; push_cast; ring
  have hband := stageBand_mem s
  have hout : ∀ ρ : ℝ, ρ ≤ 1 / 4 ∨ 9 / 10 ≤ ρ → slideLoop X ν δ₀ s ρ = a.point := fun ρ hρ => by
    rw [slideLoop_eq_of_outside X ν δ₀ (by
      rcases hρ with h | h
      · exact .inl (by linarith [hband.1])
      · exact .inr (by linarith [hband.2])), hneg]
  have hoff : ∀ c : Strand k, c.1 = l → c ≠ P → ∀ b, ∀ t ∈ Icc (capLo b) (capHi β b),
      c.point ≠ (capPath P β δ b t).2 := by
    intro c hc hcP b t ht e
    have harc : ∀ θ ∈ Icc (0 : ℝ) Real.pi, c.point ≠ strandPoint P θ := fun θ hθ h =>
      point_notMem_arc c hc (h ▸ strandPoint_image P ▸ mem_image_of_mem _ hθ)
    rcases capPath_cases P hδ hβ hδβ b ht with ⟨e', -⟩ | ⟨-, gc⟩
    · rw [e'] at e
      exact strandPlace_ne P hc hcP t e.symm
    · rcases gc with ⟨-, -, ep, -⟩ | ⟨-, -, -, θ, hθ, eθ⟩ | ⟨-, -, -, θ, hθ, eθ⟩
      · exact hcP (Strand.point_injective hc (e.trans ep))
      · exact harc θ ⟨hθ.1, by linarith [hθ.2, hβ.2]⟩ (e.trans eθ)
      · exact harc θ ⟨by linarith [hθ.1, hβ.2], hθ.2⟩ (e.trans eθ)
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_, fun c c' hc hc' ρ _ hcc e => ?_,
    fun c hc hcl b t ht => ?_⟩
  · rcases eq_or_ne c a with rfl | h
    · rw [ha]
      have h' : ContDiff ℝ ∞ ((fun q : ℝ × ℝ => slideLoop X ν δ₀ q.1 q.2) ∘ fun x : ℝ => (s, x)) :=
        (contDiff_slideLoop X ν δ₀).comp (contDiff_const.prodMk contDiff_id)
      simpa only [Function.comp_def] using h'
    · rw [hne c h]
      exact contDiff_const
  · rcases eq_or_ne c a with rfl | h
    · rw [ha, hout _ (.inl le_rfl)]
    · rw [hne c h]; rfl
  · rcases eq_or_ne c a with rfl | h
    · rw [ha, hout _ (.inr (by norm_num))]
    · rw [hne c h]; rfl
  · rcases eq_or_ne c a with rfl | h <;> rcases eq_or_ne c' a with rfl | h'
    · rfl
    · rw [ha, hne c' h'] at e
      exact absurd e (slideLoop_ne_point hfit hcc.symm hc' h' s ρ)
    · rw [ha, hne c h] at e
      exact absurd e.symm (slideLoop_ne_point hfit hcc hc h s ρ)
    · rw [hne c h, hne c' h'] at e
      exact Strand.point_injective hcc e
  rcases eq_or_ne c a with rfl | h
  swap
  · rw [hne c h]
    exact hoff c hcl hc b t ht
  rw [ha]
  set ρ := (capPath P β δ b t).1 with hρ
  by_cases hin : ρ ≤ stageBand s ∨ stageBand s + 1 / 20 ≤ ρ
  · rw [slideLoop_eq_of_outside X ν δ₀ hin, hneg]
    exact hoff a rfl haP b t ht
  rw [not_or, not_le, not_le] at hin
  cases b
  · have ht' : -(5 * Real.pi / 2) ≤ t := ht.1
    rcases capPath_cases P hδ hβ hδβ false ht with ⟨e', g, gh, gf, -⟩ | ⟨gl, gc⟩
    · obtain ⟨ht0, hh⟩ := gf rfl
      have hρ23 : 1 / 2 ≤ ρ ∧ ρ ≤ 2 / 3 := by
        rw [hρ, e', zigPath]
        have := div_nonneg gh.1 (by positivity : (0 : ℝ) ≤ 6 * Real.pi)
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 6 * Real.pi)).2
          (show height β t ≤ 1 / 6 * (6 * Real.pi) by linarith)
        constructor <;> linarith
      have hs : 1 / 4 < s := by
        by_contra hs
        have : stageBand s = 1 / 3 := by
          simp [stageBand, Real.smoothTransition.zero_of_nonpos (show 4 * s - 1 ≤ 0 by linarith)]
        linarith [hin.2]
      have hs' : s ≤ 1 / 2 := by
        by_contra hs'
        have : stageBand s = 41 / 60 := by
          rw [stageBand, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith)]
          norm_num
        linarith [hin.1]
      rw [e']
      obtain ⟨h1, h2, -⟩ := hfit.cap t ⟨ht', by linarith⟩
      exact slideLoop_ne_of_low hfit hs' h1 h2 (.inr ⟨hs.le, lt_of_le_of_lt
        ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_strandPlace_lt_one P t)⟩) ρ
    · have hs : s ≤ 1 / 2 := by
        by_contra hs
        have : stageBand s = 41 / 60 := by
          rw [stageBand, Real.smoothTransition.one_of_one_le (show 1 ≤ 4 * s - 1 by linarith)]
          norm_num
        linarith [hin.1, gl.2]
      have key : ∀ x ∈ Icc (-(5 * Real.pi / 2)) (2 * δ), (strandPlace P x).im ≤ 0 →
          slideLoop X ν δ₀ s ρ ≠ strandPlace P x := fun x hx him => by
        obtain ⟨h1, h2, -⟩ := hfit.cap x hx
        exact slideLoop_ne_of_low hfit hs h1 h2 (.inl him) ρ
      rcases gc with ⟨-, h', ep, -⟩ | ⟨-, -, -, θ, hθ, eθ⟩ | ⟨h', -⟩
      · have eP := strandPlace_of_outside P (t := t) (.inl (by linarith))
        rw [ep, ← eP]
        exact key t ⟨ht', by linarith⟩ (by rw [eP, hPdef, point_innerPos, Complex.ofReal_im])
      · have eP := strandPlace_of_mem P (t := θ) ⟨by linarith [hθ.1], by linarith [hθ.2, hβ.2]⟩
        rw [eθ, ← eP]
        exact key θ ⟨by linarith [hθ.1], hθ.2⟩ ((hfit.cap θ ⟨by linarith [hθ.1], hθ.2⟩).2.2 hθ.1)
      · exact absurd h' (by simp)
  · intro e
    have hre' := re_slideLoop_le hfit s ρ
    rw [e] at hre'
    obtain ⟨θ, hθ, eθ⟩ : ∃ θ ∈ Icc (Real.pi - 1 / 8) (Real.pi + 1 / 8),
        (capPath P β δ true t).2 = strandPlace P θ := by
      rcases capPath_cases P hδ hβ hδβ true ht with ⟨e', g, gh, -, gt⟩ | ⟨gl, gc⟩
      · refine ⟨t, ⟨by linarith [gt rfl], ?_⟩, by rw [e']; rfl⟩
        by_contra hlt
        have hh : height β t = t + Real.pi := by
          rw [height, step_of_ge hβ.1 (by linarith [hβ.2])]; ring
        have h6 : (0 : ℝ) < 6 * Real.pi := by positivity
        have : ρ = 1 / 2 + height β t / (6 * Real.pi) := by rw [hρ, e']; rfl
        have : 1 / 4 < height β t / (6 * Real.pi) := by
          rw [hh, lt_div_iff₀ h6]
          linarith [gt rfl]
        linarith [hin.2, hband.2]
      · rcases gc with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, -, -, θ, hθ, eθ⟩
        iterate 2 exact absurd h' (by simp)
        refine ⟨θ, ⟨by linarith [hθ.1, hβ.2], by linarith [hθ.2]⟩, ?_⟩
        rw [eθ, strandPlace_of_mem P ⟨by linarith [hθ.1, hβ.2], by linarith [hθ.2]⟩]
    rw [eθ] at hre'
    linarith [hfit.return_re θ hθ]

/-- **The loop slides over the cap and contracts.** -/
theorem totalMap_cap_comp_loop (hβ : β ∈ Ioc (0 : ℝ) (1 / 16))
    (hre : ∀ t, |t| ≤ β → (deriv (strandPoint (innerPos hp)) t).re ≠ 0)
    (hinj : InjOn (zigCurve (innerPos hp) β)
      (signedIcc (innerPos hp).direction (-(2 * Real.pi)) (2 * Real.pi)))
    (A : Theory.{v} R N)
    {C : Diagram (fun _ : Unit => cable T (addPair k l)) (cable T k)}
    (hCb : ∀ x, (C.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hC : C.surface.HasShape T (otherShape (innerPos hp) (Icc (1 / 2) 1) ∪
      (Shape.arc l (zigCurve (innerPos hp) β) (signedIcc (innerPos hp).direction (-Real.pi) 0) ∪
        Shape.arc l (zigCurve (innerPos hp) β)
          (signedIcc (innerPos hp).direction Real.pi (2 * Real.pi)))))
    {E E₀ : Diagram (fun _ : Unit => cable T (addPair k l)) (cable T (addPair k l))}
    (hEb : ∀ x, (E.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE : E.surface.HasShape T (Shape.strands (addPair k l)
      (extendPaths (innerPos hp) (fun c ρ => slidePaths hn X ν δ₀ 0 c (ρ / 2))
        (fun ρ => tail (innerPos hp) δ (startSlope β) 0 (ρ / 2))
        fun ρ => tail (innerPos hp) δ 1 Real.pi (ρ / 2)) (Icc (1 / 2) 1)))
    (hE₀b : ∀ x, (E₀.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hE₀ : E₀.surface.HasShape T (Shape.strands (addPair k l)
      (extendPaths (innerPos hp) (fun c _ => c.point)
        (fun ρ => tail (innerPos hp) δ (startSlope β) 0 (ρ / 2))
        fun ρ => tail (innerPos hp) δ 1 Real.pi (ρ / 2)) (Icc (1 / 2) 1))) :
    A.totalMap C ∘ₗ A.totalMap E = A.totalMap C ∘ₗ A.totalMap E₀ := by
  set P := innerPos hp
  set a := innerNeg hn
  obtain ⟨hδ, hδβ⟩ := hfit.tail_mem
  have hprof := fun s => isProfile_capLayer P hδ hβ hδβ hre hinj
    (isCapStrands_slidePaths (hn := hn) hfit hβ s)
  have hdiag := fun s => (hprof s).exists_diagram T (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  have hone : slidePaths hn X ν δ₀ 1 = Shape.constPath k := by
    funext c
    rcases eq_or_ne c a with rfl | h
    · rw [slidePaths, update_self]
      funext ρ
      rw [slideLoop_one]
      show _ = Strand.point _
      rw [point_innerNeg]; push_cast; ring
    · rw [slidePaths, update_of_ne h]
  obtain ⟨X₁, hX₁b, hX₁⟩ := hdiag 1
  obtain ⟨X₀, hX₀b, hX₀⟩ := hdiag 0
  have hP : ∀ s, slidePaths hn X ν δ₀ s P = Shape.constPath k P := fun s =>
    update_of_ne (innerNeg_ne_innerPos hp hn).symm ..
  have hhigh : ∀ c, ∀ ρ : ℝ, 9 / 20 ≤ ρ → slidePaths hn X ν δ₀ 0 c ρ = c.point := fun c ρ hρ => by
    rcases eq_or_ne c a with rfl | h
    · rw [slidePaths, update_self, slideLoop_eq_of_outside X ν δ₀ (.inr (by
        rw [stageBand, Real.smoothTransition.zero_of_nonpos (by norm_num)]
        linarith)), point_innerNeg]
      push_cast; ring
    · rw [slidePaths, update_of_ne h]; rfl
  have e0 := totalMap_capLayer_eq P hδ hβ hδβ hre A
    (isCapStrands_slidePaths (hn := hn) hfit hβ 0).contDiff (hP 0) hhigh hCb hC hEb hE hX₀b hX₀
  have e1 : A.totalMap X₁ = A.totalMap C ∘ₗ A.totalMap E₀ := by
    refine totalMap_capLayer_eq P hδ hβ hδβ hre A
      (isCapStrands_slidePaths (hn := hn) hfit hβ 1).contDiff (hP 1) (fun c ρ _ => by rw [hone]; rfl)
      hCb hC hE₀b ?_ hX₁b hX₁
    rw [hone]
    exact hE₀
  rw [← e0, ← e1]
  refine (A.totalMap_eq_of_curveFamily (c := fun α s u =>
      capLayerCurves P β δ (slidePaths hn X ν δ₀ s) α u) (comp := capLayerComp P) (η := 1 / 20)
    (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num) ?_ (fun s _ => hdiag s) X₀ X₁ hX₀b hX₁b
    hX₀ hX₁).symm
  refine ⟨?_, fun α s _ => (hprof s).mem_Icc α, fun α s _ u hu => (hprof s).mem_Ioo α u
    ⟨by linarith [hu.1], by linarith [hu.2]⟩, fun α s _ => (hprof s).re_ne_zero α,
    fun s _ => (hprof s).injective, ?_⟩
  · have hsr : ∀ c : Strand k, ContDiff ℝ ∞ fun q : ℝ × ℝ => Shape.strandRadius (1 / 4) c q.2 :=
      fun c => contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    rintro (⟨c, hc⟩ | b)
    · rcases eq_or_ne c a with rfl | h
      · have e : (fun q : ℝ × ℝ => capLayerCurves P β δ (slidePaths hn X ν δ₀ q.1)
            (.inl ⟨a, hc⟩) q.2) = fun q => (Shape.strandRadius (1 / 4) a q.2,
              slideLoop X ν δ₀ q.1 (Shape.strandRadius (1 / 4) a q.2)) := funext fun q => by
          simp [capLayerCurves, slidePaths, a]
        rw [e]
        exact (hsr a).prodMk ((contDiff_slideLoop X ν δ₀).comp (contDiff_fst.prodMk (hsr a)))
      · have e : (fun q : ℝ × ℝ => capLayerCurves P β δ (slidePaths hn X ν δ₀ q.1)
            (.inl ⟨c, hc⟩) q.2) = fun q => (Shape.strandRadius (1 / 4) c q.2, c.point) :=
          funext fun q => by
            show (_, slidePaths hn X ν δ₀ q.1 c _) = _
            rw [slidePaths, update_of_ne h]; rfl
        rw [e]
        exact (hsr c).prodMk contDiff_const
    · exact ((contDiff_capPath P hδ hβ hδβ b).comp (contDiff_const.add
        (contDiff_const.mul (contDiff_id.sub contDiff_const)))).comp contDiff_snd
  · rintro (⟨c, hc⟩ | b) u hu hu' s s'
    · show (_, slidePaths hn X ν δ₀ s c _) = (_, slidePaths hn X ν δ₀ s' c _)
      rcases eq_or_ne c a with rfl | h
      swap
      · rw [show slidePaths hn X ν δ₀ s c = Shape.constPath k c from update_of_ne h ..,
          show slidePaths hn X ν δ₀ s' c = Shape.constPath k c from update_of_ne h ..]
      have hr : Shape.strandRadius (1 / 4) a u ≤ 1 / 3 ∨
          41 / 60 + 1 / 20 ≤ Shape.strandRadius (1 / 4) a u := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hu'
        simp only [Shape.strandRadius, show a.direction = -1 from rfl]
        rcases hu' with h | h
        · right; linarith
        · left; linarith
      rw [show slidePaths hn X ν δ₀ s a = slideLoop X ν δ₀ s from update_self ..,
        show slidePaths hn X ν δ₀ s' a = slideLoop X ν δ₀ s' from update_self ..]
      refine Prod.ext rfl ((slideLoop_eq_of_outside X ν δ₀ ?_).trans
        (slideLoop_eq_of_outside X ν δ₀ ?_).symm) <;>
        rcases hr with h | h <;>
        first | exact .inl (h.trans (stageBand_mem _).1) |
          exact .inr ((add_le_add (stageBand_mem _).2 le_rfl).trans h)
    · rfl

end FurtherProofs.LasagnaBraid.Opposite

end

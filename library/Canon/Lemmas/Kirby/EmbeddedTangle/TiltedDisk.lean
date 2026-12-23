/-
Vertical strands with one dotted unknot that is drawn in front of them and behind them.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.VerticalStrands
import Canon.Lemmas.StatementNotions.RelativeCobordism.ErasedDots
import Canon.Lemmas.Tangle.ProductGeneric
import Canon.StatementNotions.DrawnTangle

/-!
# Tilted disks in a row of vertical strands

A disk that rises towards the back and spreads between the strands of a vertical tangle is a
spanning disk, and its boundary has a planar diagram together with the strands.

## Main definitions

* `Kirby.tiltedDisk φ b c k`: the disk; the function `φ` gives the first coordinate.

## Main results

* `Kirby.areSpanningDisks_tiltedDisk`
* `Kirby.hasRegularProjection_of_tiltedDisk`
-/

open Metric Set TangleB StatementNotions
open scoped ContDiff Real

noncomputable section

namespace Kirby

variable {a : ℕ} {T : TangleB a 0} {L : List (ℝ × Bool)} {φ : ℝ → ℝ} {b c k h : ℝ}

/-- A disk in the plane `z = c + (k / b) y`, with the first coordinate `φ`. -/
def tiltedDisk (φ : ℝ → ℝ) (b c k : ℝ) (w : ℂ) : ℝ × ℝ × ℝ :=
  (φ w.re, b * w.im, c + k * w.im)

theorem contDiff_tiltedDisk (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (tiltedDisk φ b c k) := by
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact (hφ.comp h1).prodMk ((contDiff_const.mul h2).prodMk (contDiff_const.add
    (contDiff_const.mul h2)))

theorem fderiv_tiltedDisk (hφ : ContDiff ℝ ∞ φ) (w v : ℂ) :
    fderiv ℝ (tiltedDisk φ b c k) w v = (deriv φ w.re * v.re, b * v.im, k * v.im) := by
  have h1 : HasFDerivAt Complex.re Complex.reCLM w := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt Complex.im Complex.imCLM w := Complex.imCLM.hasFDerivAt
  have h3 := ((hφ.differentiable (by simp) w.re).hasDerivAt.comp_hasFDerivAt w h1).prodMk
    ((h2.const_mul b).prodMk ((h2.const_mul k).const_add c))
  rw [show fderiv ℝ (tiltedDisk φ b c k) w = _ from h3.fderiv]
  simp

theorem strictMonoOn_of_deriv_pos_Icc (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv φ t) : StrictMonoOn φ (Icc (-1) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hφ.continuous.continuousOn fun t ht =>
    hd t (interior_subset ht)

theorem re_mem_Icc {w : ℂ} (hw : ‖w‖ ≤ 1) : w.re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_re_le_norm w).trans hw)

theorem im_mem_Icc {w : ℂ} (hw : ‖w‖ ≤ 1) : w.im ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((Complex.abs_im_le_norm w).trans hw)

/-- A tilted disk projects injectively to the plane of the diagram. -/
theorem eq_of_proj_tiltedDisk_eq (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv φ t) (hk : 0 < k) {w w' : ℂ} (hw : ‖w‖ ≤ 1)
    (hw' : ‖w'‖ ≤ 1) (e : proj (tiltedDisk φ b c k w) = proj (tiltedDisk φ b c k w')) : w = w' :=
  Complex.ext ((strictMonoOn_of_deriv_pos_Icc hφ hd).injOn (re_mem_Icc hw) (re_mem_Icc hw')
    (congrArg Prod.fst e)) (mul_left_cancel₀ hk.ne' (add_left_cancel (congrArg Prod.snd e)))

/-- **A tilted disk in a row of vertical strands** is a spanning disk if no strand meets its
boundary. -/
theorem areSpanningDisks_tiltedDisk (hT : T.orientedCarrier = strandRays L T.height)
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv φ t) (h0 : 0 < φ (-1))
    (h1 : φ 1 < T.width) (hL : ∀ p ∈ L, p.1 ≠ φ (-1) ∧ p.1 ≠ φ 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hk : 0 ≤ k) (hc : k < c) (hck : c + k < T.height) :
    AreSpanningDisks T fun _ : Fin 1 => tiltedDisk φ b c k := by
  have hm := strictMonoOn_of_deriv_pos_Icc hφ hd
  simp only [AreSpanningDisks, mem_closedBall_zero_iff]
  refine ⟨fun _ => contDiff_tiltedDisk hφ, fun i j w hw w' hw' e => ⟨Subsingleton.elim _ _,
    Complex.ext (hm.injOn (re_mem_Icc hw) (re_mem_Icc hw') (congrArg Prod.fst e))
      (mul_left_cancel₀ hb.1.ne' (congrArg (fun p => p.2.1) e))⟩, fun _ w hw => ⟨?_, ?_⟩,
    fun _ w hw v hv => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [fderiv_tiltedDisk hφ] at hv
    have e1 := congrArg Prod.fst hv
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hv
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hb.1.ne', false_or,
      (hd _ (re_mem_Icc hw)).ne'] at e1 e2
    exact Complex.ext e1 e2
  · have hr := re_mem_Icc hw
    have hi := im_mem_Icc hw
    have m0 := hm.monotoneOn (left_mem_Icc.2 (by norm_num)) hr hr.1
    have m1 := hm.monotoneOn hr (right_mem_Icc.2 (by norm_num)) hr.2
    have i1 := hi.1
    have i2 := hi.2
    have b0 := hb.1
    have b1 := hb.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [tiltedDisk] <;> nlinarith
  · rw [hT] at hv
    obtain ⟨p, hp, e1, e2, -, e3, e4, e5⟩ := hv
    have him : w.im = 0 := by simpa [tiltedDisk, hb.1.ne'] using e2
    have hr := re_mem_Icc hw
    refine ⟨?_, ?_⟩
    · rw [← Complex.re_add_im w, him, Complex.ofReal_zero, zero_mul, add_zero,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]
      refine ⟨hr.1.lt_of_ne' fun h => (hL p hp).1 ?_, hr.2.lt_of_ne fun h => (hL p hp).2 ?_⟩
      · rw [← e1, ← h]
        rfl
      · rw [← e1, ← h]
        rfl
    · rintro ⟨u, rfl⟩
      rw [fderiv_tiltedDisk hφ] at e4 e5
      have h : u.im = 0 := by simpa [hb.1.ne'] using e4
      simp [h] at e5

/-- The directions of the boundary of a tilted disk, projected to the plane of the diagram. -/
theorem exists_of_mem_boundaryRays (hφ : ContDiff ℝ ∞ φ) {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hq : q ∈ boundaryRays (tiltedDisk φ b c k)) : ∃ w : ℂ, ‖w‖ = 1 ∧ q.1 = tiltedDisk φ b c k w ∧
      ∃ r : ℝ, r ≠ 0 ∧ proj q.2 = (r * (deriv φ w.re * w.im), -(r * (k * w.re))) := by
  obtain ⟨t, r, hr, rfl⟩ := hq
  have h1 : HasDerivAt (fun t : ℝ => circleMap 0 1 (2 * π * t))
      ((2 * π * 1) • (circleMap 0 1 (2 * π * t) * Complex.I)) t :=
    (hasDerivAt_circleMap 0 1 (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
  have h2 := (((contDiff_tiltedDisk (b := b) (c := c) (k := k) hφ).differentiable (by simp)
    (circleMap 0 1 (2 * π * t))).hasFDerivAt.comp_hasDerivAt t h1).deriv
  refine ⟨circleMap 0 1 (2 * π * t), by simp, rfl, -(2 * π * r), by
    simp [Real.pi_ne_zero, hr.ne'], ?_⟩
  simp only [Function.comp_def] at h2
  rw [h2, fderiv_tiltedDisk hφ]
  refine Prod.ext ?_ ?_ <;> simp [proj] <;> ring

/-- **Vertical strands and a tilted disk** between them have a planar diagram. -/
theorem hasRegularProjection_of_tiltedDisk {K : KirbyTangle a 0 1}
    (hK : K.orientedCarrier = strandRays L h) (hφ : ContDiff ℝ ∞ φ)
    (hd : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv φ t) (hL : ∀ p ∈ L, p.1 ≠ φ (-1) ∧ p.1 ≠ φ 1)
    (hk : 0 < k) (hD : K.disk 0 = tiltedDisk φ b c k) : K.HasRegularProjection := by
  have hq : ∀ q ∈ K.eraseDots.orientedCarrier,
      (∃ p ∈ L, q.1.1 = p.1 ∧ q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.2 ≠ 0) ∨
        ∃ w : ℂ, ‖w‖ = 1 ∧ q.1 = tiltedDisk φ b c k w ∧
          ∃ r : ℝ, r ≠ 0 ∧ proj q.2 = (r * (deriv φ w.re * w.im), -(r * (k * w.re))) := by
    intro q hq
    rw [KirbyTangle.eraseDots, orientedCarrier_withBoundaries, hK, biUnion_range, mem_union,
      mem_iUnion] at hq
    obtain ⟨p, hp, e1, e2, -, e3, -, e4⟩ | ⟨i, hi⟩ := hq
    · exact Or.inl ⟨p, hp, e1, e2, e3, by split_ifs at e4 <;> linarith⟩
    · rw [Subsingleton.elim i 0, hD] at hi
      exact Or.inr (exists_of_mem_boundaryRays hφ hi)
  -- two strands, and two arcs of the unknot, do not cross
  have h₀ {p q : ℝ × ℝ × ℝ} (hp : p.2.1 = 0) (hq : q.2.1 = 0) (e : proj p = proj q) : p = q :=
    Prod.ext (Prod.ext_iff.1 e).1 (Prod.ext (hp.trans hq.symm) (Prod.ext_iff.1 e).2)
  have h₁ {p q : ℝ × ℝ × ℝ} {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
      (hp : p = tiltedDisk φ b c k w) (hq : q = tiltedDisk φ b c k w') (e : proj p = proj q) :
      p = q := by
    rw [hp, hq] at e ⊢
    rw [eq_of_proj_tiltedDisk_eq hφ hd hk hw.le hw'.le e]
  -- a strand crosses the unknot transversally
  have h₂ {q q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {p : ℝ × Bool} {w : ℂ} {r : ℝ} (hp : p ∈ L)
      (hx : q.1.1 = p.1) (hv : q.2.1 = 0) (hv' : q.2.2.2 ≠ 0) (hw : ‖w‖ = 1)
      (hq' : q'.1 = tiltedDisk φ b c k w) (hr : r ≠ 0)
      (hv₂ : proj q'.2 = (r * (deriv φ w.re * w.im), -(r * (k * w.re))))
      (e : proj q.1 = proj q'.1) : det2 (proj q.2) (proj q'.2) ≠ 0 := by
    have e1 : p.1 = φ w.re := by
      rw [← hx, show q.1.1 = q'.1.1 from (Prod.ext_iff.1 e).1, hq']
      rfl
    have hy : w.im ≠ 0 := fun h => by
      have h' := Complex.sq_norm w
      rw [hw, Complex.normSq_apply, h] at h'
      obtain h | h : w.re = 1 ∨ w.re = -1 := sq_eq_one_iff.1 (by linarith)
      · exact (hL p hp).2 (h ▸ e1)
      · exact (hL p hp).1 (h ▸ e1)
    rw [hv₂]
    simp only [det2, proj, hv, zero_mul, zero_sub]
    exact neg_ne_zero.2 (mul_ne_zero hv' (mul_ne_zero hr
      (mul_ne_zero (hd _ (re_mem_Icc hw.le)).ne' hy)))
  refine ⟨(hasGenericProjection_iff_orientedCarrier _).2 ⟨fun q hq₀ e => ?_,
    fun q hq₀ q' hq₀' hne e => ?_, fun q₁ hq₁ q₂ hq₂ q₃ hq₃ e e' => ?_⟩,
    fun i j w hw w' hw' e => ?_⟩
  · obtain ⟨-, -, -, -, -, h⟩ | ⟨w, hw, -, r, hr, h⟩ := hq q hq₀
    · exact h (Prod.ext_iff.1 e).2
    · rw [h] at e
      have e1 := (Prod.ext_iff.1 e).1
      have e2 := (Prod.ext_iff.1 e).2
      simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hr, hk.ne', neg_eq_zero, false_or,
        (hd _ (re_mem_Icc hw.le)).ne'] at e1 e2
      rw [show w = 0 from Complex.ext e2 e1, norm_zero] at hw
      exact zero_ne_one hw
  · obtain ⟨p, hp, h1, h2, h3, h4⟩ | ⟨w, hw, h1, r, hr, h2⟩ := hq q hq₀ <;>
      obtain ⟨p', hp', h1', h2', h3', h4'⟩ | ⟨w', hw', h1', r', hr', h2'⟩ := hq q' hq₀'
    · exact absurd (h₀ h2 h2' e) hne
    · exact h₂ hp h1 h3 h4 hw' h1' hr' h2' e
    · rw [← neg_ne_zero]
      convert h₂ hp' h1' h3' h4' hw h1 hr h2 e.symm using 1
      simp only [det2]
      ring
    · exact absurd (h₁ hw hw' h1 h1' e) hne
  · obtain ⟨-, -, -, h1, -⟩ | ⟨_, w1, h1, -⟩ := hq q₁ hq₁ <;>
      obtain ⟨-, -, -, h2, -⟩ | ⟨_, w2, h2, -⟩ := hq q₂ hq₂ <;>
        obtain ⟨-, -, -, h3, -⟩ | ⟨_, w3, h3, -⟩ := hq q₃ hq₃
    · exact Or.inl (h₀ h1 h2 e)
    · exact Or.inl (h₀ h1 h2 e)
    · exact Or.inr (Or.inr (h₀ h1 h3 (e.trans e')))
    · exact Or.inr (Or.inl (h₁ w2 w3 h2 h3 e'))
    · exact Or.inr (Or.inl (h₀ h2 h3 e'))
    · exact Or.inr (Or.inr (h₁ w1 w3 h1 h3 (e.trans e')))
    · exact Or.inl (h₁ w1 w2 h1 h2 e)
    · exact Or.inl (h₁ w1 w2 h1 h2 e)
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hD] at e
    exact ⟨Subsingleton.elim _ _, eq_of_proj_tiltedDisk_eq hφ hd hk (mem_closedBall_zero_iff.1 hw)
      (mem_closedBall_zero_iff.1 hw') e⟩

end Kirby

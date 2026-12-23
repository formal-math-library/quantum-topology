/-
The chart of a slide over an oval.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.States

/-!
# The chart of a slide over an oval

Round the circle of an oval the chart is that of the oval.  Away from it the chart is turned to
the phase and to the direction of a crossing.

## Main definitions

* `HandleCalculus.Calculus.WindowData.slideBox`: the coordinates of the chart.

## Main results

* `HandleCalculus.Calculus.WindowData.injective_slideBox`,
  `HandleCalculus.Calculus.IsWindowed.eq_of_mem_slideBox`.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k d n : ℕ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4} {A : E4 ≃ₗᵢ[ℝ] E4}
  {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier} {α β m : ℝ → ℝ}
  {ε θ : ℝ} {D : WindowData k d n} {T : Fin d → ℝ × ℂ → Y.carrier}

/-- Zero within the radius `5/4`, one beyond `7/4`. -/
def turnWeight (v : ℂ) : ℝ := smoothTransition ((‖v‖ ^ 2 - 25 / 16) / (24 / 16))

/-- The weight is smooth. -/
theorem contDiff_turnWeight : ContDiff ℝ ∞ turnWeight :=
  smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

/-- Near the circle it vanishes. -/
theorem turnWeight_of_le {v : ℂ} (hv : ‖v‖ ≤ 5 / 4) : turnWeight v = 0 :=
  smoothTransition.zero_of_nonpos (by
    rw [div_nonpos_iff]
    exact Or.inr ⟨by nlinarith [norm_nonneg v], by norm_num⟩)

/-- Far from the circle it is one. -/
theorem turnWeight_of_ge {v : ℂ} (hv : 7 / 4 ≤ ‖v‖) : turnWeight v = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; nlinarith)

/-- The plane turned by the angle `a` far from the circle. -/
def turnPoint (a : ℝ) (v : ℂ) : ℂ := (Circle.exp (a * turnWeight v) : ℂ) * v

/-- Turning keeps the norm. -/
theorem norm_turnPoint (a : ℝ) (v : ℂ) : ‖turnPoint a v‖ = ‖v‖ := by
  rw [turnPoint, norm_mul, Circle.norm_coe, one_mul]

/-- Turning is undone by turning back. -/
theorem turnPoint_neg_turnPoint (a : ℝ) (v : ℂ) : turnPoint (-a) (turnPoint a v) = v := by
  have h : turnWeight (turnPoint a v) = turnWeight v := by simp only [turnWeight, norm_turnPoint]
  rw [turnPoint, h, turnPoint, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
  simp

/-- Turning is smooth. -/
theorem contDiff_turnPoint (a : ℝ) : ContDiff ℝ ∞ (turnPoint a) :=
  (Cerf.contDiff_circleExp.comp (contDiff_const.mul contDiff_turnWeight)).mul contDiff_id

/-- The angle of a direction. -/
def WindowData.angle (D : WindowData k d n) (c : Fin n) : ℝ := π * ((1 - D.sign c) / 2)

/-- The coordinates of the chart of a slide. -/
def WindowData.slideBox (D : WindowData k d n) (ε : ℝ) (c : Fin n) (p : ℂ × ℝ) : ℝ × ℂ :=
  (D.phase c * turnWeight p.1 + ε * p.2, turnPoint (D.angle c) p.1)

/-- They are smooth. -/
theorem WindowData.contDiff_slideBox (D : WindowData k d n) (ε : ℝ) (c : Fin n) :
    ContDiff ℝ ∞ (D.slideBox ε c) :=
  ((contDiff_const.mul (contDiff_turnWeight.comp contDiff_fst)).add
    (contDiff_const.mul contDiff_snd)).prodMk ((contDiff_turnPoint _).comp contDiff_fst)

/-- They are one-to-one, with injective derivatives. -/
theorem WindowData.injective_slideBox (D : WindowData k d n) {ε : ℝ} (hε : ε ≠ 0) (c : Fin n) :
    Injective (D.slideBox ε c) ∧ ∀ p, Injective (fderiv ℝ (D.slideBox ε c) p) := by
  set L : ℝ × ℂ → ℂ × ℝ := fun q => (turnPoint (-D.angle c) q.2,
    (q.1 - D.phase c * turnWeight (turnPoint (-D.angle c) q.2)) / ε)
  have hL : ContDiff ℝ ∞ L :=
    ((contDiff_turnPoint _).comp contDiff_snd).prodMk ((contDiff_fst.sub (contDiff_const.mul
      (contDiff_turnWeight.comp ((contDiff_turnPoint _).comp contDiff_snd)))).div_const _)
  have hinv : LeftInverse L (D.slideBox ε c) := fun p => by
    simp only [L, slideBox, turnPoint_neg_turnPoint]
    exact Prod.ext rfl (by field_simp; ring)
  refine ⟨hinv.injective, fun p => ?_⟩
  have hd := ((hL.differentiable (by simp) _).hasFDerivAt.comp p
    ((D.contDiff_slideBox ε c).differentiable (by simp) p).hasFDerivAt).unique
      ((hasFDerivAt_id p).congr_of_eventuallyEq (.of_forall hinv))
  intro v w e
  have := congrArg (fderiv ℝ L (D.slideBox ε c p)) e
  rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hd] at this

/-- The chart lies in that of the row. -/
theorem WindowData.slideBox_mem (D : WindowData k d n) (ε : ℝ) (c : Fin n) {p : ℂ × ℝ}
    (hp : p ∈ Cerf.slideDomain) :
    D.slideBox ε c p ∈ boxDomain ∧ ‖(D.slideBox ε c p).2‖ < 12 := by
  obtain ⟨hn, hr, hi, -⟩ := hp
  refine ⟨⟨mem_univ _, show 1 / 2 < ‖_‖ by rwa [slideBox, norm_turnPoint]⟩, ?_⟩
  rw [slideBox, norm_turnPoint]
  have h2 := Complex.sq_norm p.1
  rw [Complex.normSq_apply] at h2
  nlinarith [sq_abs p.1.re, sq_abs p.1.im, abs_nonneg p.1.re, abs_nonneg p.1.im, norm_nonneg p.1]

/-- The phases of the chart are small. -/
theorem IsWindowed.abs_slideBox_le (hW : IsWindowed k A j ψ ε θ D T) (c : Fin n) {p : ℂ × ℝ}
    (hp : |p.2| ≤ 1) : |(D.slideBox ε c p).1| ≤ θ := by
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hW.phase_le c))
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.2 ⟨by linarith [show 0 ≤ turnWeight p.1 from smoothTransition.nonneg _],
        smoothTransition.le_one _⟩)
  · rw [abs_mul, abs_of_pos hW.eps_mem.1]
    exact mul_le_of_le_one_right hW.eps_mem.1.le hp

/-- Far from the circle the chart is turned to the direction and the phase. -/
theorem WindowData.slideBox_of_ge (D : WindowData k d n) (ε : ℝ) (c : Fin n) {v : ℂ}
    (hv : 7 / 4 ≤ ‖v‖) (h : ℝ) :
    D.slideBox ε c (v, h) = (D.phase c + ε * h, D.sign c • v) := by
  simp only [slideBox, turnPoint, angle, turnWeight_of_ge hv, mul_one]
  rcases D.sign_eq c with e | e <;> rw [e] <;> simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- Near the circle the chart is that of the oval. -/
theorem WindowData.slideBox_of_le (D : WindowData k d n) (ε : ℝ) (c : Fin n) {v : ℂ}
    (hv : ‖v‖ ≤ 5 / 4) (h : ℝ) : D.slideBox ε c (v, h) = (ε * h, v) := by
  simp [slideBox, turnPoint, turnWeight_of_le hv]

namespace IsWindowed

variable (hW : IsWindowed k A j ψ ε θ D T) (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include hW h

/-- Of the tubes over admissible graphs only the strand of the crossing meets the chart of its
slide. -/
theorem eq_of_mem_slideBox {f : Fin n → ℝ → ℝ} (hf : IsGraphs D f) (c : Fin n) {p : ℂ × ℝ}
    (hp : p ∈ Cerf.slideDomain) {i : Fin d} {s : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    (e : D.windows.patch T (D.piece A ψ ε f) i (s, w) =
      boxPoint k A ψ ε (D.row c) (D.slideBox ε c p)) :
    ∃ (x : ℝ) (z : ℤ), D.comp c = i ∧ |x| < 8 ∧
      s = D.mid c + D.scale c * squashReal x + z * (2 * π) := by
  obtain ⟨hm, hn⟩ := D.slideBox_mem ε c hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hφ := hW.abs_slideBox_le c h4.le
  rcases D.windows.exists_or_isOutside i s with ⟨c', t, z, rfl, ht, rfl⟩ | hs
  · obtain ⟨hv, -⟩ := lt_fifteen c' ht
    rw [D.windows.patch_eq c' z (ht.trans (D.windows.inner_lt c')),
      WindowData.piece_eq_boxPoint] at e
    set x := unsquashReal (t / D.scale c')
    obtain ⟨hl, hq⟩ := h.boxPoint_injective hW.eps_mem (hW.piece_mem hf c' x w).1 hm
      ((hW.piece_mem hf c' x w).2.trans hW.theta_le) (hφ.trans hW.theta_le) e
    obtain ⟨hq1, hq2⟩ := Prod.mk.inj (hq.trans (Prod.mk.eta).symm)
    have hw' := Cerf.squeeze_of_norm_le hw
    have hb : |(Cerf.squeeze w).im / 8| ≤ 1 / 8 := by
      rw [hw', abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [(Complex.abs_im_le_norm w).trans hw]
    have hfar : 7 / 4 ≤ ‖p.1‖ := by
      have h5 := hf.le_norm c' x (a := (Cerf.squeeze w).re / 8) (by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith [(abs_squeeze_lt w).1])
      rw [hq2, WindowData.slideBox, norm_turnPoint] at h5
      linarith
    have hbox := D.slideBox_of_ge ε c hfar p.2
    rw [Prod.mk.eta] at hbox
    rw [hbox] at hq1 hq2
    obtain rfl : c' = c := by
      by_contra hne
      have h5 := hW.phase_apart c' c hl hne
      rw [show D.phase c' - D.phase c = ε * (p.2 - (Cerf.squeeze w).im / 8) by
        simp only at hq1; linarith, abs_mul, abs_of_pos hW.eps_mem.1] at h5
      have h6 := abs_sub p.2 ((Cerf.squeeze w).im / 8)
      nlinarith [hW.eps_mem.1]
    have hne : D.sign c' ≠ 0 := by rcases D.sign_eq c' with e | e <;> simp [e]
    have hx : x = p.1.re := congrArg Complex.re (smul_right_injective ℂ hne hq2)
    refine ⟨x, z, rfl, hx ▸ h2, ?_⟩
    rw [squashReal_unsquashReal hv, mul_div_cancel₀ _ (D.scale_mem c').1.ne']
    rfl
  · rw [D.windows.patch_eq_of_isOutside (fun c t w h1 h2 => hW.piece_eq_tube hf c t w h1 h2)
      hW.isTubes.periodic hs] at e
    obtain ⟨c', z, x, -, hl, h15, -, e'⟩ := hW.exists_of_isOutside hs hm hφ
      ((Complex.abs_re_le_norm _).trans_lt (by linarith))
      ((Complex.abs_im_le_norm _).trans_lt (by linarith)) e
    obtain ⟨-, hq⟩ := h.boxPoint_injective hW.eps_mem hm (hW.piece_mem D.isGraphs_line c' x w).1
      (hφ.trans hW.theta_le) ((hW.piece_mem D.isGraphs_line c' x w).2.trans hW.theta_le) e'
    rw [hq] at hn
    have h5 := Complex.abs_re_le_norm
      (D.sign c' • (⟨x, D.line c' x + (Cerf.squeeze w).re / 8⟩ : ℂ))
    have hsg : |D.sign c'| = 1 := by rcases D.sign_eq c' with e | e <;> simp [e]
    simp only [Complex.smul_re, smul_eq_mul, abs_mul, hsg, one_mul] at h5
    linarith

end IsWindowed

end HandleCalculus.Calculus

end

/-
A cut read in its own coordinates, and surfaces of revolution inside boundaries of balls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.CutSides
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Cuts.Tangency
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Refine.Extremum

/-!
# Cuts in standard coordinates

In the coordinates of a cut the sides, boxes and caps are standard. Where the boundary of a ball
contains a surface of revolution, its tangencies lie on the axis; where it contains the unit
wall, the inside is told by the membership of the axis.

## Main definitions and results

* `HandleCalculus.Gamma4.Cut.standard`, `HandleCalculus.Gamma4.Cut.Sides.read`
* `HandleCalculus.Gamma4.fst_eq_zero_of_isTangency`
* `HandleCalculus.Gamma4.exists_wall_ratio`
* `HandleCalculus.Gamma4.IsTangency.transfer`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (cylinder capAbove capBelow cutBox)

/-- The cut at height zero along the unit circle in the standard coordinates. -/
def Cut.standard : Cut where
  chart := Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞
  height := 0
  scale := 1
  scale_ne_zero := one_ne_zero
  positive x := by simp [fderiv_id]

/-- Its chart is the identity. -/
theorem Cut.standard_map (p : ℂ × ℝ) : Cut.standard.map p = p := by
  simp [Cut.standard]

/-- Its boxes are the standard boxes. -/
@[simp] theorem Cut.standard_box (κ : ℝ) : Cut.standard.box κ = cutBox κ := by
  rw [Cut.box, image_congr fun p _ => Cut.standard_map p, image_id']

/-- Its walls are the standard cylinders. -/
@[simp] theorem Cut.standard_wall (I : Set ℝ) : Cut.standard.wall I = cylinder I := by
  rw [Cut.wall, image_congr fun p _ => Cut.standard_map p, image_id']

/-- A cut read in its own coordinates. -/
theorem Cut.Sides.read {c : Cut} {B B₁ B₂ P Q : Set (ℂ × ℝ)} {κ : ℝ}
    (h : c.Sides B B₁ B₂ κ P Q) :
    Cut.standard.Sides (c.map.symm '' B) (c.map.symm '' B₁) (c.map.symm '' B₂) κ
      (c.map.symm '' P) (c.map.symm '' Q) := by
  set m := c.map.symm
  have hb : ∀ {X}, IsBall X → IsBall (m '' X) := fun {X} hX => by
    obtain ⟨φ, -, rfl⟩ := hX
    rw [← image_trans]
    exact isBall_image _
  have hi : Injective ⇑m := m.injective
  have hfr : ∀ X, frontier (m '' X) = m '' frontier X := fun X =>
    (m.toHomeomorph.image_frontier X).symm
  have him : ∀ X, m '' (c.map '' X) = X := fun X => symm_image_image c.map X
  have hid : ∀ X : Set (ℂ × ℝ), Cut.standard.map '' X = X := fun X => by
    rw [image_congr fun p _ => Cut.standard_map p, image_id']
  have hbox : ∀ {X I}, X ∩ c.box κ = c.wall I → m '' X ∩ cutBox κ = cylinder I := by
    intro X I e
    rw [← him (cutBox κ), ← image_inter hi, ← Cut.box, e, Cut.wall, him]
  exact ⟨hb h.isBall, hb h.isBall₁, hb h.isBall₂, h.pos, h.isCompact_upper.image m.continuous,
    h.isCompact_lower.image m.continuous, (disjoint_image_iff hi).2 h.disjoint,
    h.isPreconnected_upper.image _ m.continuous.continuousOn,
    h.isPreconnected_lower.image _ m.continuous.continuousOn,
    by simpa using hbox h.upper_inter_box, by simpa using hbox h.lower_inter_box,
    by rw [hfr, h.frontier_eq, image_union, image_union, Cut.standard_wall, Cut.wall, him],
    by simp [hfr, h.frontier_eq₁, image_union, him, hid],
    by simp [hfr, h.frontier_eq₂, image_union, him, hid]⟩

/-- The differential of a surface of revolution. -/
theorem fderiv_revolution {k : ℝ → ℝ} (hk : Differentiable ℝ k) (p v : ℂ × ℝ) :
    fderiv ℝ (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - k q.2) p v =
      2 * inner ℝ p.1 v.1 - deriv k p.2 * v.2 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2)
      ((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    (hasStrictFDerivAt_norm_sq p.1).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℝ => k q.2)
      (deriv k p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p :=
    (hk p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd
  have h : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1‖ ^ 2 - k q.2)
      (((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) -
        deriv k p.2 • ContinuousLinearMap.snd ℝ ℂ ℝ) p := h1.sub h2
  rw [h.fderiv]
  simp
  ring

variable {φ ψ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} {x : ℂ × ℝ} {τ : ℝ}

/-- Where the boundary of a ball contains a surface of revolution its tangencies are on the
axis. -/
theorem fst_eq_zero_of_isTangency {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k)
    (hx : IsTangency (φ '' unitBall) x τ) (h0 : ‖x.1‖ ^ 2 = k x.2)
    (h : ∀ᶠ y in 𝓝 x, ‖y.1‖ ^ 2 - k y.2 = 0 → ballFun φ y = 0) : x.1 = 0 := by
  by_contra hne
  obtain ⟨hF, hh, hv⟩ := isTangency_image_iff.1 hx
  have hkd : Differentiable ℝ k := hk.differentiable (by simp)
  set G : ℂ × ℝ → ℝ := fun q => ‖q.1‖ ^ 2 - k q.2
  have hG : ContDiff ℝ ∞ G :=
    ((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hk.comp contDiff_snd)
  have hGv : fderiv ℝ G x (x.1, 0) = 2 * ‖x.1‖ ^ 2 := by
    rw [fderiv_revolution hkd, real_inner_self_eq_norm_sq]
    simp
  have e := fderiv_mul_comm_of_zeros hG.continuous (hG.differentiable (by simp) x)
    ((contDiff_ballFun φ).differentiable (by simp) x) (sub_eq_zero.2 h0) h (x.1, 0) (0, 1)
  rw [hh, zero_mul, hGv, eq_comm, mul_eq_zero] at e
  rcases e with e | e
  · exact (right_ne_zero_of_mul hv.ne') e
  · exact hne (by simpa using e)

/-- The function of the unit wall. -/
def wallFun (p : ℂ × ℝ) : ℝ := ‖p.1‖ ^ 2 - 1

/-- It is smooth. -/
theorem contDiff_wallFun : ContDiff ℝ ∞ wallFun :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).sub contDiff_const

/-- Its differential. -/
theorem fderiv_wallFun (p v : ℂ × ℝ) : fderiv ℝ wallFun p v = 2 * inner ℝ p.1 v.1 := by
  have h := fderiv_revolution (differentiable_const (1 : ℝ)) p v
  rw [deriv_const, zero_mul, sub_zero] at h
  exact h

/-- **The inside along the wall.** Where the boundary of a ball contains the wall, with nothing
else on the disc, the function of a marking grows outwards exactly when the axis is inside. -/
theorem exists_wall_ratio {w : ℝ}
    (hnear : ∀ᶠ y in 𝓝 ((1 : ℂ), w), wallFun y = 0 → ballFun φ y = 0)
    (hseg : ∀ s ∈ Ico (0 : ℝ) 1, ((s : ℂ), w) ∉ frontier (φ '' unitBall)) :
    ∃ a : ℝ, a ≠ 0 ∧ fderiv ℝ wallFun (1, w) = a • fderiv ℝ (ballFun φ) (1, w) ∧
      (0 < a ↔ ((0 : ℂ), w) ∈ φ '' unitBall) := by
  set q : ℂ × ℝ := (1, w)
  have hw : wallFun q = 0 := by simp [q, wallFun]
  have hG1 : fderiv ℝ wallFun q (-1, 0) = -2 := by
    rw [fderiv_wallFun, inner_neg_right]
    simp [q]
  have hF : ballFun φ q = 0 := hnear.self_of_nhds hw
  have hFd : DifferentiableAt ℝ (ballFun φ) q := (contDiff_ballFun φ).differentiable (by simp) q
  have hcomm := fun v => fderiv_mul_comm_of_zeros contDiff_wallFun.continuous
    (contDiff_wallFun.differentiable (by simp) q) hFd hw hnear v ((-1 : ℂ), (0 : ℝ))
  have hN : fderiv ℝ (ballFun φ) q (-1, 0) ≠ 0 := fun h0 => fderiv_ballFun_ne_zero φ hF
    (ContinuousLinearMap.ext fun v => by
      have := hcomm v
      rw [h0, hG1, zero_mul] at this
      simpa using this)
  set a := fderiv ℝ wallFun q (-1, 0) / fderiv ℝ (ballFun φ) q (-1, 0)
  have ha : a ≠ 0 := div_ne_zero (by rw [hG1]; norm_num) hN
  have e : fderiv ℝ wallFun q = a • fderiv ℝ (ballFun φ) q := ContinuousLinearMap.ext fun v => by
    rw [smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hN]
    linarith [hcomm v]
  refine ⟨a, ha, e, ?_⟩
  rw [e, smul_apply, smul_eq_mul] at hG1
  have hY : IsPreconnected ((fun s : ℝ => ((s : ℂ), w)) '' Ico (0 : ℝ) 1) :=
    isPreconnected_Ico.image _
      (Complex.continuous_ofReal.prodMk continuous_const).continuousOn
  have hd : Disjoint ((fun s : ℝ => ((s : ℂ), w)) '' Ico (0 : ℝ) 1)
      (frontier (φ '' unitBall)) := by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩
    exact hseg s hs
  have h0m : ((0 : ℂ), w) ∈ (fun s : ℝ => ((s : ℂ), w)) '' Ico (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, one_pos⟩, by simp⟩
  have hmem : ∀ {s : ℝ}, 0 < s → s < 1 →
      q + s • ((-1 : ℂ), (0 : ℝ)) ∈ (fun s : ℝ => ((s : ℂ), w)) '' Ico (0 : ℝ) 1 := fun {s} h0 h1 =>
    ⟨1 - s, ⟨by linarith, by linarith⟩, by ext <;> simp [q, sub_eq_add_neg]⟩
  rcases isBall_image φ |>.subset_interior_or_compl hY hd with hs | hs
  · refine iff_of_true ?_ (interior_subset (hs h0m))
    by_contra hle
    have hpos : 0 < fderiv ℝ (ballFun φ) q (-1, 0) := by
      nlinarith [lt_of_le_of_ne (not_lt.1 hle) ha]
    obtain ⟨s, hs', hs0⟩ := ((eventually_neg_of_fderiv_neg (F := fun y => -ballFun φ y) hFd.neg
      (by simp [hF]) (by rw [fderiv_fun_neg]; simpa using hpos)).and
      (Ioo_mem_nhdsGT one_pos)).exists
    have := interior_subset (hs (hmem hs0.1 hs0.2))
    rw [image_unitBall_eq] at this
    simp only [mem_ofPred_eq] at this
    linarith
  · refine iff_of_false (fun hpos => ?_) (hs h0m)
    obtain ⟨s, hs', hs0⟩ := ((eventually_neg_of_fderiv_neg hFd hF
      (v := ((-1 : ℂ), (0 : ℝ))) (by nlinarith)).and (Ioo_mem_nhdsGT one_pos)).exists
    exact hs (hmem hs0.1 hs0.2) (by rw [image_unitBall_eq]; exact hs'.le)

/-- **Tangencies are carried over** between balls with a common connected part of their
boundaries, with one factor of sign for the whole part, also after moving both balls by one
diffeomorphism. -/
theorem IsTangency.transfer {R : Set (ℂ × ℝ)} (hR : IsPreconnected R)
    (hRφ : R ⊆ frontier (φ '' unitBall)) (hRψ : R ⊆ frontier (ψ '' unitBall))
    (hdense : R ⊆ closure {z ∈ R | ∀ᶠ y in 𝓝 z, ballFun ψ y = 0 → ballFun φ y = 0})
    {q : ℂ × ℝ} (hq : q ∈ R) {ε : ℝ}
    (hε : fderiv ℝ (ballFun ψ) q = ε • fderiv ℝ (ballFun φ) q)
    (L : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (hx : x ∈ R) :
    IsTangency (L '' (φ '' unitBall)) (L x) (ε * τ) ↔
      IsTangency (L '' (ψ '' unitBall)) (L x) τ := by
  rw [frontier_image_unitBall] at hRφ hRψ
  obtain ⟨ε', -, hall⟩ := exists_sign_of_agree (contDiff_ballFun ψ) (contDiff_ballFun φ) hR hdense
    (fun y hy => fderiv_ballFun_ne_zero ψ (hRψ hy)) (fun y hy => fderiv_ballFun_ne_zero φ (hRφ hy))
    (fun y hy => hRψ hy.1) fun y hy => hy.2
  obtain ⟨l, hl, e⟩ := hall q hq
  obtain ⟨m, hm, e'⟩ := hall x hx
  have hlε : ε * l = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (ballFun ψ) q v ≠ 0 := by
      by_contra! h
      exact fderiv_ballFun_ne_zero ψ (hRψ hq) (ContinuousLinearMap.ext h)
    have h1 := DFunLike.congr_fun hε v
    rw [smul_apply, e, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc] at h1
    exact mul_right_cancel₀ hv (h1.symm.trans (one_mul _).symm)
  have hl' : l = ε⁻¹ := eq_inv_of_mul_eq_one_right hlε
  have hlm : 0 < ε⁻¹ * m := by
    rw [← hl']
    rcases mul_pos_iff.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact _root_.mul_pos h2 ((mul_pos_iff_of_pos_left h1).1 hm)
    · exact mul_pos_of_neg_of_neg h2 (neg_of_mul_pos_right hm h1.le)
  rw [← image_trans, ← image_trans]
  have hL : ∀ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), fderiv ℝ (ballFun (χ.trans L)) (L x) =
      (fderiv ℝ (ballFun χ) x).comp (fderiv ℝ L.symm (L x)) := fun χ => by
    have h1 : HasFDerivAt (ballFun χ) (fderiv ℝ (ballFun χ) x) (L.symm (L x)) := by
      rw [L.symm_apply_apply]
      exact ((contDiff_ballFun χ).differentiable (by simp) x).hasFDerivAt
    exact (h1.comp (L x) (L.symm.contDiff.differentiable (by simp) (L x)).hasFDerivAt).fderiv
  have h0 : ∀ χ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), ballFun χ x = 0 → ballFun (χ.trans L) (L x) = 0 :=
    fun χ hχ => by rw [ballFun_trans, L.symm_apply_apply, hχ]
  refine (isTangency_iff_of_smul (h0 ψ (hRψ hx)) (h0 φ (hRφ hx)) hlm
    (by rw [hL, hL, e', ContinuousLinearMap.smul_comp])).trans ?_
  rw [inv_mul_cancel_left₀ (left_ne_zero_of_mul (hlε.trans_ne one_ne_zero))]

end HandleCalculus.Gamma4

end

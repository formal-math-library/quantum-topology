/-
The two balls in the boundary of a cut body.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Domain
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Straighten
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Step.Data
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The balls of a handle step

In the boundary of the cut body the points over the two halves of the wedge beside the hole,
behind the abscissa `1/2 - 3r/5`, form two open balls, mirror images of one another; off a compact
part of them the boundary is that of the uncut body.

## Main definitions

* `HandleCalculus.cutRegion m`, `HandleCalculus.upperSide m`.

## Main results

* `HandleCalculus.IsCut.exists_upper_ball`
* `HandleCalculus.IsCut.exists_balls`
-/

open Set Metric Filter Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The closed region in which a cut changes the planar domain. -/
def cutRegion (m : ℕ) : Set Plane :=
  {p | 1 / 2 - stepRadius m / 2 ≤ p 0 ∧ |p 1| ≤ 4 * stepRadius m * p 0}

/-- The region over which the upper ball lies. -/
def upperSide (m : ℕ) : Set Plane :=
  {p | 1 / 2 - 3 / 5 * stepRadius m < p 0 ∧ 81 / 50 * stepRadius m * p 0 < p 1 ∧
    p 1 < 5 * stepRadius m * p 0}

variable {m : ℕ} {g : Plane → ℝ} (hg : IsCut m g)

include hg in
/-- The middle of the wedge behind the centre of the hole is outside the cut domain. -/
theorem IsCut.pos_middle {p : Plane} (h0 : 1 / 2 - stepRadius m / 2 ≤ p 0)
    (h1 : |p 1| ≤ 81 / 50 * stepRadius m * p 0) : 0 < g p := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  obtain ⟨X, -, hX⟩ := hg.exists_rayEnd
  set x₁ : ℝ := 1 / 2 - stepRadius m / 2 with hx₁
  have hp0 : 0 < p 0 := by linarith
  set σ := p 1 / p 0 with hσdef
  have hσ1 : |σ| ≤ 81 / 50 * stepRadius m := by
    rw [hσdef, abs_div, abs_of_pos hp0, div_le_iff₀ hp0]
    exact h1
  obtain ⟨-, -, -, hlt, hgt⟩ := hX σ (by linarith)
  have hf : 0 < stepFun m (rayPoint x₁ σ) := by
    refine not_le.1 fun h => ?_
    have h2 := ((isRound_step m).roundFun_nonpos_iff.1 h).2 0
    have h3 := pow_le_pow_left₀ hr.le h2 2
    rw [plane_norm_sq, stepCentre_zero] at h3
    simp only [PiLp.sub_apply, rayPoint_zero, rayPoint_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, sub_zero] at h3
    have h4 : |x₁ * σ| ≤ 1 / 2 * (81 / 50 * stepRadius m) := by
      rw [abs_mul, abs_of_pos (by linarith : 0 < x₁)]
      exact mul_le_mul (by linarith) hσ1 (abs_nonneg _) (by norm_num)
    nlinarith [sq_abs (x₁ * σ), abs_nonneg (x₁ * σ), pow_le_pow_left₀ (abs_nonneg _) h4 2]
  have hXlt : X σ < x₁ := by
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · exact (hlt x₁ (by linarith) h').not_gt (hf.trans_le (hg.le _))
    · exact (hX σ (by linarith)).2.2.1.not_gt (h' ▸ hf.trans_le (hg.le _))
  have := hgt (p 0) (lt_of_lt_of_le hXlt h0)
  rwa [hσdef, rayPoint_eta hp0.ne'] at this

include hg in
/-- The points over the changed region are over the two sides. -/
theorem IsCut.mem_side {p : Plane} (hp : p ∈ cutRegion m) (hgp : g p ≤ 0) :
    p ∈ upperSide m ∨ flipY p ∈ upperSide m := by
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  have hp0 : 0 < p 0 := by linarith [hp.1]
  have h1 : 81 / 50 * stepRadius m * p 0 < |p 1| :=
    not_le.1 fun h => (hg.pos_middle hp.1 h).not_ge hgp
  rcases abs_cases (p 1) with ⟨e, h2⟩ | ⟨e, h2⟩
  · refine .inl ⟨by linarith [hp.1], e ▸ h1, ?_⟩
    nlinarith [hp.2]
  · refine .inr ⟨?_, ?_, ?_⟩ <;> simp only [flipY_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    · linarith [hp.1]
    · linarith
    · nlinarith [hp.2]

include hg in
/-- **The ball over the upper side.** -/
theorem IsCut.exists_upper_ball :
    ∃ e : E3 → hg.isDefining.Carrier, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e ∧ Injective e ∧
      range e = {y | (hg.isDefining.val y).1 ∈ upperSide m} := by
  classical
  have hr := stepRadius_pos m
  have hr' := stepRadius_le m
  obtain ⟨X, hXs, hX⟩ := hg.exists_rayEnd
  set hd := hg.isDefining
  set r := stepRadius m
  set xa : ℝ := 1 / 2 - 3 / 5 * r with hxa
  have hc : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  set J : Set ℝ := Ioo (81 / 50 * r) (5 * r) with hJ
  have hJ5 : ∀ σ ∈ J, |σ| ≤ 5 * r := fun σ hσ =>
    abs_le.2 ⟨by linarith [hσ.1], hσ.2.le⟩
  -- the end of a ray of the side is behind `xa`
  have hXa : ∀ σ ∈ J, xa < X σ := fun σ hσ => by
    have hneg : stepFun m (rayPoint xa σ) < 0 := by
      refine mul_neg_of_neg_of_pos (sub_neg.2 ?_) (Finset.prod_pos fun i _ => sub_pos.2
        (pow_lt_pow_left₀ ?_ hr.le two_ne_zero))
      · rw [plane_norm_sq, rayPoint_zero, rayPoint_one]
        have h1 : xa * σ ≤ 1 / 2 * (5 * r) :=
          mul_le_mul (by linarith) hσ.2.le (by linarith [hσ.1]) (by norm_num)
        have h2 : 0 ≤ xa * σ := mul_nonneg (by linarith) (by linarith [hσ.1])
        nlinarith
      · rcases eq_or_ne i 0 with rfl | hi
        · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
          rw [plane_norm_sq, stepCentre_zero]
          simp only [PiLp.sub_apply, rayPoint_zero, rayPoint_one, Matrix.cons_val_zero,
            Matrix.cons_val_one, sub_zero]
          have h1 : (499 / 1000 : ℝ) * (81 / 50 * r) ≤ xa * σ :=
            mul_le_mul (by linarith) hσ.1.le (by linarith) (by linarith)
          nlinarith
        · exact lt_norm_sub_stepCentre (by rw [rayPoint_zero]; linarith) hi
    by_contra h
    rcases (not_lt.1 h).lt_or_eq with h' | h'
    · have := (hX σ (hJ5 σ hσ)).2.2.2.2 xa h'
      rw [hg.eq_of _ (.inl (by rw [rayPoint_zero]; linarith))] at this
      linarith
    · have := (hX σ (hJ5 σ hσ)).2.2.1
      rw [h', hg.eq_of _ (.inl (by rw [rayPoint_zero]; linarith))] at this
      linarith
  -- the quotient of the two equations of the end of the rays
  set D : Set (ℝ × ℝ) := Ioi xa ×ˢ J with hD
  have hDo : IsOpen D := isOpen_Ioi.prod isOpen_Ioo
  have hXD : ContDiffOn ℝ ∞ X J := hXs.mono fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩
  obtain ⟨q, hq, hqpos, hqeq⟩ : ∃ q : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ q D ∧ (∀ z ∈ D, 0 < q z) ∧
      ∀ z ∈ D, g (rayPoint z.1 z.2) = q z * (z.1 - X z.2) := by
    have hpath : ∀ z : ℝ × ℝ, HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
      fun z => (hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2)
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => z.1 - X z.2) D :=
      contDiffOn_fst.sub (hXD.comp contDiffOn_snd fun z hz => hz.2)
    have hG : ContDiff ℝ ∞ fun z : ℝ × ℝ => g (rayPoint z.1 z.2) :=
      hg.contDiff.comp contDiff_rayPoint
    have hsign : ∀ z ∈ D, (z.1 - X z.2 < 0 ↔ g (rayPoint z.1 z.2) < 0) ∧
        (z.1 - X z.2 = 0 ↔ g (rayPoint z.1 z.2) = 0) := fun z hz => by
      obtain ⟨-, -, hx0, hlt, hgt⟩ := hX z.2 (hJ5 _ hz.2)
      have hz1 : 1 / 4 ≤ z.1 := by linarith [show xa < z.1 from hz.1]
      rcases lt_trichotomy z.1 (X z.2) with h | h | h
      · exact ⟨iff_of_true (by linarith) (hlt _ hz1 h),
          iff_of_false (by linarith) (hlt _ hz1 h).ne⟩
      · rw [h]
        simp [hx0]
      · exact ⟨iff_of_false (by linarith) (hgt _ h).not_gt,
          iff_of_false (by linarith) (hgt _ h).ne'⟩
    refine DefiningQuotient.exists_contDiffOn_pos_mul hDo h1 hG.contDiffOn (fun z hz _ h0 => ?_)
      (fun z hz hz0 h0 => ?_) (fun z hz => (hsign z hz).1) (fun z hz => (hsign z hz).2)
    · have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.1 - X z.2)
          (fderiv ℝ (fun z : ℝ × ℝ => z.1 - X z.2) z) ((fun x : ℝ => (x, z.2)) z.1) :=
        ((h1.contDiffAt (hDo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      have h3 := h2.comp_hasDerivAt (f := fun x : ℝ => (x, z.2)) z.1 (hpath z)
      rw [h0, zero_apply] at h3
      have h4 : HasDerivAt (fun x : ℝ => x - X z.2) 1 z.1 := (hasDerivAt_id z.1).sub_const _
      exact one_ne_zero (h4.unique h3)
    · have h2 : HasFDerivAt (fun z : ℝ × ℝ => g (rayPoint z.1 z.2))
          (fderiv ℝ (fun z : ℝ × ℝ => g (rayPoint z.1 z.2)) z) ((fun x : ℝ => (x, z.2)) z.1) :=
        (hG.differentiable (by simp) z).hasFDerivAt
      have h3 := h2.comp_hasDerivAt (f := fun x : ℝ => (x, z.2)) z.1 (hpath z)
      rw [h0, zero_apply] at h3
      exact (hg.deriv_ray_pos (hJ5 _ hz.2) (by linarith [show xa < z.1 from hz.1]) hz0).ne'
        ((hg.hasDerivAt_ray z.2 z.1).unique h3)
  -- the chart
  set b : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  set b2 : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univUnitBall
  let slope : E3 → ℝ := fun v => 331 / 100 * r + 169 / 100 * r * b (v 0)
  let zc : E3 → Plane := fun v => b2 !₂[v 1, v 2]
  let xc : E3 → ℝ := fun v => X (slope v) - (X (slope v) - xa) * ‖zc v‖ ^ 2
  let fac : ℝ × ℝ → ℝ := fun z => Real.sqrt (q z * (X z.2 - xa))
  let E : E3 → Ambient := fun v =>
    (rayPoint (xc v) (slope v), fac (xc v, slope v) • zc v)
  have hslope : ∀ v, slope v ∈ J := fun v => by
    have h1 : b (v 0) ∈ ball (0 : ℝ) 1 := b.map_source (mem_univ (v 0))
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h1
    constructor <;> simp only [slope] <;> nlinarith
  have hzc : ∀ v, ‖zc v‖ < 1 := fun v =>
    mem_ball_zero_iff.1 (b2.map_source (mem_univ !₂[v 1, v 2]))
  have hxc : ∀ v, (xc v, slope v) ∈ D := fun v => by
    refine ⟨?_, hslope v⟩
    have h1 := hXa _ (hslope v)
    have h2 : ‖zc v‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (hzc v) two_ne_zero
    show xa < xc v
    simp only [xc]
    nlinarith
  have hE0 : ∀ v, spinFun g (E v) = 0 := fun v => by
    have hz := hxc v
    have hX0 := hXa _ (hslope v)
    simp only [spinFun, E, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, fac,
      Real.sq_sqrt (mul_pos (hqpos _ hz) (sub_pos.2 hX0)).le]
    rw [hqeq _ hz]
    simp only [xc]
    ring
  let e : E3 → hd.Carrier := fun v => hd.point (E v) (hE0 v)
  have hside : ∀ v, rayPoint (xc v) (slope v) ∈ upperSide m := fun v => by
    obtain ⟨h1, h2⟩ := hxc v
    have h1' : xa < xc v := h1
    have hx : 0 < xc v := by linarith
    refine ⟨h1', ?_, ?_⟩ <;> simp only [rayPoint_zero, rayPoint_one]
    · nlinarith [h2.1]
    · nlinarith [h2.2]
  let sl : hd.Carrier → ℝ := fun y => (hd.val y).1 1 / (hd.val y).1 0
  let xy : hd.Carrier → ℝ := fun y => (hd.val y).1 0
  let zy : hd.Carrier → Plane := fun y => (fac (xy y, sl y))⁻¹ • (hd.val y).2
  let e' : hd.Carrier → E3 := fun y =>
    !₂[b.symm ((sl y - 331 / 100 * r) / (169 / 100 * r)), b2.symm (zy y) 0, b2.symm (zy y) 1]
  set T : Set hd.Carrier := {y | (hd.val y).1 ∈ upperSide m}
  have hTo : IsOpen T := by
    have hcy : Continuous fun y : hd.Carrier => (hd.val y).1 :=
      continuous_fst.comp hd.isEmbedding_val.continuous
    refine IsOpen.preimage hcy ?_
    exact ((isOpen_lt continuous_const (hc 0).continuous).inter
      ((isOpen_lt (continuous_const.mul (hc 0).continuous) (hc 1).continuous).inter
        (isOpen_lt (hc 1).continuous (continuous_const.mul (hc 0).continuous))))
  have hT : ∀ y ∈ T, (xy y, sl y) ∈ D ∧ rayPoint (xy y) (sl y) = (hd.val y).1 ∧
      0 < fac (xy y, sl y) ∧ ‖zy y‖ < 1 ∧
      X (sl y) - (X (sl y) - xa) * ‖zy y‖ ^ 2 = xy y := by
    rintro y ⟨h1, h2, h3⟩
    have hx : 0 < xy y := by show 0 < (hd.val y).1 0; linarith
    have hσ : sl y ∈ J := ⟨by rw [lt_div_iff₀ hx]; linarith, by rw [div_lt_iff₀ hx]; linarith⟩
    have hDy : (xy y, sl y) ∈ D := ⟨h1, hσ⟩
    have hp : rayPoint (xy y) (sl y) = (hd.val y).1 := rayPoint_eta hx.ne'
    have hf : 0 < fac (xy y, sl y) :=
      Real.sqrt_pos.2 (mul_pos (hqpos _ hDy) (sub_pos.2 (hXa _ hσ)))
    have h0 := hd.spinFun_val y
    simp only [spinFun] at h0
    rw [← hp, hqeq _ hDy] at h0
    have hn : ‖zy y‖ ^ 2 * (X (sl y) - xa) = X (sl y) - xy y := by
      simp only [zy, norm_smul, norm_inv, Real.norm_of_nonneg hf.le, mul_pow, inv_pow, fac,
        Real.sq_sqrt (mul_pos (hqpos _ hDy) (sub_pos.2 (hXa _ hσ))).le]
      rw [show ‖(hd.val y).2‖ ^ 2 = q (xy y, sl y) * (X (sl y) - xy y) by linarith]
      have hq0 := (hqpos _ hDy).ne'
      have hX0 := (sub_pos.2 (hXa _ hσ)).ne'
      field_simp
    refine ⟨hDy, hp, hf, ?_, by linarith⟩
    by_contra hcon
    have h4 : 1 ≤ ‖zy y‖ ^ 2 := one_le_pow₀ (not_lt.1 hcon)
    nlinarith [hXa _ hσ, (show xa < xy y from h1)]
  have hl : ∀ v, e' (e v) = v := fun v => by
    have hx : 0 < xc v := by linarith [show xa < xc v from (hxc v).1]
    have hsl : sl (e v) = slope v := by
      show (rayPoint (xc v) (slope v)) 1 / (rayPoint (xc v) (slope v)) 0 = _
      rw [rayPoint_zero, rayPoint_one, mul_div_cancel_left₀ _ hx.ne']
    have hxy : xy (e v) = xc v := rfl
    have hf : fac (xc v, slope v) ≠ 0 := (Real.sqrt_pos.2 (mul_pos (hqpos _ (hxc v))
      (sub_pos.2 (hXa _ (hslope v))))).ne'
    have hz : zy (e v) = zc v := by
      simp only [zy, hsl, hxy]
      show (fac (xc v, slope v))⁻¹ • (fac (xc v, slope v) • zc v) = zc v
      rw [smul_smul, inv_mul_cancel₀ hf, one_smul]
    ext i
    simp only [e', hz, hsl]
    fin_cases i
    · show b.symm _ = v 0
      simp only [slope, add_sub_cancel_left, mul_div_cancel_left₀ _
        (by positivity : (169 / 100 * r : ℝ) ≠ 0)]
      exact b.left_inv (mem_univ _)
    · show b2.symm (b2 !₂[v 1, v 2]) 0 = v 1
      rw [b2.left_inv (mem_univ _)]
      rfl
    · show b2.symm (b2 !₂[v 1, v 2]) 1 = v 2
      rw [b2.left_inv (mem_univ _)]
      rfl
  have hin : ∀ y ∈ T, (sl y - 331 / 100 * r) / (169 / 100 * r) ∈ ball (0 : ℝ) 1 ∧
      zy y ∈ ball (0 : Plane) 1 := fun y hy => by
    obtain ⟨⟨-, hσ1, hσ2⟩, -, -, hz, -⟩ := hT y hy
    refine ⟨?_, mem_ball_zero_iff.2 hz⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : 0 < 169 / 100 * r),
      div_lt_one (by positivity), abs_lt]
    constructor <;> linarith
  have hrinv : ∀ y ∈ T, e (e' y) = y := fun y hy => by
    obtain ⟨-, hp, hf, -, hx⟩ := hT y hy
    obtain ⟨h1, h2⟩ := hin y hy
    have hsl : slope (e' y) = sl y := by
      show 331 / 100 * r + 169 / 100 * r * b (b.symm _) = _
      rw [b.right_inv h1, mul_div_cancel₀ _ (by positivity : (169 / 100 * r : ℝ) ≠ 0)]
      ring
    have hzc' : zc (e' y) = zy y := by
      show b2 !₂[b2.symm (zy y) 0, b2.symm (zy y) 1] = zy y
      rw [show !₂[b2.symm (zy y) 0, b2.symm (zy y) 1] = b2.symm (zy y) by
        ext i; fin_cases i <;> rfl]
      exact b2.right_inv h2
    have hxc' : xc (e' y) = xy y := by simp only [xc, hsl, hzc', hx]
    refine hd.val_injective ?_
    show E (e' y) = hd.val y
    simp only [E, hsl, hxc', hzc', hp, zy, smul_smul, mul_inv_cancel₀ hf.ne', one_smul,
      Prod.mk.eta]
  have hfac : ContDiffOn ℝ ∞ fac D := (hq.mul ((hXD.comp contDiffOn_snd fun z hz => hz.2).sub
    contDiffOn_const)).sqrt fun z hz => (mul_pos (hqpos z hz) (sub_pos.2 (hXa _ hz.2))).ne'
  have he : ContDiff ℝ ∞ E := by
    have hv : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : E3 => v i :=
      fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have hs : ContDiff ℝ ∞ slope := contDiff_const.add (contDiff_const.mul
      (OpenPartialHomeomorph.contDiff_univUnitBall.comp (hv 0)))
    have hz : ContDiff ℝ ∞ zc := OpenPartialHomeomorph.contDiff_univUnitBall.comp
      (contDiff_euclidean.2 fun i => by fin_cases i; exacts [hv 1, hv 2])
    have hX' : ContDiff ℝ ∞ fun v => X (slope v) := contDiff_iff_contDiffAt.2 fun v =>
      (hXD.contDiffAt (isOpen_Ioo.mem_nhds (hslope v))).comp v hs.contDiffAt
    have hx : ContDiff ℝ ∞ xc := hX'.sub ((hX'.sub contDiff_const).mul (hz.norm_sq ℝ))
    have hF : ContDiff ℝ ∞ fun v => fac (xc v, slope v) := contDiff_iff_contDiffAt.2 fun v =>
      ContDiffAt.comp (g := fac) v (hfac.contDiffAt (hDo.mem_nhds (hxc v)))
        (hx.prodMk hs).contDiffAt
    exact (contDiff_rayPoint.comp (hx.prodMk hs)).prodMk (hF.smul hz)
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 hd.Carrier ∞ :=
    { toFun := e
      invFun := e'
      source := univ
      target := T
      map_source' := fun v _ => hside v
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun v _ => hl v
      right_inv' := hrinv
      open_source := isOpen_univ
      open_target := hTo
      contMDiffOn_toFun := (contMDiff_iff_contDiff.2 he |> hd.contMDiff_of_comp_val).contMDiffOn
      contMDiffOn_invFun := fun y hy => by
        obtain ⟨hDy, -, hf, -, -⟩ := hT y hy
        obtain ⟨h1, h2⟩ := hin y hy
        have hval := hd.contMDiff_val y
        have hp : ∀ i : Fin 2, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => (hd.val y).1 i) y := fun i =>
          (((hc i).comp contDiff_fst).contMDiff.contMDiffAt).comp y hval
        have hx0 : (hd.val y).1 0 ≠ 0 := by
          have h3 : xa < (hd.val y).1 0 := hy.1
          linarith
        have hsl : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ sl y := (hp 1).div₀ (hp 0) hx0
        have hpair : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (fun y => (xy y, sl y)) y :=
          (hp 0).prodMk_space hsl
        have hfy : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => fac (xy y, sl y)) y :=
          ContMDiffAt.comp (g := fac) y (hfac.contDiffAt (hDo.mem_nhds hDy)).contMDiffAt hpair
        have hw : ContMDiffAt (𝓡 3) 𝓘(ℝ, Plane) ∞ (fun y => (hd.val y).2) y :=
          contDiff_snd.contMDiff.contMDiffAt.comp y hval
        have hzy : ContMDiffAt (𝓡 3) 𝓘(ℝ, Plane) ∞ zy y := (hfy.inv₀ hf.ne').smul hw
        have hb : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞
            (fun y => b.symm ((sl y - 331 / 100 * r) / (169 / 100 * r))) y :=
          (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
            (isOpen_ball.mem_nhds h1)).contMDiffAt.comp y
              (((contDiff_id.sub contDiff_const).div_const _).contMDiff.contMDiffAt.comp y hsl)
        have hb2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, Plane) ∞ (fun y => b2.symm (zy y)) y :=
          (OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
            (isOpen_ball.mem_nhds h2)).contMDiffAt.comp y hzy
        have hassemble : ContDiff ℝ ∞ fun s : ℝ × Plane => (!₂[s.1, s.2 0, s.2 1] : E3) := by
          refine contDiff_euclidean.2 fun i => ?_
          fin_cases i
          exacts [contDiff_fst, (hc 0).comp contDiff_snd, (hc 1).comp contDiff_snd]
        exact (hassemble.contMDiff.contMDiffAt.comp y (hb.prodMk_space hb2)).contMDiffWithinAt }
  refine ⟨e, fun v => ⟨Ψ, mem_univ v, fun _ _ => rfl⟩, fun u v h => by
    rw [← hl u, ← hl v, h], ?_⟩
  exact Subset.antisymm (range_subset_iff.2 hside) fun y hy => ⟨e' y, hrinv y hy⟩

include hg in
/-- **The two balls.** Off the middle parts of the balls the planar points avoid the cut region,
and the balls lie over the two sides. -/
theorem IsCut.exists_balls :
    ∃ e : Fin 2 → E3 → hg.isDefining.Carrier,
      (∀ i, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e i)) ∧ (∀ i, Injective (e i)) ∧
      Disjoint (range (e 0)) (range (e 1)) ∧
      (∀ y ∈ stepDomain e, (hg.isDefining.val y).1 ∉ cutRegion m) ∧
      ∀ y, (hg.isDefining.val y).1 ∉ upperSide m → flipY (hg.isDefining.val y).1 ∉ upperSide m →
        y ∈ stepDomain e := by
  have hr := stepRadius_pos m
  set hd := hg.isDefining
  obtain ⟨e₁, he₁, he₁i, he₁r⟩ := hg.exists_upper_ball
  have hc : ∀ i : Fin 2, Continuous fun q : Plane => q i :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hcy : Continuous fun y : hd.Carrier => (hd.val y).1 :=
    continuous_fst.comp hd.isEmbedding_val.continuous
  set L : Set hd.Carrier := {y | (hd.val y).1 ∈ cutRegion m ∧ 0 ≤ (hd.val y).1 1}
  have hL : IsClosed L := IsClosed.inter
    (((isClosed_le continuous_const (hc 0)).inter
      (isClosed_le (hc 1).abs (continuous_const.mul (hc 0)))).preimage hcy)
    (isClosed_le continuous_const ((hc 1).comp hcy))
  have hgle : ∀ y : hd.Carrier, g (hd.val y).1 ≤ 0 := fun y => by
    have := hd.spinFun_val y
    simp only [spinFun] at this
    nlinarith [sq_nonneg ‖(hd.val y).2‖]
  have hLr : L ⊆ range e₁ := by
    rintro y ⟨hy, hy1⟩
    rw [he₁r]
    refine (hg.mem_side hy (hgle y)).resolve_right fun h => ?_
    have h1 := h.2.1
    simp only [flipY_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    nlinarith [hy.1, stepRadius_le m]
  have hemb : IsOpenEmbedding e₁ := .of_continuous_injective_isOpenMap he₁.contMDiff.continuous
    he₁i he₁.isLocalHomeomorph.isOpenMap
  obtain ⟨R, hR⟩ :=
    (hemb.isInducing.isCompact_preimage' hL.isCompact hLr).isBounded.subset_closedBall
    (0 : E3)
  set k : ℝ := 2 * max R 1 with hk
  have hk0 : 0 < k := by positivity
  let scale : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 k hk0.ne') : E3 ≃L[ℝ] E3).toDiffeomorph
  let A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient :=
    (flipY.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ Plane)).toDiffeomorph
  obtain ⟨φ, hφ, -⟩ := SpunBody.extends_of_ambient hd A fun p => by
    show g (flipY p.1) + ‖p.2‖ ^ 2 = g p.1 + ‖p.2‖ ^ 2
    rw [hg.apply_flipY]
  have hφ1 : ∀ y, (hd.val (φ y)).1 = flipY (hd.val y).1 := fun y => by rw [hφ]; rfl
  have hff : ∀ p : Plane, flipY (flipY p) = p := fun p => by
    ext i; fin_cases i <;> simp [flipY_apply]
  have hscale : ∀ u : E3, scale u = k • u := fun u => rfl
  refine ⟨![e₁ ∘ scale, φ ∘ e₁ ∘ scale], ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e₁ ∘ scale) := fun u =>
      IsLocalDiffeomorphAt.comp _ _ (scale.isLocalDiffeomorph u) (he₁ _)
    intro i
    fin_cases i
    · exact h1
    · exact fun u => IsLocalDiffeomorphAt.comp _ _ (h1 u) (φ.isLocalDiffeomorph _)
  · intro i
    fin_cases i
    · exact he₁i.comp scale.injective
    · exact φ.injective.comp (he₁i.comp scale.injective)
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨u', hu'⟩
    have h1 : (hd.val (e₁ (scale u))).1 ∈ upperSide m := by
      have := mem_range_self (f := e₁) (scale u)
      rwa [he₁r] at this
    have h2 : (hd.val (e₁ (scale u'))).1 ∈ upperSide m := by
      have := mem_range_self (f := e₁) (scale u')
      rwa [he₁r] at this
    have h3 : flipY (hd.val (e₁ (scale u'))).1 = (hd.val (e₁ (scale u))).1 := by
      rw [← hφ1]
      exact congrArg (fun y => (hd.val y).1) hu'
    have h4 := h1.2.1
    rw [← h3] at h4
    simp only [flipY_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
    nlinarith [h2.1, h2.2.1, stepRadius_le m]
  · intro y hy hreg
    apply hy
    have key : ∀ z : hd.Carrier, z ∈ L → z ∈ (e₁ ∘ scale) '' closedBall 0 (1 / 2) := fun z hz => by
      obtain ⟨u, rfl⟩ := hLr hz
      refine ⟨k⁻¹ • u, ?_, ?_⟩
      · have h1 := mem_closedBall_zero_iff.1 (hR (show u ∈ e₁ ⁻¹' L from hz))
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hk0.le,
          inv_mul_le_iff₀ hk0, hk]
        linarith [le_max_left R 1]
      · show e₁ (scale (k⁻¹ • u)) = e₁ u
        rw [hscale, smul_smul, mul_inv_cancel₀ hk0.ne', one_smul]
    rcases le_or_gt 0 ((hd.val y).1 1) with h | h
    · exact .inl (key y ⟨hreg, h⟩)
    · refine .inr ?_
      obtain ⟨u, hu, hu'⟩ := key (φ y) ⟨by
        rw [hφ1]
        simpa [cutRegion, flipY_apply] using hreg, by
        rw [hφ1]
        simp [flipY_apply, h.le]⟩
      refine ⟨u, hu, hd.val_injective ?_⟩
      show hd.val (φ ((e₁ ∘ scale) u)) = hd.val y
      rw [hu', hφ, hφ]
      exact Prod.ext (hff _) rfl
  · intro y h1 h2 hy
    rcases hy with ⟨u, -, hu⟩ | ⟨u, -, hu⟩
    · exact h1 (he₁r.subset ⟨scale u, hu⟩)
    · apply h2
      have h3 : (hd.val (e₁ (scale u))).1 ∈ upperSide m := he₁r.subset (mem_range_self _)
      have h4 : (hd.val y).1 = flipY (hd.val (e₁ (scale u))).1 := by
        rw [← hφ1]
        exact congrArg (fun y => (hd.val y).1) hu.symm
      rwa [h4, hff]

end HandleCalculus

/-
The two curves of the twisted triangle in the band along the first one.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallProfile

/-!
# The two curves in the band along the first

In the band along the first curve this curve is the axis and, in each zone from a corner to the
next window, the second one is the graph of the height.  For a small translation the graph is low
and, off the descent, flat; at the corner it rises through the axis.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.second_apply`, `eq_stripHeight_of_mem`: the graph.
* `KnotFloer.SurgeryFormula.exists_stripHeight_small`: it is low and flat.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.deriv_stripHeight_corner_pos`: it rises at the corner.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open HeegaardFloer (velocity)
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ ρ : ℝ} {γ δ : Circle → S}
  {G : ℝ × ℝ → S}

omit [RiemannSurface S] in
/-- **For small translations the graphs are low and flat.** -/
theorem exists_stripHeight_small (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π) (hρ : 0 < ρ)
    {r : ℝ} (hr : 0 < r) :
    ∃ c₁ > 0, ∀ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ → -c < c₁ → ∀ (w : ℤ) (y : ℝ),
        ((q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) w →
          |stripHeight a₀ δ₀ σ q n m a ε b c ρ w y| < r) ∧
        ((q : ℝ) * y ∈ Ioo (a₀ + (w - 1) * (2 * π) + δ₀ / 2) (a₀ + w * (2 * π) - δ₀ / 2) →
          |deriv (stripHeight a₀ δ₀ σ q n m a ε b c ρ w) y| < r) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hγ.strands.pos
  obtain ⟨c₁, hc₁, h₁⟩ := exists_turnLoop_near (δ₀ := δ₀) (a₀ := a₀) hγ.frame q n ε b
    (mul_pos hρ hr)
  obtain ⟨c₂, hc₂, h₂⟩ := exists_deriv_turnLoop_near (δ₀ := δ₀) (a₀ := a₀) hγ.frame
    hγ.strands.pos hγ.strands.coprime hε hεq hγ.injective b
    (div_pos (mul_pos hρ hr) hq)
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun m a c φ δ D hc w y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨d, hd, -, -, he⟩ := D.twistLoop_stripZone hy
    have hdc : |d| < c₁ := by
      rw [abs_of_nonpos hd.2]
      linarith [hd.1, min_le_left c₁ c₂]
    rw [stripHeight, he, abs_div, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm r]
    exact h₁ d hdc _
  · have hθ := D.cornerHeight_spec.1
    have hδ := D.first.frame.pos
    have hev : stripHeight a₀ δ₀ σ q n m a ε b c ρ w =ᶠ[𝓝 y] fun z =>
        (turnLoop a₀ δ₀ σ q n ε (b + c) (q * z) - turnLoop a₀ δ₀ σ q n ε b (q * z)) / ρ := by
      filter_upwards [(by fun_prop : Continuous fun z : ℝ => (q : ℝ) * z).continuousAt
        (isOpen_Ioo.mem_nhds hy)] with z hz
      obtain ⟨d, -, hdc, -, he⟩ := D.twistLoop_stripZone (x := (q : ℝ) * z) (w := w)
        ⟨hz.1.le, by nlinarith [hz.2, hθ.2]⟩
      rw [stripHeight, he, hdc hz.2.le]
    have hdiff : ∀ b' : ℝ, HasDerivAt (fun z : ℝ => turnLoop a₀ δ₀ σ q n ε b' (q * z))
        (deriv (turnLoop a₀ δ₀ σ q n ε b') (q * y) * q) y := fun b' =>
      (((((isBandStrands_turnLevel hγ.strands.pos hγ.strands.coprime hε hεq
        b').isAngleStrands hγ.frame hγ.injective).isSlopeLevel hγ.frame.pos
          hγ.frame.le_one).contDiff.differentiable (by simp) _).hasDerivAt).comp y
        (((hasDerivAt_id y).const_mul (q : ℝ)).congr_deriv (mul_one _))
    have hd : HasDerivAt (fun z : ℝ =>
        (turnLoop a₀ δ₀ σ q n ε (b + c) (q * z) - turnLoop a₀ δ₀ σ q n ε b (q * z)) / ρ) _ y :=
      ((hdiff (b + c)).sub (hdiff b)).div_const ρ
    rw [hev.deriv_eq, hd.deriv, ← sub_mul, abs_div,
      abs_mul, abs_of_pos hq, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm r, ← lt_div_iff₀ hq]
    exact h₂ c (by rw [abs_of_neg D.neg]; linarith [min_le_right c₁ c₂]) _

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The slope functions of the two curves. -/
theorem isSlopeLevel_loops :
    IsSlopeLevel q n (turnLoop a₀ δ₀ σ q n ε b) ∧
      IsSlopeLevel q (n + q * m) (twistLoop a₀ δ₀ σ q n m a ε (b + c)) :=
  ⟨(D.first.strands.isAngleStrands D.first.frame D.first.injective).isSlopeLevel D.first.frame.pos
      D.first.frame.le_one,
    (D.second.strands.isAngleStrands D.second.frame D.second.injective).isSlopeLevel
      D.first.frame.pos D.first.frame.le_one⟩

omit [RiemannSurface S] in
/-- The height is smooth. -/
theorem contDiff_stripHeight (w : ℤ) :
    ContDiff ℝ ∞ (stripHeight a₀ δ₀ σ q n m a ε b c ρ w) :=
  ((((D.isSlopeLevel_loops).2.contDiff.comp (contDiff_const.mul contDiff_id)).add
    contDiff_const).sub ((D.isSlopeLevel_loops).1.contDiff.comp
      (contDiff_const.mul contDiff_id))).div_const ρ

omit [RiemannSurface S] in
/-- The height repeats after the `q` windows of a period. -/
theorem stripHeight_add_period (w k : ℤ) (y : ℝ) :
    stripHeight a₀ δ₀ σ q n m a ε b c ρ (w + k * q) (y + k * (2 * π)) =
      stripHeight a₀ δ₀ σ q n m a ε b c ρ w y := by
  obtain ⟨h1, h2⟩ := D.isSlopeLevel_loops
  simp only [stripHeight]
  rw [show (q : ℝ) * (y + k * (2 * π)) = q * y + k * (q * (2 * π)) by ring, h1.add_int_mul,
    h2.add_int_mul]
  push_cast
  ring

variable (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G)

include hG

omit [RiemannSurface S] in
/-- The axis is the first curve. -/
theorem first_apply (y : ℝ) : γ (Circle.exp y) = G (y, 0) :=
  hG.apply_zero D.first.injective D.isSlopeLevel_loops.1 D.first.curve.apply_eq y

omit [RiemannSurface S] in
/-- Only the axis is on the first curve. -/
theorem first_only {p : ℝ × ℝ} (hp : |p.2| < 1) (h : G p ∈ range γ) : p.2 = 0 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  rw [D.first_apply hG] at hu
  exact (hG.isBand.injective p (y, 0) hp (by simp) hu.symm).1

omit [RiemannSurface S] in
/-- **The second curve is the graph of the height.** -/
theorem second_apply {w : ℤ} {y : ℝ} (h : |stripHeight a₀ δ₀ σ q n m a ε b c ρ w y| < 1) :
    δ (Circle.exp y) = G (y, stripHeight a₀ δ₀ σ q n m a ε b c ρ w y) := by
  refine hG.eq_of_torusPoint D.first.injective
    (w := twistLoop a₀ δ₀ σ q n m a ε (b + c) (q * y)) (l := -((1 - w) * m)) h ?_ ?_
  · rw [D.second.curve.apply_eq, ← twistLoop, D.isSlopeLevel_loops.2.torusLoop_exp]
  · rw [stripHeight, mul_div_cancel₀ _ hG.pos.ne']
    push_cast
    ring

omit [RiemannSurface S] in
/-- **In a zone only the graph is on the second curve**, when the graphs are low. -/
theorem eq_stripHeight_of_mem
    (hlow : ∀ (w : ℤ) (y : ℝ), (q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) w →
      |stripHeight a₀ δ₀ σ q n m a ε b c ρ w y| < 1)
    {w : ℤ} {p : ℝ × ℝ} (hp₁ : (q : ℝ) * p.1 ∈ stripZone a₀ δ₀ (cornerHeight m a c) w)
    (hp : |p.2| < 1) (h : G p ∈ range δ) :
    p.2 = stripHeight a₀ δ₀ σ q n m a ε b c ρ w p.1 := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  have e := congrArg ι hu
  rw [D.second.curve.apply_eq, ← twistLoop, D.isSlopeLevel_loops.2.torusLoop_exp,
    hG.apply_eq p hp] at e
  obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 e
  have hy : (q : ℝ) * y ∈ stripZone a₀ δ₀ (cornerHeight m a c) (w + k) := by
    rw [hk]
    constructor <;> push_cast <;> linarith [hp₁.1, hp₁.2]
  have hlow' := hlow _ _ hy
  rw [D.second_apply hG hlow'] at hu
  obtain ⟨h2, l, hl⟩ := hG.isBand.injective _ p hlow' hp hu
  simp only at h2 hl
  have hkl : k = l * q := by
    have : ((k : ℤ) : ℝ) * (2 * π) = ((l * q : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linear_combination -hk + (q : ℝ) * hl
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  rw [← h2, hkl, show y = p.1 + l * (2 * π) by linarith, D.stripHeight_add_period]

/-- **At the corner the graph rises through the axis.** -/
theorem deriv_stripHeight_corner_pos {w : ℤ} {y : ℝ}
    (hy : (q : ℝ) * y = a₀ + w * (2 * π) - δ₀ * cornerHeight m a c) :
    stripHeight a₀ δ₀ σ q n m a ε b c ρ w y = 0 ∧
      0 < deriv (stripHeight a₀ δ₀ σ q n m a ε b c ρ w) y := by
  set h := stripHeight a₀ δ₀ σ q n m a ε b c ρ w
  have hq : (0 : ℝ) < q := by exact_mod_cast D.first.strands.pos
  have hδ := D.first.frame.pos
  have hθ := D.cornerHeight_spec.1
  have hzone : ∀ᶠ z in 𝓝[<] y, (q : ℝ) * z ∈ stripZone a₀ δ₀ (cornerHeight m a c) w := by
    have h1 : a₀ + (w - 1) * (2 * π) + δ₀ / 2 < q * y := by
      rw [hy]
      nlinarith [D.first.frame.le_one, Real.pi_gt_three, hθ.2]
    filter_upwards [nhdsWithin_le_nhds
      ((by fun_prop : Continuous fun z : ℝ => (q : ℝ) * z).continuousAt
        (Ioi_mem_nhds h1)), self_mem_nhdsWithin] with z hz hz'
    exact ⟨le_of_lt hz, by rw [← hy]; exact mul_le_mul_of_nonneg_left (le_of_lt hz') hq.le⟩
  have h0 : h y = 0 := ((D.stripHeight_nonpos hG.pos (y := y) (w := w)
    ⟨by rw [hy]; nlinarith [D.first.frame.le_one, Real.pi_gt_three, hθ.2], hy.le⟩).2).2 hy
  refine ⟨h0, ?_⟩
  have hd : HasDerivAt h (deriv h y) y :=
    ((D.contDiff_stripHeight w).differentiable (by simp) y).hasDerivAt
  have hnn : 0 ≤ deriv h y := by
    refine ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE y)) ?_
    filter_upwards [hzone, self_mem_nhdsWithin] with z hz hz'
    rw [slope_def_field, h0, sub_zero]
    exact div_nonneg_of_nonpos (D.stripHeight_nonpos hG.pos hz).1 (sub_nonpos.2 (le_of_lt hz'))
  refine hnn.lt_of_ne fun hz => ?_
  -- otherwise the curves would touch
  have hev : ∀ᶠ z in 𝓝 y, |h z| < 1 :=
    (D.contDiff_stripHeight w).continuous.abs.continuousAt.preimage_mem_nhds
      (Iio_mem_nhds (by rw [show stripHeight a₀ δ₀ σ q n m a ε b c ρ w y = 0 from h0]; norm_num))
  have hsm : ∀ {e : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ e →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun z : ℝ => e (Circle.exp z) := fun he =>
    (he.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have v₁ : velocity γ (Circle.exp y) = bandDeriv G (y, 0) (1, 0) :=
    hG.isBand.velocity_eq (hsm D.first.curve.isSmoothEmbedding) (q := fun z => (z, (0 : ℝ)))
      ((hasDerivAt_id y).prodMk (hasDerivAt_const y (0 : ℝ)))
      (Eventually.of_forall (D.first_apply hG))
  have v₂ : velocity δ (Circle.exp y) = bandDeriv G (y, 0) (1, 0) := by
    have := hG.isBand.velocity_eq (hsm D.second.curve.isSmoothEmbedding) (q := fun z => (z, h z))
      ((hasDerivAt_id y).prodMk hd) (hev.mono fun z hz => D.second_apply hG hz)
    rwa [h0, ← hz] at this
  have he : shiftedFamily F φ γ F.μ (Circle.exp y) = fractionalFamily F δ F.μ (Circle.exp y) := by
    rw [shiftedFamily_self, fractionalFamily_self, D.first_apply hG,
      D.second_apply hG (w := w) hev.self_of_nhds,
      show stripHeight a₀ δ₀ σ q n m a ε b c ρ w y = 0 from h0]
  have hcross := D.crosses_first_second F.μ F.μ (Circle.exp y) (Circle.exp y) he
  rw [shiftedFamily_self, fractionalFamily_self, v₁, v₂, Complex.mul_im, Complex.conj_re,
    Complex.conj_im] at hcross
  exact hcross (by ring)

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end

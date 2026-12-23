import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Bochner

/-!
# The inequality of Bochner, Kodaira and Nakano

Let `W` be a field of type `(1, 0)` with values in the `k`-th power of a positive line bundle on a
compact complex manifold with a smooth measure, whose dual form of type `(0, 1)` is closed. If the
curvature of the power and of the measure together is at least `c` times the Kähler form, then
`c ‖W‖² ≤ ‖∂̄* W‖²`.

## Main definitions

* `FurtherTheory.Faithful.PositiveLine.IsClosedField`: fields with closed dual form.
* `FurtherTheory.Faithful.PositiveLine.normSq`: the square norm of a field.

## Main results

* `FurtherTheory.Faithful.PositiveLine.IsClosedField.mul_integral_normSq_le`: the inequality.
-/

open MeasureTheory Set Matrix
open scoped Manifold ContDiff Topology ComplexConjugate ComplexOrder

noncomputable section

namespace FurtherTheory.Faithful

variable {m : ℕ}

/-- The Levi form of a combination of two functions. -/
theorem levi_mul_sub {φ w : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ} (hφ : ContDiffAt ℝ ∞ φ z)
    (hw : ContDiffAt ℝ ∞ w z) (r : ℝ) :
    levi (fun y => r * φ y - w y) z = (r : ℂ) • levi φ z - levi w z := by
  have hφ' := contDiffAt_ofReal_comp hφ
  have hw' := contDiffAt_ofReal_comp hw
  ext a c
  have h1 : dHol (Pi.single a 1) (fun y => ((r * φ y - w y : ℝ) : ℂ)) =ᶠ[𝓝 z] fun y =>
      (r : ℂ) • dHol (Pi.single a 1) (fun y => (φ y : ℂ)) y -
        dHol (Pi.single a 1) (fun y => (w y : ℂ)) y := by
    filter_upwards [(hφ'.of_le (m := 1) (by simp)).eventually (by simp),
      (hw'.of_le (m := 1) (by simp)).eventually (by simp)] with y hy hy'
    have h2 := hy.differentiableAt (by simp)
    simp only [Complex.ofReal_sub, Complex.ofReal_mul]
    rw [dHol, wirtinger_sub (h2.const_mul _) (hy'.differentiableAt (by simp))]
    exact congrArg (· - _) (wirtinger_const_smul _ h2)
  have h3 := (contDiffAt_wirtinger hφ' (-Complex.I) (Pi.single a 1)).differentiableAt (by simp)
  have h4 := (contDiffAt_wirtinger hw' (-Complex.I) (Pi.single a 1)).differentiableAt (by simp)
  exact (wirtinger_congr h1).trans ((wirtinger_sub (h3.const_smul (r : ℂ)) h4).trans
    (congrArg (· - _) (wirtinger_const_smul _ h3)))

namespace PositiveLine

variable {n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {L : PositiveLine n m M P} {k : ℕ}

variable (L k) in
/-- A smooth field of type `(1, 0)` with values in the `k`-th power whose dual form of type `(0, 1)`
for the Kähler metric is closed. -/
structure IsClosedField (W : M → (Fin m → ℂ) → Fin m → ℂ) : Prop extends L.IsField k W where
  closed : ∀ x, ∀ z ∈ (L.chart x).target, ∀ a c,
    dBar (Pi.single c 1) (fun y => dualForm (L.weight x) (W x) y a) z =
      dBar (Pi.single a 1) (fun y => dualForm (L.weight x) (W x) y c) z

/-- The gradient of a smooth section has the closed dual form `∂̄f`. -/
theorem isClosedField_grad {f : P → ℂ} (hf : f ∈ L.smoothSections k) :
    L.IsClosedField k (L.grad k f) where
  toIsField := L.isField_grad k hf
  closed x z hz a c := by
    have hz' := (L.chart x).open_target.mem_nhds hz
    have h : ∀ a, (fun y => dualForm (L.weight x) (L.grad k f x) y a) =ᶠ[𝓝 z]
        dBar (Pi.single a 1) (L.coeff k f x) := fun a => by
      filter_upwards [hz'] with y hy using dualForm_dbarGrad (L.posDef_levi x y hy) _ a
    rw [dBar, wirtinger_congr (h a), dBar, wirtinger_congr (h c)]
    exact wirtinger_comm ((hf.2 x).contDiffAt hz') _ _ _ _

variable (L k) in
/-- The square norm of a field with values in the `k`-th power, read in the chart at the point. -/
def normSq (W : M → (Fin m → ℂ) → Fin m → ℂ) (p : M) : ℝ :=
  Real.exp (-(k * L.weight p (L.chart p p))) * (W p (L.chart p p) ⬝ᵥ
    star (dualForm (L.weight p) (W p) (L.chart p p))).re

variable {W : M → (Fin m → ℂ) → Fin m → ℂ}

/-- The square norm of a field can be read in every chart. -/
theorem IsField.normSq_eq (hW : L.IsField k W) {x p : M} (hp : p ∈ (L.chart x).source) :
    L.normSq k W p = Real.exp (-(k * L.weight x (L.chart x p))) * (W x (L.chart x p) ⬝ᵥ
      star (dualForm (L.weight x) (W x) (L.chart x p))).re := by
  obtain ⟨G, hGd, hG⟩ := L.exists_frame_change x p
  have hz := L.mem_source_change hp (L.mem_source p)
  have hc : L.chart p ((L.chart x).symm (L.chart x p)) = L.chart p p := by
    rw [(L.chart x).left_inv hp]
  have h1 := exp_weight_eq k hG hz
  have h2 := levi_weight_eq hGd hG hz
  have h3 := hW.change hGd hG hz
  rw [hc] at h1 h2 h3
  have h4 : dualForm (L.weight x) (W x) (L.chart x p) = G (L.chart x p) ^ k •
      ((jacobian (L.chart p ∘ (L.chart x).symm) (L.chart x p)).map conj)ᵀ.mulVec
        (dualForm (L.weight p) (W p) (L.chart p p)) := by
    rw [dualForm, h2, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jacobian_mulVec, h3, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
    rfl
  rw [normSq, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul, h1, h4, star_smul, dotProduct_smul,
    star_conj_transpose_mulVec, dotProduct_comm (W x _), ← Matrix.dotProduct_mulVec,
    jacobian_mulVec, h3, dotProduct_smul, dotProduct_comm (star _), Complex.star_def]
  simp only [smul_eq_mul]
  congr 1
  ring

/-- The square norm of the gradient of a section is that of `∂̄f`. -/
theorem normSq_grad (f : P → ℂ) (p : M) : L.normSq k (L.grad k f) p = (L.dbarInner k f f p).re := by
  have h : dualForm (L.weight p) (L.grad k f p) (L.chart p p) =
      fun a => dBar (Pi.single a 1) (L.coeff k f p) (L.chart p p) :=
    funext fun a => dualForm_dbarGrad (L.posDef_levi p _ ((L.chart p).map_source (L.mem_source p)))
      _ a
  rw [normSq, dbarInner, Complex.re_ofReal_mul, h]
  rfl

/-- The square norm of a smooth field is continuous. -/
theorem IsField.continuous_normSq (hW : L.IsField k W) : Continuous (L.normSq k W) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hx := L.mem_source x
  have hz := (L.chart x).open_target.mem_nhds ((L.chart x).map_source hx)
  have hw := (L.contDiffOn_weight x).contDiffAt hz
  have hWz := (hW.contDiffOn x).contDiffAt hz
  have h1 : ContinuousAt (fun z => Real.exp (-(k * L.weight x z)) *
      (W x z ⬝ᵥ star (dualForm (L.weight x) (W x) z)).re) (L.chart x x) :=
    (continuousAt_const.mul hw.continuousAt).neg.rexp.mul
      ((Complex.continuous_re.comp
        (continuous_fst.dotProduct continuous_snd.star)).continuousAt.comp
          (hWz.continuousAt.prodMk (contDiffAt_dualForm hw hWz).continuousAt))
  refine (h1.comp ((L.chart x).continuousAt hx)).congr ?_
  filter_upwards [(L.chart x).open_source.mem_nhds hx] with p hp using (hW.normSq_eq hp).symm

/-- Constant functions are sections of the trivial power. -/
theorem one_mem_smoothSections : (1 : P → ℂ) ∈ L.smoothSections 0 := by
  have hc : ∀ x, L.coeff 0 1 x = fun _ => 1 := fun x => funext fun z => by simp [coeff]
  exact ⟨fun x p _ => by rw [hc]; simp, fun x => by rw [hc]; exact contDiffOn_const⟩

/-- The mean of the divergence of a field is zero. -/
theorem IsField.integral_adjSection_eq_zero [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] (ν : L.Density) (hW : L.IsField 0 W) :
    ∫ p, adjSection ν 0 W (L.lift p) ∂ν.measure = 0 := by
  have h := hW.integral_inner_adjSection ν L.one_mem_smoothSections
  have h2 : ∀ p, L.inner (adjSection ν 0 W) 1 p = adjSection ν 0 W (L.lift p) := fun p => by
    simp [inner]
  have h3 : ∀ p, L.fieldInner 0 W 1 p = 0 := fun p => by
    have hc : L.coeff 0 1 p = fun _ => 1 := funext fun z => by simp [coeff]
    simp [fieldInner, hc, wirtinger]
  simpa only [h2, h3, integral_zero] using h

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **The inequality of Bochner, Kodaira and Nakano.** -/
theorem IsClosedField.mul_integral_normSq_le (ν : L.Density) (hW : L.IsClosedField k W) {c : ℝ}
    (hc : ∀ x, ∀ z ∈ (L.chart x).target,
      (((k - c : ℝ) : ℂ) • levi (L.weight x) z - levi (ν.log x) z).PosSemidef) :
    c * ∫ p, L.normSq k W p ∂ν.measure ≤
      (∫ p, L.inner (adjSection ν k W) (adjSection ν k W) p ∂ν.measure).re := by
  set h := adjSection ν k W with hdef
  have hh : h ∈ L.smoothSections k := hW.adjSection_mem ν
  have hV := hW.bochnerField hh
  have hle : ∀ p, c * L.normSq k W p - (L.inner h h p).re ≤
      -(adjSection ν 0 (L.bochnerField k W h) (L.lift p)).re := fun p => by
    have hp := L.mem_source p
    have hz := (L.chart p).map_source hp
    have hz' := (L.chart p).open_target.mem_nhds hz
    set z := L.chart p p with hzdef
    have hw := (L.contDiffOn_weight p).contDiffAt hz'
    have hl := (ν.contDiffOn_log p).contDiffAt hz'
    have hWz := (hW.contDiffOn p).contDiffAt hz'
    have hpos := L.posDef_levi p z hz
    let ψ : (Fin m → ℂ) → ℝ := fun y => k * L.weight p y - ν.log p y
    have hψ : ContDiffAt ℝ ∞ ψ z := (contDiffAt_const.mul hw).sub hl
    have hcoeff : ∀ y ∈ (L.chart p).target, L.coeff k h p y = -weightedDiv ψ (W p) y :=
      fun y hy => hW.coeff_adjSection ν hy
    -- the three terms of the identity
    have h1 : L.normSq k W p = Real.exp (-(k * L.weight p z)) *
        (∑ a, ∑ b, levi (L.weight p) z a b * (W p z a * conj (W p z b))).re := by
      rw [normSq, dotProduct_star_dualForm hpos.1]
    have h2 : (L.inner h h p).re =
        Real.exp (-(k * L.weight p z)) * ‖weightedDiv ψ (W p) z‖ ^ 2 := by
      rw [L.inner_eq k hh hh hp, ← hzdef, hcoeff z hz, Complex.re_ofReal_mul, Complex.mul_conj',
        norm_neg, ← Complex.ofReal_pow, Complex.ofReal_re]
    have h3 : adjSection ν 0 (L.bochnerField k W h) (L.lift p) = -(Real.exp (-(k * L.weight p z)) *
        weightedDiv ψ (fun y => dBar (W p y) (W p) y -
          conj (weightedDiv ψ (W p) y) • W p y) z) := by
      have h6 : L.bochnerField k W h p =ᶠ[𝓝 z] fun y => (Real.exp (-(k * L.weight p y)) : ℂ) •
          (dBar (W p y) (W p) y - conj (weightedDiv ψ (W p) y) • W p y) := by
        filter_upwards [hz'] with y hy
        rw [bochnerField, hcoeff y hy, map_neg, neg_smul, ← sub_eq_add_neg]
      have h7 : (fun y => k * L.weight p y + (((0 : ℕ) : ℝ) * L.weight p y - ν.log p y)) = ψ :=
        funext fun y => by simp only [ψ]; ring
      have h8 : ContDiffAt ℝ ∞ (fun y => dBar (W p y) (W p) y -
          conj (weightedDiv ψ (W p) y) • W p y) z :=
        (contDiffAt_dBar_self hWz).sub ((contDiffAt_conj (contDiffAt_weightedDiv hψ hWz)).smul hWz)
      rw [adjSection, proj_lift, pow_zero, mul_one, adjCoeff, weightedDiv_congr h6,
        weightedDiv_exp_smul ((contDiffAt_const.mul hw).differentiableAt (by simp))
          (((contDiffAt_const.mul hw).sub hl).differentiableAt (by simp))
          (h8.differentiableAt (by simp)), h7]
    have h4 : 0 ≤ (∑ a, ∑ c, dBar (Pi.single c 1) (fun y => W p y a) z *
        conj (dBar (Pi.single a 1) (fun y => W p y c) z)).re :=
      re_sum_mul_conj_nonneg hpos
        (isSymm_levi_mul_dBar hw (hWz.differentiableAt (by simp)) (hW.closed p z hz))
    have h5 : 0 ≤ (∑ a, ∑ b, levi ψ z a b * (W p z a * conj (W p z b))).re -
        c * (∑ a, ∑ b, levi (L.weight p) z a b * (W p z a * conj (W p z b))).re := by
      refine (Complex.le_def.1
        ((hc p z hz).dotProduct_mulVec_nonneg (star (W p z)))).1.trans_eq ?_
      rw [← Complex.re_ofReal_mul, ← Complex.sub_re, levi_mul_sub hw hl]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Pi.star_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.star_def, Complex.conj_conj, Complex.ofReal_sub]
      ring
    rw [h1, h2, h3, ← Complex.neg_re, neg_neg, Complex.re_ofReal_mul, re_weightedDiv hψ hWz]
    have h6 := mul_nonneg (Real.exp_nonneg (-(k * L.weight p z))) (add_nonneg h4 h5)
    linarith
  have hint : ∀ {f g : P → ℂ} {l : ℕ}, f ∈ L.smoothSections l → g ∈ L.smoothSections l →
      Integrable (L.inner f g) ν.measure := fun hf hg =>
    (L.continuous_inner hf hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN : Integrable (L.normSq k W) ν.measure :=
    hW.continuous_normSq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hA : Integrable (fun p => adjSection ν 0 (L.bochnerField k W h) (L.lift p)) ν.measure :=
    (hint (hV.adjSection_mem ν) L.one_mem_smoothSections).congr
      (Filter.Eventually.of_forall fun p => by simp [inner])
  have h1 := integral_mono ((hN.const_mul c).sub (hint hh hh).re) hA.re.neg hle
  simp only [Pi.sub_apply, Pi.neg_apply] at h1
  rw [integral_sub (hN.const_mul c) (hint hh hh).re, integral_const_mul, integral_re (hint hh hh),
    integral_neg, integral_re hA, hV.integral_adjSection_eq_zero ν, map_zero, neg_zero] at h1
  exact sub_nonpos.1 h1

end PositiveLine

end FurtherTheory.Faithful

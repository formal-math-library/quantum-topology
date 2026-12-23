/-
Sums of tame perturbations of the Chern-Simons-Dirac functional.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Gauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Norms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm

/-!
# Sums of tame perturbations

The sum of two tame perturbations of the Chern-Simons-Dirac functional is tame: the Sobolev norms in
the definition obey the triangle inequality, the covariant ones up to a factor.

## Main results

* `FurtherProofs.MonopoleKnot.fieldDerivative_add`: derivatives of sums.
* `FurtherProofs.MonopoleKnot.isTame_add`: sums of tame perturbations are tame.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The squares of the norms of sums. -/
private theorem norm_sq_le {V : Type*} [NormedAddCommGroup V] {v a b : V} (h : v = a + b) :
    ‖v‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have := norm_add_le a b
  rw [h]
  nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

/-- The squares of sums. -/
private theorem sq_le {v a b : ℝ} (h : v = a + b) : v ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  rw [h]
  nlinarith [sq_nonneg (a - b)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Differences of smooth pairs are smooth. -/
theorem isSmoothField_sub {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x)
    (hh : IsSmoothField h) : IsSmoothField (x - h) :=
  ⟨hx.1.sub hh.1, hx.2.sub hh.2⟩

/-- Derivatives of all orders of a sum. -/
theorem fieldDerivative_add_of_forall (hq : IsSmoothMap q) (hq' : IsSmoothMap q') {m : ℕ}
    {h : Fin m → MonopoleFloer.Field Y} (hh : ∀ i, IsSmoothField (h i)) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) :
    fieldDerivative (q + q') h x = fieldDerivative q h x + fieldDerivative q' h x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    have hs : IsSmoothFamily fun s : ℝ => x + s • h 0 :=
      isSmoothFamily_add (isSmoothFamily_const hx)
        (isSmoothFamily_smul (isSmoothFamily_const (hh 0)) contDiff_id)
    have hf : ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}, IsSmoothMap q → ∀ y,
        ContDiff ℝ ∞ (fun s : ℝ => (fieldDerivative q (Fin.tail h) (x + s • h 0)).1 y) ∧
          ContDiff ℝ ∞ (fun s : ℝ => (fieldDerivative q (Fin.tail h) (x + s • h 0)).2 y) :=
      fun hq y => contDiff_of_isSmoothFamily (isSmoothFamily_fieldDerivative hq
        (fun i => isSmoothFamily_const (hh i.succ)) hs) y
    have he : ∀ s : ℝ, fieldDerivative (q + q') (Fin.tail h) (x + s • h 0) =
        fieldDerivative q (Fin.tail h) (x + s • h 0) +
          fieldDerivative q' (Fin.tail h) (x + s • h 0) := fun s =>
      ih (fun i => hh i.succ) (isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hs
        (contDiff_const (c := s))))
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · show deriv (fun s : ℝ => (fieldDerivative (q + q') (Fin.tail h) (x + s • h 0)).1 y) 0 = _
      simp only [he]
      exact deriv_fun_add ((hf hq y).1.differentiable (by simp) 0)
        ((hf hq' y).1.differentiable (by simp) 0)
    · show deriv (fun s : ℝ => (fieldDerivative (q + q') (Fin.tail h) (x + s • h 0)).2 y) 0 = _
      simp only [he]
      exact deriv_fun_add ((hf hq y).2.differentiable (by simp) 0)
        ((hf hq' y).2.differentiable (by simp) 0)

/-- The derivative of a sum. -/
theorem fieldDerivative_add (hq : IsSmoothMap q) (hq' : IsSmoothMap q')
    {x h : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (q + q') ![h] x = fieldDerivative q ![h] x + fieldDerivative q' ![h] x :=
  fieldDerivative_add_of_forall hq hq' (by simpa using hh) hx

section Covariant

variable (he u) in
/-- The density of the covariant norm of a path. -/
def covariantSq (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) (w : ℝ → MonopoleFloer.Field Y) (t : ℝ)
    (y : Y) : ℝ :=
  ‖(w t).2 y‖ ^ 2 + ∑ i, (w t).1 y i ^ 2 +
    ‖deriv (fun s => (w s).2 y) t + (c t y / 2) •
      spinorSMul (direction he u y) Complex.I ((w t).2 y)‖ ^ 2 +
    ∑ i, ‖spinorDeriv he u y (a t y) ((w t).2 y) (fun j => frameDeriv e j (w t).2 y) i‖ ^ 2 +
    ∑ i, deriv (fun s => (w s).1 y i) t ^ 2 +
    ∑ i, ∑ j, frameDeriv e j (fun p => (w t).1 p i) y ^ 2

variable {c : ℝ → Y → ℝ} {a : ℝ → Y → Fin 3 → ℝ} {w w' : ℝ → MonopoleFloer.Field Y}

/-- The density of the covariant norm of a smooth path is continuous. -/
theorem continuous_covariantSq (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hc : Continuous fun p : ℝ × Y => c p.1 p.2)
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    (hw : IsSmoothFamily w) : Continuous fun p : ℝ × Y => covariantSq he u c a w p.1 p.2 := by
  have hψ : Continuous fun p : ℝ × Y => spinorSMul (direction he u p.2) Complex.I
      ((w p.1).2 p.2) := (hw.2.continuous.mul
        ((imQCLM.continuous.comp hn.continuous).comp continuous_snd)).neg.congr fun p => by
    show -((w p.1).2 p.2 * imQ (direction he u p.2)) = _
    simp [spinorSMul]
  exact (((((hw.2.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
    (hw.form_apply i).continuous.pow 2)).add
    (((contMDiff_deriv_family (F := fun t => (w t).2) hw.2).continuous.add
      ((hc.div_const 2).smul hψ)).norm.pow 2)).add
    (continuous_finsetSum _ fun i _ => (contMDiff_spinorDeriv_family he hn (z := fun t =>
      (a t, (w t).2)) ⟨ha, hw.2⟩ i).continuous.norm.pow 2)).add
    (continuous_finsetSum _ fun i _ => (contMDiff_deriv_family (F := fun t y => (w t).1 y i)
      (hw.form_apply i)).continuous.pow 2)).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (contMDiff_frameDeriv_family he j (F := fun t y => (w t).1 y i)
        (hw.form_apply i)).continuous.pow 2)

/-- The densities of the covariant norms of sums. -/
theorem covariantSq_add_le (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w') (t : ℝ) (y : Y) :
    covariantSq he u c a (w + w') t y ≤
      2 * (covariantSq he u c a w t y + covariantSq he u c a w' t y) := by
  have h1 := contDiff_of_isSmoothFamily hw y
  have h2 := contDiff_of_isSmoothFamily hw' y
  have e3 : deriv (fun s => ((w + w') s).2 y) t + (c t y / 2) •
      spinorSMul (direction he u y) Complex.I (((w + w') t).2 y) =
        (deriv (fun s => (w s).2 y) t + (c t y / 2) •
          spinorSMul (direction he u y) Complex.I ((w t).2 y)) + (deriv (fun s => (w' s).2 y) t +
          (c t y / 2) • spinorSMul (direction he u y) Complex.I ((w' t).2 y)) := by
    rw [show deriv (fun s => ((w + w') s).2 y) t = _ from deriv_fun_add
      (h1.2.differentiable (by simp) t) (h2.2.differentiable (by simp) t)]
    simp only [Pi.add_apply, Prod.snd_add, spinorSMul, add_mul, smul_add]
    abel
  have e4 : ∀ i, spinorDeriv he u y (a t y) (((w + w') t).2 y)
      (fun j => frameDeriv e j ((w + w') t).2 y) i =
        spinorDeriv he u y (a t y) ((w t).2 y) (fun j => frameDeriv e j (w t).2 y) i +
          spinorDeriv he u y (a t y) ((w' t).2 y) (fun j => frameDeriv e j (w' t).2 y) i :=
    fun i => by
      rw [spinorDeriv, show frameDeriv e i ((w + w') t).2 y = _ from
        frameDeriv_fun_add e i ((isSmoothField_slice hw t).2.mdifferentiableAt (by simp))
          ((isSmoothField_slice hw' t).2.mdifferentiableAt (by simp))]
      simp only [spinorDeriv, Pi.add_apply, Prod.snd_add, add_mul, mul_add, smul_add]
      abel
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (norm_sq_le (a := (w t).2 y) (b := (w' t).2 y) rfl)
    (Finset.sum_le_sum fun i _ => sq_le (a := (w t).1 y i) (b := (w' t).1 y i) rfl))
    (norm_sq_le e3)) (Finset.sum_le_sum fun i _ => norm_sq_le (e4 i)))
    (Finset.sum_le_sum fun i _ => sq_le (deriv_fun_add
      ((contDiff_pi.1 h1.1 i).differentiable (by simp) t)
        ((contDiff_pi.1 h2.1 i).differentiable (by simp) t)))) (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => sq_le (frameDeriv_fun_add e j
        ((contMDiff_pi_space.1 (isSmoothField_slice hw t).1 i).mdifferentiableAt (by simp))
        ((contMDiff_pi_space.1 (isSmoothField_slice hw' t).1 i).mdifferentiableAt
          (by simp))))).trans_eq ?_
  simp only [covariantSq, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  ring

end Covariant

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Sums of maps whose derivatives extend continuously, for norms with the triangle inequality. -/
theorem extendsContinuously_add {k m : ℕ} {σ : Fin m → (ℝ → MonopoleFloer.Field Y) → ℝ}
    {l : (ℝ → MonopoleFloer.Field Y) → ℝ}
    (hl : ∀ {z w : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → IsSmoothFamily w →
      l (z + w) ≤ l z + l w)
    (hq : IsSmoothMap q) (hq' : IsSmoothMap q') (h : ExtendsContinuously e q k σ l)
    (h' : ExtendsContinuously e q' k σ l) : ExtendsContinuously e (q + q') k σ l := by
  have hs : ∀ {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}, IsSmoothMap q →
      ∀ {v : Fin m → ℝ → MonopoleFloer.Field Y}, (∀ i, IsSmoothFamily (v i)) →
      ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z →
        IsSmoothFamily (slicewiseDerivative q v z) := fun hq _ hv _ hz =>
    isSmoothFamily_fieldDerivative hq hv hz
  have hadd : ∀ {v : Fin m → ℝ → MonopoleFloer.Field Y}, (∀ i, IsSmoothFamily (v i)) →
      ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → slicewiseDerivative (q + q') v z =
        slicewiseDerivative q v z + slicewiseDerivative q' v z := fun hv _ hz => funext fun t =>
    fieldDerivative_add_of_forall hq hq' (fun i => isSmoothField_slice (hv i) t)
      (isSmoothField_slice hz t)
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 z hz
    obtain ⟨C', hC'⟩ := h'.1 z hz
    refine ⟨C + C', fun v hv => ?_⟩
    rw [hadd hv hz, add_mul]
    exact (hl (hs hq hv hz) (hs hq' hv hz)).trans (add_le_add (hC v hv) (hC' v hv))
  · filter_upwards [h.2 z hz hc (ε / 2) (half_pos hε), h'.2 z hz hc (ε / 2) (half_pos hε)] with p
      hp hp' v hv
    rw [hadd hv (hz _), hadd hv (hz _), add_sub_add_comm]
    exact (hl ((smoothPaths Y).sub_mem (hs hq hv (hz _)) (hs hq hv (hz _)))
      ((smoothPaths Y).sub_mem (hs hq' hv (hz _)) (hs hq' hv (hz _)))).trans
        ((add_le_add (hp v hv) (hp' v hv)).trans_eq (by ring))

variable [CompactSpace Y] (he)

include he

/-- The triangle inequality for the dual norms of smooth paths. -/
theorem dualPathNorm_add_le (k : ℕ) {z w : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z)
    (hw : IsSmoothFamily w) :
    dualPathNorm e k (z + w) ≤ dualPathNorm e k z + dualPathNorm e k w := by
  refine Real.sSup_le ?_ (add_nonneg (dualPathNorm_nonneg k z) (dualPathNorm_nonneg k w))
  rintro r ⟨v, hv, hs, hn, rfl⟩
  have h : pathPairing e (z + w) v = pathPairing e z v + pathPairing e w v := by
    rw [pathPairing, pathPairing, pathPairing, ← integral_add
      (contDiff_fieldInner he hz hv).continuous.integrableOn_Icc
      (contDiff_fieldInner he hw hv).continuous.integrableOn_Icc]
    exact integral_congr_ae (ae_of_all _ fun t => fieldInner_add_left he
      (isSmoothField_slice hz t) (isSmoothField_slice hw t) (isSmoothField_slice hv t))
  rw [h]
  exact add_le_add (le_csSup (bddAbove_pathPairing he hz k) ⟨v, hv, hs, hn, rfl⟩)
    (le_csSup (bddAbove_pathPairing he hw k) ⟨v, hv, hs, hn, rfl⟩)

variable {he}

/-- The covariant norms of smooth paths obey the triangle inequality up to a factor. -/
theorem covariantNormSq_add_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {c : ℝ → Y → ℝ} (hc : Continuous fun p : ℝ × Y => c p.1 p.2) {a : ℝ → Y → Fin 3 → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => a p.1 p.2)
    {w w' : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) (hw' : IsSmoothFamily w') :
    covariantNormSq he u c a (w + w') ≤
      2 * (covariantNormSq he u c a w + covariantNormSq he u c a w') := by
  have hD : ∀ {w : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily w →
      Continuous fun p : ℝ × Y => covariantSq he u c a w p.1 p.2 := fun hw =>
    continuous_covariantSq hn hc ha hw
  have hi : ∀ {w : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily w → ∀ t,
      Integrable (fun y => covariantSq he u c a w t y) (frameVolume e) := fun hw t => by
    have := (hD hw).comp (Continuous.prodMk_right t)
    exact integrable_frameVolume he this
  have hI : ∀ {w : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily w →
      IntegrableOn (fun t => ∫ y, covariantSq he u c a w t y ∂frameVolume e) (Icc 0 1) :=
    fun {w} hw => (continuous_integral_frameVolume he
      (G := fun p => covariantSq he u c a w p.1 p.2) (hD hw)).integrableOn_Icc
  have h : ∫ t in Icc (0 : ℝ) 1, ∫ y, covariantSq he u c a (w + w') t y ∂frameVolume e ≤
      ∫ t in Icc (0 : ℝ) 1, 2 * ((∫ y, covariantSq he u c a w t y ∂frameVolume e) +
        ∫ y, covariantSq he u c a w' t y ∂frameVolume e) :=
    setIntegral_mono_on (hI (isSmoothFamily_add hw hw'))
      ((Integrable.fun_add (hI hw) (hI hw')).const_mul 2) measurableSet_Icc fun t _ => by
        rw [← integral_add (hi hw t) (hi hw' t), ← integral_const_mul]
        exact integral_mono (hi (isSmoothFamily_add hw hw') t)
          (((hi hw t).fun_add (hi hw' t)).const_mul 2) (covariantSq_add_le hw hw' t)
  rwa [integral_const_mul, integral_add (hI hw) (hI hw')] at h

/-- **Sums of tame perturbations are tame.** -/
theorem isTame_add [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hq : IsTame he u q) (hq' : IsTame he u q') : IsTame he u (q + q') where
  exists_gradient := by
    obtain ⟨f, hf, hfd⟩ := hq.exists_gradient
    obtain ⟨f', hf', hfd'⟩ := hq'.exists_gradient
    refine ⟨f + f', fun g hg x hx => congrArg₂ (· + ·) (hf g hg x hx) (hf' g hg x hx),
      fun x h hx hh => ?_⟩
    rw [show (q + q') x = q x + q' x from rfl, fieldInner_add_left he
      (isSmoothField_apply hq.smooth hx) (isSmoothField_apply hq'.smooth hx) hh]
    exact (hfd x h hx hh).add (hfd' x h hx hh)
  smooth n z hz := isSmoothFamily_add (hq.smooth n z hz) (hq'.smooth n z hz)
  smooth_sobolev k hk m := extendsContinuously_add (pathNormNat_add_le he k) hq.smooth hq'.smooth
    (hq.smooth_sobolev k hk m) (hq'.smooth_sobolev k hk m)
  continuous_sobolev j hj := extendsContinuously_add (pathNormNat_add_le he j) hq.smooth hq'.smooth
    (hq.continuous_sobolev j hj) (hq'.continuous_sobolev j hj)
  derivative_sobolev k hk j hj m := extendsContinuously_add (pathNormNat_add_le he j) hq.smooth
    hq'.smooth (hq.derivative_sobolev k hk j hj m) (hq'.derivative_sobolev k hk j hj m)
  derivative_sobolev_dual k hk j hj m := extendsContinuously_add (dualPathNorm_add_le he j)
    hq.smooth hq'.smooth (hq.derivative_sobolev_dual k hk j hj m)
      (hq'.derivative_sobolev_dual k hk j hj m)
  linear_bound := by
    obtain ⟨C, hC⟩ := hq.linear_bound
    obtain ⟨C', hC'⟩ := hq'.linear_bound
    refine ⟨C + C', fun x hx => ?_⟩
    rw [add_mul]
    exact (fieldNorm_add_le he 0 (isSmoothField_apply hq.smooth hx)
      (isSmoothField_apply hq'.smooth hx)).trans (add_le_add (hC x hx) (hC' x hx))
  covariant_bound c₀ a₀ hc₀ ha₀ := by
    obtain ⟨μ, hμ⟩ := hq.covariant_bound c₀ a₀ hc₀ ha₀
    obtain ⟨μ', hμ'⟩ := hq'.covariant_bound c₀ a₀ hc₀ ha₀
    refine ⟨fun r => √2 * (μ r + μ' r), fun c z hc hz => ?_⟩
    have h := covariantNormSq_add_le (a := fun t => (z t).1) (contMDiff_direction he u hu hu0)
      hc.continuous hz.1 (IsSmoothMap.isSmoothFamily_apply hq.smooth hz)
      (IsSmoothMap.isSmoothFamily_apply hq'.smooth hz)
    refine (Real.sqrt_le_sqrt h).trans ?_
    rw [Real.sqrt_mul zero_le_two]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add (hμ c z hc hz) (hμ' c z hc hz)))
      (Real.sqrt_nonneg 2)
    have h0 : ∀ w : ℝ → MonopoleFloer.Field Y, 0 ≤ covariantNormSq he u c (fun t => (z t).1) w :=
      fun w => integral_nonneg fun t => integral_nonneg fun y => by positivity
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (h0 _), Real.sq_sqrt (h0 _), add_right_comm]
    exact le_add_of_nonneg_right (by positivity)
  continuous_slice x hx hc := by
    have h := (hq.continuous_slice x hx hc).add (hq'.continuous_slice x hx hc)
    rw [add_zero] at h
    refine squeeze_zero (fun p => Real.sqrt_nonneg _) (fun p => ?_) h
    rw [show (q + q') (x p.1) - (q + q') (x p.2) = (q (x p.1) - q (x p.2)) +
      (q' (x p.1) - q' (x p.2)) from add_sub_add_comm _ _ _ _]
    exact fieldNorm_add_le he 0 (isSmoothField_sub (isSmoothField_apply hq.smooth (hx _))
      (isSmoothField_apply hq.smooth (hx _))) (isSmoothField_sub
        (isSmoothField_apply hq'.smooth (hx _)) (isSmoothField_apply hq'.smooth (hx _)))
  derivative_slice x hx := by
    obtain ⟨C, hC⟩ := hq.derivative_slice x hx
    obtain ⟨C', hC'⟩ := hq'.derivative_slice x hx
    refine ⟨C + C', fun h hh => ?_⟩
    rw [add_mul, fieldDerivative_add hq.smooth hq'.smooth hx hh]
    exact (fieldNorm_add_le he 0 (isSmoothField_fieldDerivative hq.smooth hx hh)
      (isSmoothField_fieldDerivative hq'.smooth hx hh)).trans (add_le_add (hC h hh) (hC' h hh))
  derivative_slice_continuous x hx hc ε hε := by
    filter_upwards [hq.derivative_slice_continuous x hx hc (ε / 2) (half_pos hε),
      hq'.derivative_slice_continuous x hx hc (ε / 2) (half_pos hε)] with p hp hp' h hh
    rw [fieldDerivative_add hq.smooth hq'.smooth (hx _) hh,
      fieldDerivative_add hq.smooth hq'.smooth (hx _) hh, add_sub_add_comm]
    exact (fieldNorm_add_le he 0
      (isSmoothField_sub (isSmoothField_fieldDerivative hq.smooth (hx _) hh)
        (isSmoothField_fieldDerivative hq.smooth (hx _) hh))
      (isSmoothField_sub (isSmoothField_fieldDerivative hq'.smooth (hx _) hh)
        (isSmoothField_fieldDerivative hq'.smooth (hx _) hh))).trans
          ((add_le_add (hp h hh) (hp' h hh)).trans_eq (by ring))

end FurtherProofs.MonopoleKnot

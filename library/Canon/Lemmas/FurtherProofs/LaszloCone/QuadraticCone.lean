/-
Cones of zeros of quadratic maps.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ConeLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Cones of regular zeros

Near a zero at which its derivative is surjective, the zeros of a smooth map are linked by short
smooth curves of zeros.  So the regular zeros of the moment map of a linear symplectic action form a
smooth cone when they form a connected set.

## Main results

* `LaszloCone.eventually_isLinked`: short smooth curves of zeros.
* `LaszloCone.smoothCone_moment`: the cone of a moment map.
-/

open Set Filter Topology FurtherTheory.Faithful
open scoped ContDiff

noncomputable section

namespace LaszloCone

variable {W F : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a zero at which the derivative is surjective, the zeros of a smooth map are linked by short
smooth curves of zeros. -/
theorem eventually_isLinked {q : W → F} (hq : ContDiff ℝ ∞ q) {y : W} (hy : q y = 0)
    (hs : Function.Surjective (fderiv ℝ q y)) {O : Set W} (hO : O ∈ 𝓝 y) :
    ∀ᶠ z in 𝓝 y, q z = 0 → Tip.IsLinked (q ⁻¹' {0} ∩ O) y z := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨P, hP⟩ := (fderiv ℝ q y).ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hP' : ∀ w : (fderiv ℝ q y).ker, P w = w := LinearMap.congr_fun hP
  have hk : ∀ w : (fderiv ℝ q y).ker, fderiv ℝ q y w = 0 := fun w => w.2
  let T : W →ₗ[ℝ] F × (fderiv ℝ q y).ker := (fderiv ℝ q y).toLinearMap.prod P
  have hT : Function.Bijective T := by
    refine ⟨(injective_iff_map_eq_zero T).2 fun w hw => ?_, fun b => ?_⟩
    · have h1 := hP' ⟨w, (Prod.ext_iff.1 hw).1⟩
      rw [show P w = 0 from (Prod.ext_iff.1 hw).2] at h1
      exact (congrArg Subtype.val h1).symm
    · obtain ⟨w, hw⟩ := hs b.1
      refine ⟨w - (P w).1 + b.2.1, Prod.ext ?_ ?_⟩
      · show fderiv ℝ q y (w - (P w).1 + b.2.1) = b.1
        rw [map_add, map_sub, hw, hk, hk, sub_zero, add_zero]
      · show P (w - (P w).1 + b.2.1) = b.2
        rw [map_add, map_sub, hP', hP', sub_self, zero_add]
  have : FiniteDimensional ℝ (F × (fderiv ℝ q y).ker) :=
    Module.Finite.of_surjective T hT.2
  let e : W ≃L[ℝ] F × (fderiv ℝ q y).ker := (LinearEquiv.ofBijective T hT).toContinuousLinearEquiv
  let Φ : W → F × (fderiv ℝ q y).ker := fun w => (q w, LinearMap.toContinuousLinearMap P w)
  have hΦ : ContDiff ℝ ∞ Φ := hq.prodMk (LinearMap.toContinuousLinearMap P).contDiff
  have he : HasFDerivAt Φ (e : W →L[ℝ] F × (fderiv ℝ q y).ker) y :=
    (((hq.differentiable (by simp)) y).hasFDerivAt.prodMk
      (LinearMap.toContinuousLinearMap P).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
  let R := hΦ.contDiffAt.toOpenPartialHomeomorph Φ he (by simp)
  have hRs : y ∈ R.source := hΦ.contDiffAt.mem_toOpenPartialHomeomorph_source he (by simp)
  have hR : ∀ w, R w = Φ w := fun _ => rfl
  have h1 : ∀ᶠ w in 𝓝 y, w ∈ O ∧
      fderiv ℝ Φ w ∈ range ((↑) : (W ≃L[ℝ] F × (fderiv ℝ q y).ker) → W →L[ℝ] _) :=
    (show ∀ᶠ w in 𝓝 y, w ∈ O from hO).and
      ((hΦ.continuous_fderiv (by simp)).continuousAt (ContinuousLinearEquiv.isOpen.mem_nhds
        ⟨e, he.fderiv.symm⟩))
  have h2 : ∀ᶠ b in 𝓝 (Φ y), b ∈ R.target ∧ R.symm b ∈ O ∧ fderiv ℝ Φ (R.symm b) ∈
      range ((↑) : (W ≃L[ℝ] F × (fderiv ℝ q y).ker) → W →L[ℝ] _) :=
    (R.open_target.eventually_mem (R.map_source hRs)).and
      ((R.symm.continuousAt (R.map_source hRs)).eventually (by rwa [R.left_inv hRs]))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h2
  filter_upwards [R.open_source.eventually_mem hRs,
    hΦ.continuous.continuousAt.eventually (Metric.ball_mem_nhds (Φ y) hε)] with z hz hzε hqz
  have h3 : ∀ t : ℝ, Φ y + Real.smoothTransition t • (Φ z - Φ y) ∈ Metric.ball (Φ y) ε := fun t =>
    (convex_ball (Φ y) ε).add_smul_sub_mem (Metric.mem_ball_self hε) hzε
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  refine ⟨fun t => R.symm (Φ y + Real.smoothTransition t • (Φ z - Φ y)), ?_, ?_, ?_,
    fun t _ => ⟨?_, (hball _ (h3 t)).2.1⟩⟩
  · refine contDiff_iff_contDiffAt.2 fun t => ?_
    obtain ⟨hb, -, e', he'⟩ := hball _ (h3 t)
    have h4 : ContDiffAt ℝ ∞ R.symm (Φ y + Real.smoothTransition t • (Φ z - Φ y)) :=
      R.contDiffAt_symm hb (he'.symm ▸ (hΦ.differentiable (by simp) _).hasFDerivAt) hΦ.contDiffAt
    exact h4.comp t (contDiffAt_const.add
      (Real.smoothTransition.contDiff.contDiffAt.smul contDiffAt_const))
  · simp only [Real.smoothTransition.zero, zero_smul, add_zero]
    exact R.left_inv hRs
  · simp only [Real.smoothTransition.one, one_smul, add_sub_cancel]
    exact R.left_inv hz
  · have h4 := congrArg Prod.fst (R.right_inv (hball _ (h3 t)).1)
    refine h4.trans ?_
    simp [Φ, hy, hqz]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- **The cone of a moment map.**  Let the fields of a linear family be skew for a nondegenerate
two-form of a vector space.  The points at which all moments vanish, and no field but zero does,
form a smooth cone when they form a connected set. -/
theorem smoothCone_moment {Ω : W →L[ℝ] W →L[ℝ] ℝ} {B : H →L[ℝ] W →L[ℝ] W}
    (halt : ∀ u v, Ω u v = -Ω v u) (hnd : ∀ u, Ω u = 0 → u = 0)
    (hB : ∀ X u v, Ω (B X u) v = -Ω u (B X v))
    (hK : IsPreconnected {w | ∀ X, Ω (B X w) w = 0 ∧ (B X w = 0 → X = 0)}) :
    Tip.SmoothCone {w | ∀ X, Ω (B X w) w = 0 ∧ (B X w = 0 → X = 0)} where
  smul_mem s hs y hy X := by
    simp only [map_smul, smul_apply, (hy X).1, smul_zero, smul_eq_zero, hs.ne',
      false_or, true_and]
    exact (hy X).2
  isPreconnected := hK
  eventually_isLinked y hy O hO := by
    let q : W → H →L[ℝ] ℝ := fun w => (Ω.flip w).comp (B.flip w)
    have hq : ContDiff ℝ ∞ q := Ω.flip.contDiff.clm_comp B.flip.contDiff
    have hinj : ∀ {w}, Function.Injective (B.flip w) ↔ ∀ X, B X w = 0 → X = 0 :=
      injective_iff_map_eq_zero _
    have h1 : ∀ᶠ w in 𝓝 y, Function.Injective (B.flip w) :=
      (B.flip.continuous.tendsto y).eventually
        (ContinuousLinearMap.isOpen_injective.mem_nhds (hinj.2 fun X => (hy X).2))
    have hs : Function.Surjective (fderiv ℝ q y) := fun φ => by
      let T : H →ₗ[ℝ] Module.Dual ℝ W :=
        { toFun := fun X => (Ω (B X y)).toLinearMap
          map_add' := fun X Y => by ext; simp
          map_smul' := fun c X => by ext; simp }
      obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun X hX =>
        (hy X).2 (hnd _ (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hX v)))
      refine ⟨(2 : ℝ)⁻¹ • (Module.evalEquiv ℝ W).symm (φ.toLinearMap ∘ₗ L),
        ContinuousLinearMap.ext fun X => ?_⟩
      have h2 : T X ((Module.evalEquiv ℝ W).symm (φ.toLinearMap ∘ₗ L)) = φ X :=
        (Module.apply_evalEquiv_symm_apply ..).trans (congrArg φ (LinearMap.congr_fun hL X))
      have h3 := (Ω.flip.hasFDerivAt (x := y)).clm_comp (B.flip.hasFDerivAt (x := y))
      have h4 : fderiv ℝ q y = _ := h3.fderiv
      have h5 : ∀ v, fderiv ℝ q y v X = 2 * Ω (B X y) v := fun v => by
        rw [h4]
        show Ω (B X v) y + Ω (B X y) v = _
        rw [hB, halt v, neg_neg, two_mul]
      rw [h5, map_smul, smul_eq_mul, mul_inv_cancel_left₀ two_ne_zero]
      exact h2
    filter_upwards [(eventually_isLinked hq (ContinuousLinearMap.ext fun X => (hy X).1) hs
      (inter_mem hO h1)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzK
    obtain ⟨p, hp, h0, h2, hpO⟩ := hz (ContinuousLinearMap.ext fun X => (hzK X).1)
    exact ⟨p, hp, h0, h2, fun t ht => ⟨fun X =>
      ⟨DFunLike.congr_fun (hpO t ht).1 X, hinj.1 (hpO t ht).2.2 X⟩, (hpO t ht).2.1⟩⟩

end LaszloCone

end

/-
The pieces of a presentation and the frontier between the ball and the handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.ClosingInequalities
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The pieces of a presentation

The manifold is covered by the copy of the hollow ball, the handles and the closing set.  The
interior of the closing set misses the first two, and at an attaching point the ball is left
exactly by the vectors along which the first radius of the handle falls.

## Main definitions

* `HandleCalculus.Presentation.Data.coreFun`: the squared first radius of a handle, read in the
  manifold.

## Main results

* `HandleCalculus.Presentation.Data.mem_ball_or_handle_or_C`;
* `HandleCalculus.Presentation.Data.attach_rate_pos_iff`.
-/

noncomputable section

open Set Metric Filter Function Canon
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Kirby (secondCoord hollowBall)
open HandleCalculus.HollowModel (hollowFun mem_hollowBall_iff openHollow fderiv_hollowFun_none)

namespace HandleCalculus.Presentation

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {m k : ℕ}
  {t : Fin m → Circle × closedBall (0 : ℂ) 1 → S3} {c : Fin k → ℂ} {ε : ℝ}
  (D : Data M o t c ε)

/-- The open hollow ball is dense in the hollow ball. -/
theorem mem_closure_openHollow (hc : Kirby.IsDotConfiguration (range c) ε) (hinj : Injective c)
    {p : E4} (hp : p ∈ hollowBall (range c) ε) : p ∈ closure (openHollow c ε) := by
  obtain ⟨v, -, hv⟩ := HollowModel.exists_outField hc hinj
  have hev : ∀ᶠ s in 𝓝[<] (0 : ℝ), p + s • v p ∈ openHollow c ε := by
    simp only [openHollow, mem_ofPred_eq, eventually_all]
    intro a
    have hline : HasDerivAt (fun s : ℝ => p + s • v p) (v p) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v p)).const_add p
    have hd : HasDerivAt (fun s : ℝ => hollowFun c ε a (p + s • v p))
        (fderiv ℝ (hollowFun c ε a) p (v p)) 0 :=
      ((HollowModel.contDiff_hollowFun a).differentiable
        (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)
    rcases ((mem_hollowBall_iff hc.2.1).1 hp a).lt_or_eq with hlt | heq
    · exact ((hd.continuousAt.eventually_lt continuousAt_const (by simpa using hlt))).filter_mono
        nhdsWithin_le_nhds
    · have hsl := hd.tendsto_slope.eventually_const_lt (hv p hp a heq)
      filter_upwards [hsl.filter_mono (nhdsWithin_mono _ fun s (hs : s < 0) => hs.ne),
        self_mem_nhdsWithin] with s hs (hs0 : s < 0)
      rw [slope_def_field] at hs
      simp only [zero_smul, add_zero, heq, sub_zero] at hs
      exact neg_of_mul_pos_left (by rwa [div_eq_mul_inv] at hs) (inv_nonpos.2 hs0.le)
  have hc : Continuous fun s : ℝ => p + s • v p := by fun_prop
  have ht : Tendsto (fun s : ℝ => p + s • v p) (𝓝[<] 0) (𝓝 p) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using hc.tendsto 0
  exact mem_closure_of_tendsto ht hev

namespace Data

/-- The squared first radius of a handle less one, read in the manifold. -/
def coreFun (j : Fin m) (x : M) : ℝ := ‖(D.ηinv j x).1‖ ^ 2 - 1

theorem contMDiffOn_coreFun (j : Fin m) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) 1 (D.coreFun j) (D.η j '' D.handleNhds j) :=
  (((contDiff_fst (E := ℂ) (F := ℂ)).norm_sq ℝ).sub contDiff_const).contMDiff.comp_contMDiffOn
    (D.ηinv_spec j).contMDiffOn_inv

/-- The rate of the first radius of a handle, in its coordinates. -/
theorem differential_coreFun {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (v : E4) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) v =
      2 * ⟪q.1, (differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q) v).1⟫ := by
  have hd : HasFDerivAt (fun q : ℂ × ℂ => ‖q.1‖ ^ 2 - 1)
      ((2 • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    ((hasStrictFDerivAt_norm_sq q.1).hasFDerivAt.comp q hasFDerivAt_fst).sub_const 1
  show differential (𝓡 4) 𝓘(ℝ, ℝ) ((fun q : ℂ × ℂ => ‖q.1‖ ^ 2 - 1) ∘ D.ηinv j) _ v = _
  rw [(D.ηinv_spec j).differential_comp ((D.ηinv_spec j).subset hq) hd.differentiableAt,
    hd.fderiv]
  simp
  ring

/-- The rate of the second radius of a handle, in its coordinates. -/
theorem differential_sideFun {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (v : E4) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (D.sideFun j) (D.η j q) v =
      2 * ⟪q.2, (differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q) v).2⟫ := by
  have hd : HasFDerivAt (fun q : ℂ × ℂ => ‖q.2‖ ^ 2 - 1)
      ((2 • innerSL ℝ q.2).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    ((hasStrictFDerivAt_norm_sq q.2).hasFDerivAt.comp q hasFDerivAt_snd).sub_const 1
  show differential (𝓡 4) 𝓘(ℝ, ℝ) ((fun q : ℂ × ℂ => ‖q.2‖ ^ 2 - 1) ∘ D.ηinv j) _ v = _
  rw [(D.ηinv_spec j).differential_comp ((D.ηinv_spec j).subset hq) hd.differentiableAt,
    hd.fderiv]
  simp
  ring

/-- The rate of a defining function of the ball, in its coordinates. -/
theorem differential_ballFun {p : E4} (hp : p ∈ hollowBall (range c) ε) (a : Option (Fin k))
    (v : E4) : differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun a) (D.g p) v =
      fderiv ℝ (hollowFun c ε a) p (differential (𝓡 4) (𝓡 4) D.ginv (D.g p) v) :=
  D.ginv_spec.differential_comp (D.ginv_spec.subset hp)
    ((HollowModel.contDiff_hollowFun a).differentiable (by simp) p) v

include D in
/-- An attaching point is a point of the ball on the sphere and off the discs. -/
theorem attach_hollowFun (j : Fin m) (u : Circle × closedBall (0 : ℂ) 1) :
    hollowFun c ε none (t j u : E4) = 0 ∧ ∀ i, hollowFun c ε (some i) (t j u : E4) < 0 :=
  ⟨by simp [hollowFun, mem_sphere_zero_iff_norm.1 (t j u).2], fun i => sub_neg.2
    (pow_lt_pow_left₀ (D.offDiscs j u i) D.config.2.1.le two_ne_zero)⟩

/-- Over the first circle a handle is glued to the ball. -/
theorem handle_eq_ball {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (hn : ‖q.1‖ = 1) :
    D.η j q = D.g (t j (⟨q.1, mem_sphere_zero_iff_norm.2 hn⟩, ⟨q.2, hq.2⟩) : E4) :=
  ((D.copy.ball_eq_handle (D.copy.attach_mem j _) hq).2 ⟨hn, rfl⟩).symm

/-- Inside the first circle a handle misses the ball. -/
theorem handle_notMem_ball {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (hn : ‖q.1‖ < 1) :
    D.η j q ∉ D.g '' hollowBall (range c) ε := by
  rintro ⟨p, hp, he⟩
  obtain ⟨h1, -⟩ := (D.copy.ball_eq_handle hp hq).1 he
  exact hn.ne h1

/-- The manifold is covered by the three pieces. -/
theorem mem_ball_or_handle_or_C (x : M) :
    x ∈ D.g '' hollowBall (range c) ε ∨ (∃ j, x ∈ D.η j '' bidisc) ∨ x ∈ D.C := by
  rcases D.union.ge (mem_univ x) with h | h
  · rw [D.copy.range_eq] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (mem_iUnion.1 h))
  · exact Or.inr (Or.inr h)

/-- The interior of the closing set misses the ball. -/
theorem ball_notMem_interior {p : E4} (hp : p ∈ hollowBall (range c) ε) :
    D.g p ∉ interior D.C := fun h => by
  have hev := (D.ginv_spec.contMDiffAt p hp).continuousAt.eventually_mem
    (isOpen_interior.mem_nhds h)
  obtain ⟨q, hq, hq'⟩ := ((mem_closure_iff_frequently.1
    (mem_closure_openHollow D.config D.injective hp)).and_eventually hev).exists
  exact D.notMem_C hq (interior_subset hq')

/-- The interior of the closing set misses the handles. -/
theorem handle_notMem_interior {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) :
    D.η j q ∉ interior D.C := fun h => by
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), D.η j (q.1, s • q.2) ∈ interior D.C := by
    refine ContinuousAt.eventually_mem ?_ (isOpen_interior.mem_nhds (by simpa using h))
    refine ContinuousAt.comp (f := fun s : ℝ => (q.1, s • q.2)) ?_ (by fun_prop)
    simpa using ((D.ηinv_spec j).contMDiffAt q hq).continuousAt
  have hmem : ∀ s ∈ Ioo (0 : ℝ) 1, (q.1, s • q.2) ∈ bidisc ∧ ‖s • q.2‖ < 1 := fun s hs => by
    have hlt : ‖s • q.2‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      calc s * ‖q.2‖ ≤ s * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hq.2) hs.1.le
        _ < 1 := by linarith [hs.2]
    exact ⟨⟨hq.1, mem_closedBall_zero_iff.2 hlt.le⟩, hlt⟩
  obtain ⟨s, hs, hs'⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact (hmem s hs').2.ne ((D.handle_mem_C_iff (hmem s hs').1).1 (interior_subset hs))

/-- At an attaching point a vector leaves the ball exactly if the first radius of the handle
falls along it. -/
theorem attach_rate_pos_iff {j : Fin m} {q : ℂ × ℂ} (hq : q ∈ bidisc) (hn : ‖q.1‖ = 1) (v : E4) :
    0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.η j q) v ↔
      differential (𝓡 4) 𝓘(ℝ, ℝ) (D.coreFun j) (D.η j q) v < 0 := by
  set p : E4 := (t j (⟨q.1, mem_sphere_zero_iff_norm.2 hn⟩, ⟨q.2, hq.2⟩) : E4)
  have hpH : p ∈ hollowBall (range c) ε := D.copy.attach_mem j _
  have hqU := (D.ηinv_spec j).subset hq
  have hxp : D.η j q = D.g p := D.handle_eq_ball hq hn
  have hmd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.η j q) := by
    rw [hxp]
    exact ((HollowModel.contDiff_hollowFun none).differentiable (by simp) _).mdifferentiableAt.comp
      (D.g p) (D.ginv_spec.mdifferentiableAt_inv (D.ginv_spec.subset hpH))
  set L : ℂ × ℂ →L[ℝ] ℝ := fderiv ℝ (D.ballFun none ∘ D.η j) q with hLdef
  set P : ℂ × ℂ →L[ℝ] E4 := differential 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (D.η j) q
  have hP : Surjective P := ((D.ηinv_spec j).bijective_mfderiv q hqU).2
  have hPinv : ∀ w, differential (𝓡 4) 𝓘(ℝ, ℂ × ℂ) (D.ηinv j) (D.η j q) (P w) = w := fun w =>
    (D.ηinv_spec j).mfderiv_inv_apply hqU w
  have happly : ∀ w, differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.η j q) (P w) = L w :=
    fun w => (D.ηinv_spec j).differential_apply hqU hmd w
  have hL : HasFDerivAt (D.ballFun none ∘ D.η j) L q :=
    (mdifferentiableAt_iff_differentiableAt.1
      (hmd.comp q ((D.ηinv_spec j).mdifferentiableAt hqU))).hasFDerivAt
  have hzero : ∀ q' ∈ bidisc, ‖q'.1‖ = 1 → D.ballFun none (D.η j q') = 0 := fun q' hq' hn' => by
    rw [D.handle_eq_ball hq' hn', ballFun,
      D.ginv_spec.leftInvOn (D.ginv_spec.subset (D.copy.attach_mem j _))]
    exact (D.attach_hollowFun j _).1
  -- along the second factor the function vanishes
  have h2 : ∀ z : ℂ, L (0, z) = 0 := by
    have hd : HasFDerivWithinAt (fun b => D.ballFun none (D.η j (q.1, b)))
        (L.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) (closedBall 0 1) q.2 :=
      (HasFDerivAt.comp (g := D.ballFun none ∘ D.η j) q.2 hL
        (hasFDerivAt_prodMk_right q.1 q.2)).hasFDerivWithinAt
    have h0 : HasFDerivWithinAt (fun b => D.ballFun none (D.η j (q.1, b)))
        (0 : ℂ →L[ℝ] ℝ) (closedBall 0 1) q.2 :=
      (hasFDerivWithinAt_const (0 : ℝ) q.2 _).congr (fun b hb => hzero (q.1, b) ⟨hq.1, hb⟩ hn)
        (hzero q hq hn)
    have hU : UniqueDiffWithinAt ℝ (closedBall (0 : ℂ) 1) q.2 :=
      uniqueDiffWithinAt_convex (convex_closedBall 0 1)
        (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
        (subset_closure hq.2)
    exact fun z => DFunLike.congr_fun (hU.eq hd h0) z
  -- and along the circle
  have h1 : L (Complex.I * q.1, 0) = 0 := by
    have hc : HasDerivAt (fun s : ℝ => (Complex.exp (s * Complex.I) * q.1, q.2))
        (Complex.I * q.1, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp.mul_const q.1
    have hd := hL.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    have h0 : HasDerivAt ((D.ballFun none ∘ D.η j) ∘ fun s : ℝ =>
        (Complex.exp (s * Complex.I) * q.1, q.2)) 0 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun s => ?_)
      have hnorm : ‖Complex.exp ((s : ℂ) * Complex.I) * q.1‖ = 1 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hn]
      exact hzero _ ⟨mem_closedBall_zero_iff.2 hnorm.le, hq.2⟩ hnorm
    exact hd.unique h0
  -- and it grows into the handle
  set A : ℝ := L (q.1, 0) with hA
  have hAle : A ≤ 0 := by
    have hr : HasDerivAt (fun r : ℝ => (r • q.1, q.2)) (q.1, 0) 1 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const q.1
    have hd := hL.comp_hasDerivAt_of_eq (1 : ℝ) hr (by simp)
    refine le_of_tendsto (hd.tendsto_slope.mono_left 
      (nhdsWithin_mono _ (fun r (hr : r ∈ Iio (1 : ℝ)) => hr.ne)))
      ?_
    have hnear : ∀ᶠ r in 𝓝 (1 : ℝ), D.η j (r • q.1, q.2) ∈ D.g '' D.ballNhds ∧
        ∀ i, hollowFun c ε (some i) (D.ginv (D.η j (r • q.1, q.2))) < 0 := by
      have hc : Tendsto (fun r : ℝ => D.η j (r • q.1, q.2)) (𝓝 1) (𝓝 (D.g p)) := by
        have hh := ((D.ηinv_spec j).contMDiffAt q hq).continuousAt.tendsto.comp
          (show Tendsto (fun r : ℝ => (r • q.1, q.2)) (𝓝 1) (𝓝 q) by
            simpa using ((continuous_id.smul (continuous_const (y := q.1))).prodMk
              (continuous_const (y := q.2))).tendsto (1 : ℝ))
        rwa [hxp] at hh
      have hev : ∀ᶠ p' in 𝓝 p, p' ∈ D.ballNhds ∧ ∀ i, hollowFun c ε (some i) p' < 0 :=
        (D.ginv_spec.isOpen.eventually_mem (D.ginv_spec.subset hpH)).and (eventually_all.2
          fun i => (HollowModel.contDiff_hollowFun (c := c) (ε := ε)
            (some i)).continuous.continuousAt.eventually_lt continuousAt_const
            ((D.attach_hollowFun j _).2 i))
      filter_upwards [hc.eventually (D.eventually_ginv (D.ginv_spec.subset hpH) hev)] with r hr
      exact ⟨⟨D.ginv _, hr.1.1, hr.2⟩, hr.1.2⟩
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨⟨y, hy, hye⟩, hsome⟩ hr
    have hlt : ‖r • q.1‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hn, mul_one]
      exact hr.2
    have hpos : 0 < D.ballFun none (D.η j (r • q.1, q.2)) := by
      refine not_le.1 fun hle => D.handle_notMem_ball (j := j)
        (q := (r • q.1, q.2)) ⟨mem_closedBall_zero_iff.2 hlt.le, hq.2⟩ hlt
        ⟨D.ginv (D.η j (r • q.1, q.2)), (mem_hollowBall_iff D.config.2.1).2 fun a => ?_, ?_⟩
      · rcases a with _ | i
        exacts [hle, (hsome i).le]
      · rw [← hye, D.ginv_spec.leftInvOn hy]
    rw [slope_def_field]
    simp only [comp_apply, one_smul, hzero q hq hn, sub_zero]
    exact div_nonpos_of_nonneg_of_nonpos hpos.le (by linarith [hr.2])
  have hsplit : ∀ w, L w = ⟪q.1, w.1⟫ * A := fun w => by
    obtain ⟨a, b⟩ := w
    have ha : a = (⟪q.1, a⟫ : ℝ) • q.1 + (⟪Complex.I * q.1, a⟫ : ℝ) • (Complex.I * q.1) := by
      have hsq : q.1.re * q.1.re + q.1.im * q.1.im = 1 := by
        rw [← Complex.normSq_apply, ← Complex.sq_norm, hn, one_pow]
      refine Complex.ext ?_ ?_
      · simp [Complex.inner]; linear_combination (-a.re) * hsq
      · simp [Complex.inner]; linear_combination (-a.im) * hsq
    conv_lhs => rw [show ((a, b) : ℂ × ℂ) = (⟪q.1, a⟫ : ℝ) • (q.1, (0 : ℂ)) +
      (⟪Complex.I * q.1, a⟫ : ℝ) • (Complex.I * q.1, (0 : ℂ)) + (0, b) by
        exact Prod.ext (by simpa [-Complex.inner, -Complex.real_smul] using ha) (by simp)]
    simp only [map_add, map_smul, h1, h2, hA, smul_eq_mul, mul_zero, add_zero]
  have hAlt : A < 0 := by
    refine hAle.lt_of_ne fun h0 => ?_
    obtain ⟨w, hw⟩ := hP (differential (𝓡 4) (𝓡 4) D.g p p)
    have hz : differential (𝓡 4) 𝓘(ℝ, ℝ) (D.ballFun none) (D.η j q) (P w) = 0 := by
      rw [happly, hsplit, h0, mul_zero]
    rw [hw, hxp, D.differential_ballFun hpH, show differential (𝓡 4) (𝓡 4) D.ginv (D.g p)
      (differential (𝓡 4) (𝓡 4) D.g p p) = p from
      D.ginv_spec.mfderiv_inv_apply (D.ginv_spec.subset hpH) p, fderiv_hollowFun_none,
      real_inner_self_eq_norm_sq, show ‖p‖ = 1 from mem_sphere_zero_iff_norm.1 (t j _).2] at hz
    norm_num at hz
  obtain ⟨w, hw⟩ := hP v
  rw [← hw, happly, hsplit, D.differential_coreFun hq, hPinv]
  constructor
  · intro h; nlinarith
  · intro h; exact mul_pos_of_neg_of_neg (by linarith) hAlt

end Data

end HandleCalculus.Presentation

end

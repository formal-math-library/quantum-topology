/-
Closed curves in a part of a manifold over which a bundle is trivial.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.CurveDerivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopPeriod
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SmoothTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Loops in a trivial part of a bundle

Let a bundle of quaternion algebras be trivial over a part of a manifold.  Solid tori in this part
whose loops agree near the time zero are a system of loops: with the solutions of the equation of
transport the trivial gauge becomes parallel along the loops.  The holonomies of the system are
those of one-forms in the trivial gauge.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTrivialOver F V B`: over the set `V` the bundle
  is trivial, with the connection form `B`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTrivialOver.exists_loopSystem`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Manifold Filter Set Metric
open FurtherProofs.InstantonKnot.Official (conjugation hasDerivAt_comp_velocity)
open FarTopology.Excision.ParallelFrame (unit_mul_star)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T}

variable (F) in
/-- Over the set `V` the bundle is trivial, and `B` is the form of its connection. -/
def IsTrivialOver (V : Set N) (B : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∀ x ∈ V, ∃ k, x ∈ T.source k ∧ ∀ z ∈ T.source k, (∀ q, F.turn k z q = q) ∧
    ∀ i, F.potential k i z = B z i

namespace IsTrivialOver

variable {V : Set N} {B : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsTrivialOver V B)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : ℝ × Y → N}
  (hc : ContMDiff 𝓘(ℝ, ℝ × Y) I ∞ c) (hV : ∀ p, c p ∈ V)
include h hV

/-- The form of the connection along curves is imaginary. -/
private theorem re_value (p : ℝ × Y) :
    (T.value (B (c p)) (c p) (velocity I c p)).re = 0 := by
  obtain ⟨k, hk, h1⟩ := h _ (hV p)
  rw [T.value_apply]
  exact (map_sum PropertyP.realPart _ _).trans (Finset.sum_eq_zero fun i _ => by
    rw [map_smul, PropertyP.realPart_apply, ← (h1 _ hk).2 i, F.re_potential, smul_zero])

include hc

/-- The form of the connection along curves is smooth. -/
private theorem contDiff_value [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ fun p => T.value (B (c p)) (c p) (velocity I c p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  obtain ⟨k, hk, h1⟩ := h _ (hV p)
  have hk' := (T.isOpen_source k).mem_nhds hk
  refine (ContDiffAt.sum fun i (_ : i ∈ Finset.univ) => (contDiffAt_coeff_velocity hc hk i).smul
    (((F.contMDiffOn_potential k i).contMDiffAt hk').comp p (hc p)).contDiffAt)
      |>.congr_of_eventuallyEq ?_
  filter_upwards [hc.continuous.continuousAt.eventually hk'] with p hp
  refine ((h1 _ hp).1 _).symm.trans ((F.toMetricBundle.turn_value hp B _).trans
    (Finset.sum_congr rfl fun i _ => congrArg _
      ((F.toMetricBundle.forms_turn_apply k _ (B _) i).trans ?_)))
  exact Finset.sum_congr rfl fun j _ => congrArg _ (((h1 _ hp).1 _).trans ((h1 _ hp).2 j).symm)

/-- The trivial gauge, carried back along curves by solutions of the equation of transport. -/
private def loopGauge {u : ℝ × Y → ℍ[ℝ]} (hu : ContDiff ℝ ∞ u) (hn : ∀ p, ‖u p‖ = 1)
    (hd : ∀ p : ℝ × Y, HasDerivAt (fun t => u (t, p.2))
      (-(T.value (B (c p)) (c p) (velocity I c p) * u p)) p.1) : LoopGauge F c univ where
  turn p := conjugation (star (u p)) ((norm_star _).trans (hn p))
  turn_mul p v w := by
    have h1 := (unit_mul_star (hn p)).1
    show star (u p) * (v * w) * star (star (u p)) =
      star (u p) * v * star (star (u p)) * (star (u p) * w * star (star (u p)))
    simp only [star_star, mul_assoc]
    rw [← mul_assoc (u p), h1, one_mul]
  contDiffOn_turn k v := by
    rintro p ⟨-, hk⟩
    obtain ⟨l, hl, h1⟩ := h _ (hV p)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (F.turn k x).symm v) (c p) := by
      refine ((F.contMDiffOn_turn l k v).contMDiffAt (((T.isOpen_source l).inter
        (T.isOpen_source k)).mem_nhds ⟨hl, hk⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(T.isOpen_source l).mem_nhds hl] with x hx using ((h1 x hx).1 _).symm
    have h3 := PropertyP.conjugation.contDiff.contDiffAt.comp p hu.contDiffAt
    exact ((h3.mul (h2.comp p hc.contMDiffAt).contDiffAt).mul hu.contDiffAt).contDiffWithinAt.congr
      (fun w _ => congrArg (star (u w) * (F.turn k (c w)).symm v * ·) (star_star (u w)))
      (congrArg (star (u p) * (F.turn k (c p)).symm v * ·) (star_star (u p)))
  hasDerivAt_turn {f p} hf _ := by
    obtain ⟨l, hl, h1⟩ := h _ (hV p)
    have h2 : F.read l f =ᶠ[𝓝 (c p)] f := by
      filter_upwards [(T.isOpen_source l).mem_nhds hl] with x hx using (h1 x hx).1 _
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (c p) :=
      (MDifferentiableAt.congr_of_eventuallyEq ((MetricBundle.isSmoothAt_iff hl).1
        (hf.isSmoothAt _) |>.mdifferentiableAt (by simp)) h2.symm)
    have h4 (i : Fin n) : F.gradient f (c p) i = frameDeriv T.frame i f (c p) +
        ⁅B (c p) i, f (c p)⁆ := by
      have h := MetricBundle.turn_deriv hl (hf.isDiffAt (c p)) i
      rw [(h1 _ hl).1, F.form_apply, (h1 _ hl).2, h2.eq_of_nhds] at h
      exact h.trans (congrArg (· + _) (congrArg (fun L : TangentSpace I (c p) →L[ℝ] ℍ[ℝ] =>
        L (T.frame i (c p))) h2.mfderiv_eq))
    set v := velocity I c p
    set φ : ℍ[ℝ] := mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (c p) v with hφ
    set a := T.value (B (c p)) (c p) v with ha
    have h5 : φ = ∑ i, T.coeff i (c p) v • frameDeriv T.frame i f (c p) := by
      rw [hφ]
      conv_lhs => rw [← T.sum_coeff_smul (c p) v]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    have h6 : T.value (F.gradient f (c p)) (c p) v = φ + ⁅a, f (c p)⁆ := by
      rw [T.value_apply, h5, ha, T.value_apply, Ring.lie_def,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (congrArg _ (h4 i)).trans ?_
      rw [Ring.lie_def, smul_add, smul_sub, smul_mul_assoc, mul_smul_comm]
    have h7 := hasDerivAt_comp_velocity hc h3
    have h8 : star a = -a := Quaternion.star_eq_neg.2 (h.re_value hV p)
    have h9 : HasDerivAt (fun t => star (u (t, p.2))) (star (u p) * a) p.1 := by
      refine (PropertyP.conjugation.hasFDerivAt.comp_hasDerivAt p.1 (hd p)).congr_deriv ?_
      show star (-(a * u p)) = _
      rw [star_neg, star_mul, h8, mul_neg, neg_neg]
    refine (((h9.mul h7).mul (hd p)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t =>
      congrArg (star (u (t, p.2)) * f (c (t, p.2)) * ·) (star_star (u (t, p.2))))
    refine Eq.trans ?_ (congrArg₂ (fun x y => star (u p) * x * y) h6 (star_star (u p))).symm
    show (star (u p) * a * f (c p) + star (u p) * φ) * u p + star (u p) * f (c p) * -(a * u p) =
      star (u p) * (φ + (a * f (c p) - f (c p) * a)) * u p
    noncomm_ring

omit [IsManifold I ∞ N] h hV in
/-- The velocity of curves which begin at another time. -/
private theorem velocity_shift (s : ℝ) (p : ℝ × Y) :
    velocity I (fun p => c (p.1 + s, p.2)) p = velocity I c (p.1 + s, p.2) := by
  have h1 := ((hc (p.1 + s, p.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (f := fun p : ℝ × Y => (p.1 + s, p.2))
    ((hasFDerivAt_fst.add_const s).prodMk hasFDerivAt_snd).hasMFDerivAt
  exact DFunLike.congr_fun h1.mfderiv ((1 : ℝ), (0 : Y))

omit h hc hV

/-- The value of a one-form on the velocity depends only on the curves near the point. -/
private theorem value_congr (b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) {c' : ℝ × Y → N} {p : ℝ × Y}
    (h : c =ᶠ[𝓝 p] c') : T.value (b (c p)) (c p) (velocity I c p) =
      T.value (b (c' p)) (c' p) (velocity I c' p) := by
  have h1 {x x' : N} {v v' : E} (hx : x = x') (hv : v = v') :
      T.value (b x) x v = T.value (b x') x' v' := by
    subst hx hv
    rfl
  exact h1 h.eq_of_nhds (DFunLike.congr_fun h.mfderiv_eq ((1 : ℝ), (0 : Y)))

/-- **Solid tori over which the bundle is trivial** are a system of loops.  Its holonomies are the
transports in the trivial gauge. -/
theorem exists_loopSystem [FiniteDimensional ℝ E] (h : F.IsTrivialOver V B) {ι : Type}
    {c : ι → ℝ × Plane → N} (hc : ∀ j, ContMDiff 𝓘(ℝ, ℝ × Plane) I ∞ (c j)) (hV : ∀ j p, c j p ∈ V)
    (hi : ∀ j (p : ℝ × Plane), ‖p.2‖ ≤ 1 →
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × Plane) I (c j) p))
    (hp : ∀ j t y, c j (t + 2 * Real.pi, y) = c j (t, y)) {ε : ℝ} (hε : 0 < ε)
    (he : ∀ j k t y, |t| ≤ ε → ‖y‖ ≤ 1 → c j (t, y) = c k (t, y)) :
    ∃ S : LoopSystem F ι, S.core = ball 0 1 ∧ S.loop = c ∧
      ∀ (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) j y, ‖y‖ < 1 → PropertyP.IsImaginaryPath (fun t =>
        T.value (a (c j (t, y))) (c j (t, y)) (velocity I (c j) (t, y))) →
          S.holonomy a y j = PropertyP.transport (fun t => T.value ((B + a) (c j (t, y)))
            (c j (t, y)) (velocity I (c j) (t, y))) (2 * Real.pi) := by
  set α : ι → ℝ × Plane → ℍ[ℝ] := fun j p => T.value (B (c j p)) (c j p) (velocity I (c j) p)
  have hα (j) : ContDiff ℝ ∞ (α j) := h.contDiff_value (hc j) (hV j)
  have hα0 (j) (p) : (α j p).re = 0 := h.re_value (hV j) p
  set u : ι → ℝ × Plane → ℍ[ℝ] := fun j p => PropertyP.transport (fun s => α j (s, p.2)) p.1
  have hu (j) : ContDiff ℝ ∞ (u j) := PathSpace.contDiff_transport (hα j) (hα0 j)
  have hαi (j) (y) : PropertyP.IsImaginaryPath fun s => α j (s, y) :=
    ⟨(hα j).continuous.comp (Continuous.prodMk_left y), fun s => hα0 j _⟩
  have hn (j) (p) : ‖u j p‖ = 1 := (hαi j p.2).norm_transport p.1
  have hd (j) (p : ℝ × Plane) : HasDerivAt (fun t => u j (t, p.2)) (-(α j p * u j p)) p.1 :=
    PropertyP.hasDerivAt_transport (hαi j p.2).continuous p.1
  -- the transports after one period and near the base
  have hu2 (j t y) : u j (t + 2 * Real.pi, y) = u j (t, y) * u j (2 * Real.pi, y) := by
    have h1 (s : ℝ) : HasDerivAt (fun s => u j (s + 2 * Real.pi, y))
        (-(α j (s, y) * u j (s + 2 * Real.pi, y))) s := by
      rw [← show α j (s + 2 * Real.pi, y) = α j (s, y) from (congrArg (T.value _ _)
        (velocity_shift (hc j) (2 * Real.pi) (s, y)).symm).trans
          (value_congr B (.of_forall fun p => hp j p.1 p.2))]
      exact (hd j (s + 2 * Real.pi, y)).comp_add_const s (2 * Real.pi)
    have h2 := (hαi j y).eq_transport_mul h1 t
    rwa [zero_add] at h2
  have hub (j k t y) (ht : |t| ≤ ε / 2) (hy : ‖y‖ < 1) : u j (t, y) = u k (t, y) := by
    have h1 := (hαi k y).eq_transport_mul_of_mem (u := fun s => u j (s, y)) (convex_Icc _ _)
      (s := Icc (-(ε / 2)) (ε / 2)) ⟨by linarith, by linarith⟩ (fun s hs => by
        have h1 : α j (s, y) = α k (s, y) := value_congr B (by
          filter_upwards [(isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).mem_nhds
            ((abs_le.2 hs).trans_lt (half_lt_self hε)), (isOpen_lt (continuous_norm.comp
              continuous_snd) continuous_const).mem_nhds hy] with p hp hp'
          exact he j k p.1 p.2 (le_of_lt hp) (le_of_lt hp'))
        rw [← h1]
        exact hd j (s, y)) (abs_le.1 ht)
    rwa [show u j (0, y) = 1 from PropertyP.transport_zero (hαi j y).continuous, mul_one] at h1
  have hπ := Real.pi_pos
  let χ : ContDiffBump (0 : Plane) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ {y : Plane} (hy : ‖y‖ < 1) : χ y = 1 :=
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy.le)
  let ψ : ContDiffBump (0 : ℝ × Plane) := ⟨5 * Real.pi + 1, 5 * Real.pi + 2, by positivity,
    by linarith⟩
  have hψ {t : ℝ} {y : Plane} (ht : |t| ≤ 5 * Real.pi) (hy : ‖y‖ < 1) : ψ (t, y) = 1 :=
    ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (max_le
      (ht.trans (le_add_of_nonneg_right zero_le_one)) (by
        show ‖y‖ ≤ 5 * Real.pi + 1
        linarith)))
  let S : LoopSystem F ι :=
    { loop := c
      contMDiff_loop := hc
      injective_mfderiv := hi
      loop_add := hp
      domain := univ
      isOpen_domain := isOpen_univ
      gauge := fun j => h.loopGauge (hc j) (hV j) (hu j) (hn j) (hd j)
      core := ball 0 1
      norm_lt := mem_ball_zero_iff.1
      width := min (ε / 2) Real.pi
      width_pos := lt_min (half_pos hε) hπ
      width_le := min_le_right _ _
      bump := ψ
      contDiff_bump := ψ.contDiff
      hasCompactSupport_bump := ψ.hasCompactSupport
      tsupport_bump := subset_univ _
      bump_eq_one := fun {t y} ht hy => by
        have h1 := min_le_right (ε / 2) Real.pi
        exact hψ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (mem_ball_zero_iff.1 hy)
      monodromy := fun j y => χ y • u j (2 * Real.pi, y)
      contDiff_monodromy := fun j => χ.contDiff.smul
        ((hu j).comp (contDiff_const.prodMk contDiff_id))
      hasCompactSupport_monodromy := fun j => χ.hasCompactSupport.smul_right
      norm_monodromy := fun j y hy => by
        rw [hχ (mem_ball_zero_iff.1 hy), one_smul, hn]
      turn_add := fun j t y v ht hy => by
        show star (u j (t + 2 * Real.pi, y)) * v * star (star (u j (t + 2 * Real.pi, y))) =
          star (χ y • u j (2 * Real.pi, y)) * (star (u j (t, y)) * v * star (star (u j (t, y)))) *
            (χ y • u j (2 * Real.pi, y))
        rw [hχ (mem_ball_zero_iff.1 hy), one_smul, hu2, star_mul]
        simp only [star_star, star_mul, mul_assoc]
      loop_eq := fun j k t y ht hy => he j k t y
        ((abs_le.2 ht).trans ((min_le_left _ _).trans (half_le_self hε.le)))
        (mem_ball_zero_iff.1 hy).le
      turn_eq := fun j k t y ht hy => LinearIsometryEquiv.ext fun v => by
        show star (u j (t, y)) * v * star (star (u j (t, y))) =
          star (u k (t, y)) * v * star (star (u k (t, y)))
        rw [hub j k t y ((abs_le.2 ht).trans (min_le_left _ _)) (mem_ball_zero_iff.1 hy)] }
  refine ⟨S, rfl, rfl, fun a j y hy hβ => ?_⟩
  have h1 : (fun s => S.form j a (s, y)) = fun s => ψ (s, y) • PropertyP.dressed
      (fun s => α j (s, y)) (fun t => T.value (a (c j (t, y))) (c j (t, y))
        (velocity I (c j) (t, y))) s := funext fun s => by
    show ψ (s, y) • (star (u j (s, y)) * _ * star (star (u j (s, y)))) = _
    rw [star_star]
    rfl
  have hD := (hαi j y).dress hβ
  have h2 : Continuous fun s => S.form j a (s, y) := by
    rw [h1]
    exact (ψ.continuous.comp (Continuous.prodMk_left y)).smul hD.continuous
  have h3 := hD.eq_transport_mul_of_mem (u := PropertyP.transport fun s => S.form j a (s, y))
    (convex_Icc _ _) (left_mem_Icc.2 Real.two_pi_pos.le) (fun s hs => by
      have h3 := PropertyP.hasDerivAt_transport h2 s
      rwa [congrFun h1 s, hψ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩) hy, one_smul]
        at h3) (right_mem_Icc.2 Real.two_pi_pos.le)
  rw [PropertyP.transport_zero h2, mul_one] at h3
  have h4 : (fun t => T.value ((B + a) (c j (t, y))) (c j (t, y)) (velocity I (c j) (t, y))) =
      (fun s => α j (s, y)) + fun t => T.value (a (c j (t, y))) (c j (t, y))
        (velocity I (c j) (t, y)) := funext fun t => by
    simp only [α, Pi.add_apply, T.value_apply, PiLp.add_apply, smul_add, Finset.sum_add_distrib]
  rw [h4, (hαi j y).transport_add hβ, ← h3]
  show (χ y • u j (2 * Real.pi, y)) * _ = _
  rw [hχ hy, one_smul]

end IsTrivialOver

end FurtherProofs.InstantonKnot.QuaternionBundle

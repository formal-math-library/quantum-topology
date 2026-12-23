/-
Paths of pairs with limits near all points converge.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.OneEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Temporal

/-!
# Limits of paths

A path of pairs on a three-manifold is a field on the cylinder in temporal gauge.  If a sequence of
such fields has limits near all points, modulo gauge transformations of the cylinder, a subsequence
of the paths converges after gauge transformations of the three-manifold.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_tendsToPath_of_hasLocalLimit`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer SmoothConvergence

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- **Primitives in the time.** -/
private theorem exists_primitive {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {c : ℝ → Y → ℝ}
    (hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2) :
    ∃ ξ : ℝ × Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ ξ ∧ (∀ y, ξ (0, y) = 0) ∧
      ∀ t y, HasDerivAt (fun t => ξ (t, y)) (c t y) t := by
  refine ⟨_, contMDiff_fst.mul (contMDiff_integral_scaled hc), fun y => zero_mul _,
    fun t y => ?_⟩
  have h1 : Continuous fun s => c s y :=
    hc.continuous.comp (continuous_id.prodMk continuous_const)
  refine (intervalIntegral.integral_hasDerivAt_right (h1.intervalIntegrable 0 t)
    (h1.stronglyMeasurableAtFilter _ _) h1.continuousAt).congr_of_eventuallyEq
      (.of_forall fun t => ?_)
  simpa using intervalIntegral.smul_integral_comp_mul_left (f := fun s => c s y) (a := 0)
    (b := 1) (c := t)

/-- **Paths with limits near all points** converge after gauge transformations of the slice. -/
theorem SliceDatum.exists_tendsToPath_of_hasLocalLimit (D : SliceDatum)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x,
      D.spinc.HasLocalLimit (fun n => D.pathEquiv (0, z (φ n))) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ w, IsSmoothFamily w ∧ TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) w := by
  have he := InstantonFloer.isLocalFrameOn_cylinderFrame D.isLocalFrameOn
  have hs {c : ℝ → D.Slice → ℝ} {z : ℝ → MonopoleFloer.Field D.Slice} :=
    isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (c := c) (z := z)
  have hv (n : ℕ) : D.spinc.pairs.IsSmooth (D.pathEquiv (0, z n)) :=
    hs.2 (contMDiff_const.prodMk_space ((hz n).1.prodMk_space (hz n).2))
  obtain ⟨φ, g, a, hφ, hg, -⟩ := SpincBundle.exists_tendstoGauge
    (Φ := SpincBundle.Ends.toEnd D.cylinder) D.cylinder.isEndSystem hv h
  have hu (n : ℕ) : D.spinc.pairs.IsSmooth (gauge D.metric.cylinder (g n)
      (D.pathEquiv (0, z (φ n)))) :=
    SpincBundle.isSmooth_gauge (hv _) (hg.contMDiff n) (hg.norm_eq_one n)
  choose x hx using fun n => D.pathEquiv.surjective
    (gauge D.metric.cylinder (g n) (D.pathEquiv (0, z (φ n))))
  obtain ⟨x₀, rfl⟩ := D.pathEquiv.surjective a
  have hxs (n : ℕ) := hs.1 ((hx n).symm ▸ hu n)
  have hx₀ := hs.1 hg.isSmooth
  have hlim (p : ℝ × D.Slice) := (MetricBundle.convergesSmoothly_iff isOpen_univ
    (fun n x _ => (hu n).isSmoothAt x) fun x _ => hg.isSmooth.isSmoothAt x).1
      hg.convergesSmoothly p trivial
  -- the primitives of the time components
  choose ξ hξ hξ0 hξd using fun n => exists_primitive (contDiff_fst.comp_contMDiff (hxs n))
  obtain ⟨ξ₀, hξ₀, hξ₀0, hξ₀d⟩ := exists_primitive (contDiff_fst.comp_contMDiff hx₀)
  have hξlim (p : ℝ × D.Slice) : TendstoNearM (𝓘(ℝ, ℝ).prod (𝓡 3)) atTop ξ ξ₀ p := by
    set r := |p.1| + 1
    have hr : 0 < r := by positivity
    refine tendstoNearM_of_isSupClose he hξ hξ₀ (K := Icc (-r) r ×ˢ univ)
      (prod_mem_nhds (Icc_mem_nhds ?_ ?_) univ_mem) fun k => ?_
    · linarith [neg_abs_le p.1]
    · linarith [le_abs_self p.1]
    have h1 : IsSupClose (InstantonFloer.cylinderFrame D.frame) (Icc (-r) r ×ˢ univ) k atTop
        (fun n p => (x n).1 p.1 p.2) fun _ p => x₀.1 p.1 p.2 := by
      refine isSupClose_of_tendstoNearM he (isCompact_Icc.prod isCompact_univ) (fun p _ => ?_) k
      have h2 := hlim p
      simp only [← hx] at h2
      refine (((tendstoSmoothlyAt_toPath_iff D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero).1 h2).comp isOpen_univ ((2 : ℝ)⁻¹ • pairToTime).contDiff.contDiffOn
          trivial).congr univ_mem (.of_forall fun n q _ => ?_) fun q _ => ?_
      all_goals exact (inv_mul_cancel_left₀ two_ne_zero _).symm
    refine tendsto_zero_of_le_mul (C := ENNReal.ofReal (r - -r) + k) (by simp) h1
      (.of_forall fun n => ?_)
    refine (supSize_le_of_eq_zero D.isLocalFrameOn (s := 0) ⟨by linarith, hr.le⟩
      ((hξ n).sub hξ₀) (fun y => by simp [hξ0, hξ₀0]) k).trans_eq
        (congrArg (_ * supSize _ _ k ·) (funext fun p => ?_))
    exact (PropertyP.frameDeriv_cylinderFrame_zero (((hξ n).sub hξ₀).mdifferentiableAt
      (by simp))).trans ((hξd n p.1 p.2).sub (hξ₀d p.1 p.2)).deriv
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  let e (ξ : ℝ × D.Slice → ℝ) (p : ℝ × D.Slice) : ℂ := Complex.exp (ξ p * Complex.I)
  have hes {ξ : ℝ × D.Slice → ℝ} (hξ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ ξ) :
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (e ξ) := hexp.comp_contMDiff hξ
  have he1 (ξ : ℝ × D.Slice → ℝ) (p : ℝ × D.Slice) : ‖e ξ p‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  -- the transforms in temporal gauge
  have hy (n : ℕ) : gauge D.metric.cylinder (e (ξ n)) (D.pathEquiv (x n)) = D.pathEquiv (0,
      fun t => gaugeField D.isLocalFrameOn D.field (fun y => e (ξ n) (t, y)) ((x n).2 t)) := by
    refine (D.gauge_pathEquiv (hes (hξ n)) _ _).trans
      (congrArg D.pathEquiv (Prod.ext (funext fun t => funext fun y => ?_) rfl))
    have h2 : HasDerivAt (fun t => e (ξ n) (t, y))
        (e (ξ n) (t, y) * ((x n).1 t y * Complex.I)) t :=
      ((hξd n t y).ofReal_comp.mul_const _).cexp
    show (x n).1 t y - ((e (ξ n) (t, y))⁻¹ * deriv (fun t => e (ξ n) (t, y)) t).im = 0
    rw [h2.deriv, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    simp
  have hk (n : ℕ) := D.isGaugeEquivalent_pathEquiv_iff.1
    ((equivalence_isGaugeEquivalent _).trans ⟨g n, hg.contMDiff n, hg.norm_eq_one n, (hx n).symm⟩
      ⟨e (ξ n), hes (hξ n), he1 _, hy n⟩)
  choose k hk hkz using hk
  let z' (n : ℕ) (t : ℝ) := gaugeField D.isLocalFrameOn D.field (k n) (z (φ n) t)
  have hz' (n : ℕ) : IsSmoothFamily (z' n) :=
    isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero (hz (φ n))
      (G := fun _ => k n) ((hk n).1.comp contMDiff_snd) fun _ => (hk n).2
  have hlim' (p : ℝ × D.Slice) : D.spinc.pairs.TendstoSmoothlyAt atTop
      (fun n => D.pathEquiv (0, z' n)) (gauge D.metric.cylinder (e ξ₀) (D.pathEquiv x₀)) p := by
    have h1 := SpincBundle.tendstoSmoothlyAt_gauge
      ((hξlim p).comp isOpen_univ hexp.contDiffOn trivial) (Complex.exp_ne_zero _) (hlim p)
    refine (congrArg (fun u => D.spinc.pairs.TendstoSmoothlyAt atTop u _ p)
      (funext fun n => ?_)).mp h1
    rw [← hx n]
    exact (hy n).trans (congrArg (fun z => D.pathEquiv (0, z)) (funext fun t => (hkz n t).symm))
  obtain ⟨w, hw, hwl⟩ := D.neck.exists_tendsToPath (u := fun n => D.pathEquiv (0, z' n))
    (SpincBundle.isSmooth_gauge hg.isSmooth (hes hξ₀) (he1 ξ₀)) isOpen_univ one_pos
    (fun _ _ => subset_univ _) (fun t _ y => hlim' (t, y)) hz' (.of_forall fun n t _ => by
      have h1 := D.pathEquiv.symm_apply_apply (0, z' n)
      exact ⟨congrFun (congrArg Prod.fst h1) t, congrFun (congrArg Prod.snd h1.symm) t⟩)
  exact ⟨φ, hφ, k, hk, w, hw, fun a _ b _ => hwl (min a b) (max a b) (subset_univ _) a
    ⟨min_le_left a b, le_max_left a b⟩ b ⟨min_le_right a b, le_max_right a b⟩⟩

end FurtherProofs.MonopoleKnot

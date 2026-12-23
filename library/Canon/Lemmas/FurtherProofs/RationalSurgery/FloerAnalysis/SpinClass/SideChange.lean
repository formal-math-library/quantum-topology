/-
The change from the coordinates of one saddle to those of the saddle of another field.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerBand
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideSign

/-!
# The change between two saddles

Let two gradient-like fields have one handlebody and one level, and saddles with one lower circle.
Carrying a point near the one saddle to the level and from there back along the other field gives
its coordinates at the other saddle.  On the equator the change moves one way around, keeps to the
unstable plane, and its sides follow the orientations of the coordinates, since both fields cross
the level upwards.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.increasing_level`: each field crosses upwards for both.
* `FloerAnalysis.SpinClass.LowerFlow.levelVector_change`: the change keeps carried vectors.
* `FloerAnalysis.SpinClass.LowerFlow.exists_change`: the equator and its signs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}
  (F : LowerFlow w g) (F' : LowerFlow w' g)

/-- The other function is constant along the derivative of the exit map. -/
theorem mfderiv_other_exit (hl : F.level = F'.level) {p : M} (hp : p ∈ F.crossing)
    (V : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (F.exit p) (mfderiv (𝓡 3) (𝓡 3) F.exit p V) = 0 := by
  rw [← mfderiv_comp_apply p (F'.mdifferentiable_f _)
    ((F.contMDiffAt_exit hp).mdifferentiableAt (by simp))]
  have hev : F'.f ∘ F.exit =ᶠ[𝓝 p] fun _ => F'.c :=
    mem_of_superset (F.isOpen_crossing.mem_nhds hp) fun q hq =>
      (hl.le (F.exit_mem_level hq) : F.exit q ∈ F'.level)
  rw [hev.mfderiv_eq, mfderiv_const]
  rfl

/-- **Each field crosses upwards for the other function.** -/
theorem increasing_level (hb : F.below = F'.below) (hl : F.level = F'.level) {p : M}
    (hp : p ∈ F.level) : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f p (w p)) := by
  have hd := hasDerivAt_comp F'.mdifferentiable_f (F.integral p) 0
  have h0 : 0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (F.Θ 0 p) (w (F.Θ 0 p))) := by
    refine ge_of_tendsto (hd.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hlt : F.c < F.f (F.Θ t p) := by
      have := F.strictMono_flow (F.ne_zero_of_level hp) ht
      simp only [F.flow_zero] at this
      exact hp.symm.trans_lt this
    have hout : F.Θ t p ∉ F'.below := hb ▸ not_le.2 hlt
    have hp' : F'.f p = F'.c := hl.le hp
    simp only [comp_apply, zero_add, F.flow_zero, smul_eq_mul, hp']
    exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 (not_le.1 hout).le)
  have key : ∀ q, q = p → 0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q (w q)) →
      0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f p (w p)) := by
    rintro q rfl h
    exact h
  refine (key _ (F.flow_zero p) h0).lt_of_ne fun e => ?_
  have hc := F.mem_crossing_of_level hp
  -- every vector is a multiple of the field and a vector along the level
  have hkill : ∀ V : TangentSpace (𝓡 3) p,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f p V = 0 := fun V => by
    set D := mfderiv (𝓡 3) (𝓡 3) F.exit p
    have hcomp := mfderiv_comp_apply (f := F.exit) (g := F.exit) p
      ((F.contMDiffAt_exit (F.mem_crossing_of_level (F.exit_mem_level hc))).mdifferentiableAt
        (by simp)) ((F.contMDiffAt_exit hc).mdifferentiableAt (by simp)) V
    have hev : F.exit ∘ F.exit =ᶠ[𝓝 p] F.exit :=
      mem_of_superset (F.isOpen_crossing.mem_nhds hc) fun q hq =>
        F.exit_level (F.exit_mem_level hq)
    rw [hev.mfderiv_eq] at hcomp
    have key2 : ∀ q, q = p → ∀ W : TangentSpace (𝓡 3) q,
        mfderiv (𝓡 3) (𝓡 3) F.exit q W = (show R3 from D V) →
        (show R3 from W) = (show R3 from D V) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f q W = (0 : ℝ) →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f p V = 0 := by
      rintro q rfl W h1 h2 h3
      obtain ⟨r, hr⟩ := F.eq_smul_field_of_mfderiv_exit hc (V := V - W)
        ((map_sub D V W).trans (sub_eq_zero.2 h1.symm))
      rw [sub_eq_iff_eq_add] at hr
      rw [hr, map_add, map_smul, h3]
      refine (add_zero _).trans ?_
      exact (congrArg (r • ·) e.symm).trans (smul_zero r)
    exact key2 _ (F.exit_level hp) _ hcomp.symm rfl (F.mfderiv_other_exit F' hl hc V)
  exact (F'.increasing p (F'.ne_zero_of_level (hl.le hp))).ne' (hkill (w' p))

variable (i i' : Fin g) {R R' : ℝ} (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- The carried vector is the derivative in the axes. -/
theorem levelVector_eq {Y : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target) (hc : F.point i Y ∈ F.crossing)
    (V : ℝ × ℂ) : F.levelVector i L Y V =
      L (F.exitMap i (axes Y))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F.exitMap i (axes Y)) Y V) := by
  have h := ((F.contMDiffAt_exitMap i hY hc).mdifferentiableAt (by simp)).hasMFDerivAt.comp Y
    (f := fun Y : ℝ × ℂ => axes Y) (I := 𝓘(ℝ, ℝ × ℂ))
    (axes : (ℝ × ℂ) →L[ℝ] R3).hasFDerivAt.hasMFDerivAt
  exact (congrArg (fun A => L (F.exitMap i (axes Y)) (A V)) h.mfderiv).symm

/-- A carried vector is along the level for the other function. -/
theorem mfderiv_other_exitMap (hl : F.level = F'.level) {Y : ℝ × ℂ}
    (hY : axes Y ∈ (F.e i).target) (hc : F.point i Y ∈ F.crossing) (U : ℝ × ℂ) :
    (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (F.exitMap i (axes Y))
      (mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes Y) (axes U))) = 0 :=
  (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f (F.exitMap i (axes Y)))
    (mfderiv_comp_apply (f := (F.e i).symm) (g := F.exit) (axes Y)
      ((F.contMDiffAt_exit hc).mdifferentiableAt (by simp))
      ((F.linear i).mDifferentiable.mdifferentiableAt_symm hY) _)).trans
    (F.mfderiv_other_exit F' hl hc _)

/-- A multiple of the saddle field carries to nothing. -/
theorem levelVector_smul_saddleField {Y : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target)
    (hc : F.point i Y ∈ F.crossing) (r : ℝ) : F.levelVector i L Y (r • saddleField Y) = 0 := by
  have hd := (F.linear i).mDifferentiable.mdifferentiableAt_symm hY
  have e : mfderiv (𝓡 3) (𝓡 3) (F.e i).symm (axes Y) (axes (r • saddleField Y)) =
      r • w (F.point i Y) := by
    have h := F.reading_saddleField i (fun q => ((axes.symm : R3 →L[ℝ] ℝ × ℂ).toLinearMap.comp
      (show TangentSpace (𝓡 3) q →ₗ[ℝ] R3 from LinearMap.id))) hY
    rw [map_smul]
    refine ((mfderiv (𝓡 3) (𝓡 3) (F.e i).symm (axes Y)).map_smul r _).trans ?_
    exact congrArg (r • ·) (axes.symm.injective h)
  have h0 : mfderiv (𝓡 3) (𝓡 3) F.exit (F.point i Y) (r • w (F.point i Y)) = 0 :=
    ((mfderiv (𝓡 3) (𝓡 3) F.exit (F.point i Y)).map_smul r _).trans
      ((congrArg (r • ·) (F.mfderiv_exit_field hc)).trans (smul_zero r))
  have h1 := (mfderiv_comp_apply (f := (F.e i).symm) (g := F.exit) (axes Y)
    ((F.contMDiffAt_exit hc).mdifferentiableAt (by simp)) hd _).trans
    ((congrArg (mfderiv (𝓡 3) (𝓡 3) F.exit (F.point i Y)) e).trans h0)
  exact (congrArg (L _) h1).trans (map_zero _)

/-- The loop beside the saddle. -/
def sideLoop (R δ θ : ℝ) : ℝ × ℂ := (δ, (R : ℂ) * Complex.exp (θ * Complex.I))

/-- Its velocity. -/
def sideVel (R θ : ℝ) : ℝ × ℂ := (0, (R : ℂ) * Complex.exp (θ * Complex.I) * Complex.I)

/-- The velocity is the derivative. -/
theorem hasDerivAt_sideLoop (R δ θ : ℝ) : HasDerivAt (sideLoop R δ) (sideVel R θ) θ :=
  (hasDerivAt_const θ δ).prodMk
    (((((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_mul
    (R : ℂ)).congr_deriv (by simp [mul_assoc]))

/-- The loop is continuous in both parameters. -/
theorem continuous_sideLoop (R : ℝ) : Continuous fun q : ℝ × ℝ => sideLoop R q.1 q.2 := by
  unfold sideLoop
  fun_prop

/-- The velocity is continuous. -/
theorem continuous_sideVel (R : ℝ) : Continuous (sideVel R) := by
  unfold sideVel
  fun_prop

/-- Both are periodic. -/
theorem periodic_sideLoop (R δ : ℝ) :
    Periodic (fun θ => (sideLoop R δ θ, sideVel R θ)) (2 * π) := fun θ => by
  simp [sideLoop, sideVel, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

/-- The velocity turns to the positive side of the radius. -/
theorem cross_sideVel {R : ℝ} (hR : 0 < R) (δ θ : ℝ) :
    0 < (conj (sideLoop R δ θ).2 * (sideVel R θ).2).im := by
  simp [sideLoop, sideVel, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ, mul_pos hR hR]

omit [T2Space M] in
/-- The loop exits on the annulus. -/
theorem exitMap_sideLoop (R δ θ : ℝ) :
    F.exitMap i (axes (sideLoop R δ θ)) = F.annulus i R (δ, θ) := by
  simp only [exitMap, annulus, cyl, cylPoint_eq, sideLoop]

/-- The domain of the change. -/
def changeDom (T : ℝ) : Set (ℝ × ℂ) :=
  {Y | axes Y ∈ (F.e i).target ∧ F.point i Y ∈ F.crossing ∧
    F'.Θ (-T) (F.exitMap i (axes Y)) ∈ (F'.e i').source}

/-- The change to the coordinates of the other saddle. -/
def change (T : ℝ) (Y : ℝ × ℂ) : ℝ × ℂ :=
  axes.symm (F'.e i' (F'.Θ (-T) (F.exitMap i (axes Y))))

/-- The domain is open and the change smooth on it. -/
theorem change_spec (T : ℝ) : IsOpen (F.changeDom F' i i' T) ∧
    ContDiffOn ℝ ∞ (F.change F' i i' T) (F.changeDom F' i i' T) := by
  have hG : ∀ Y ∈ F.changeDom F' i i' T, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
      (fun Y : ℝ × ℂ => F'.Θ (-T) (F.exitMap i (axes Y))) Y := fun Y hY =>
    (F'.contMDiff_flow_at (-T)).contMDiffAt.comp Y ((F.contMDiffAt_exitMap i hY.1 hY.2.1).comp Y
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt)
  refine ⟨isOpen_iff_mem_nhds.2 fun Y hY => ?_, fun Y hY => ?_⟩
  · have ht : axes ⁻¹' ((F.e i).target ∩ (F.e i).symm ⁻¹' F.crossing) ∈ 𝓝 Y :=
      (((F.e i).isOpen_inter_preimage_symm F.isOpen_crossing).preimage axes.continuous).mem_nhds
        ⟨hY.1, hY.2.1⟩
    filter_upwards [ht, (hG Y hY).continuousAt.preimage_mem_nhds
      ((F'.e i').open_source.mem_nhds hY.2.2)] with Y' h1 h2
    exact ⟨h1.1, h1.2, h2⟩
  · refine (ContMDiffAt.contDiffAt ?_).contDiffWithinAt
    exact axes.symm.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt.comp Y
      (((contMDiffOn_of_mem_maximalAtlas (F'.linear i').1).contMDiffAt
        ((F'.e i').open_source.mem_nhds hY.2.2)).comp Y (hG Y hY))

/-- The changed point. -/
theorem point_change (hl : F.level = F'.level) {T : ℝ} {Y : ℝ × ℂ}
    (hY : Y ∈ F.changeDom F' i i' T) :
    axes (F.change F' i i' T Y) ∈ (F'.e i').target ∧
      F'.point i' (F.change F' i i' T Y) ∈ F'.crossing ∧
      F'.exitMap i' (axes (F.change F' i i' T Y)) = F.exitMap i (axes Y) := by
  have e1 : axes (F.change F' i i' T Y) = F'.e i' (F'.Θ (-T) (F.exitMap i (axes Y))) :=
    axes.apply_symm_apply _
  have e2 : F'.point i' (F.change F' i i' T Y) = F'.Θ (-T) (F.exitMap i (axes Y)) := by
    rw [point, e1, (F'.e i').left_inv hY.2.2]
  have hl' : F.exitMap i (axes Y) ∈ F'.level := hl.le (F.exit_mem_level hY.2.1)
  refine ⟨e1 ▸ (F'.e i').map_source hY.2.2,
    e2 ▸ F'.flow_mem_crossing (F'.mem_crossing_of_level hl') _, ?_⟩
  show F'.exit (F'.point i' (F.change F' i i' T Y)) = _
  rw [e2, F'.exit_flow (F'.mem_crossing_of_level hl'), F'.exit_level hl']

/-- **The change keeps carried vectors.** -/
theorem levelVector_change (hl : F.level = F'.level) {T : ℝ} {Y : ℝ × ℂ}
    (hY : Y ∈ F.changeDom F' i i' T) (U : ℝ × ℂ) :
    F'.levelVector i' L (F.change F' i i' T Y) (fderiv ℝ (F.change F' i i' T) Y U) =
      F.levelVector i L Y U := by
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  obtain ⟨h1, h3, h4⟩ := F.point_change F' i i' hl hY
  rw [F'.levelVector_eq i' L h1 h3, F.levelVector_eq i L hY.1 hY.2.1]
  have hG' : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun Y => F'.exitMap i' (axes Y))
      (F.change F' i i' T Y) :=
    ((F'.contMDiffAt_exitMap i' h1 h3).comp _
      axes.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hh := (hG'.hasMFDerivAt.comp Y
    ((hΨd.differentiableOn (by simp)).differentiableAt (hDo.mem_nhds hY)).hasFDerivAt.hasMFDerivAt)
  have hev : (fun Y => F'.exitMap i' (axes Y)) ∘ F.change F' i i' T =ᶠ[𝓝 Y]
      fun Y => F.exitMap i (axes Y) :=
    mem_of_superset (hDo.mem_nhds hY) fun Y' hY' => (F.point_change F' i i' hl hY').2.2
  have e := (congrArg (fun A => A U) (hh.congr_of_eventuallyEq hev.symm).mfderiv).symm
  have key : ∀ q q', q = q' → ∀ (u : TangentSpace (𝓡 3) q) (u' : TangentSpace (𝓡 3) q'),
      (show R3 from u) = (show R3 from u') → L q u = L q' u' := by
    rintro q _ rfl u _ rfl
    rfl
  exact key _ _ h4 _ _ e

variable (hb : F.below = F'.below) (hl : F.level = F'.level)
  (hci : F.circle i = F'.circle i') (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty)
  (hR : F.IsRadius i R) (hR' : F'.IsRadius i' R')

include hl hR'

/-- Changed points of one ray of the plane come from one exit. -/
theorem annulus_eq_of_ray {T θ θ' c : ℝ} (hm : sideLoop R 0 θ ∈ F.changeDom F' i i' T)
    (hm' : sideLoop R 0 θ' ∈ F.changeDom F' i i' T)
    (h1 : (F.change F' i i' T (sideLoop R 0 θ)).1 = 0)
    (h1' : (F.change F' i i' T (sideLoop R 0 θ')).1 = 0)
    (h2' : ‖(F.change F' i i' T (sideLoop R 0 θ')).2‖ ≤ R') (hc : 0 < c) (hc1 : c ≤ 1)
    (e : (F.change F' i i' T (sideLoop R 0 θ)).2 =
      c * (F.change F' i i' T (sideLoop R 0 θ')).2) :
    F.annulus i R (0, θ) = F.annulus i R (0, θ') := by
  obtain ⟨-, -, r1⟩ := F.point_change F' i i' hl hm
  obtain ⟨-, q1', r1'⟩ := F.point_change F' i i' hl hm'
  rw [← F.exitMap_sideLoop i, ← F.exitMap_sideLoop i, ← r1, ← r1']
  generalize F.change F' i i' T (sideLoop R 0 θ) = Y at h1 e ⊢
  generalize F.change F' i i' T (sideLoop R 0 θ') = Y' at h1' h2' e q1' ⊢
  have hb : axes Y' ∈ ball (0 : R3) (3 * R') :=
    (mem_target_of_small hR' (Y := Y') (by rw [h1', abs_zero]; linarith [hR'.1]) h2').1
  have hY : Y = c • Y' := Prod.ext (by simp [h1, h1']) (by rw [e, Prod.smul_snd, Complex.real_smul])
  have hflow : F'.Θ (Real.log c) (F'.point i' Y') = F'.point i' Y := by
    rw [point, flow_plane hR' hb (by simp [axes, h1']) (Real.log_nonpos hc.le hc1),
      Real.exp_log hc, ← map_smul, ← hY]
    rfl
  show F'.exit (F'.point i' Y) = F'.exit (F'.point i' Y')
  rw [← hflow, F'.exit_flow q1']

include hR

/-- On the equator the change meets each ray once, so it goes once around. -/
theorem winds_change {T : ℝ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hmem : ∀ θ, sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧
      (F.change F' i i' T (sideLoop R 0 θ)).1 = 0 ∧
      ‖(F.change F' i i' T (sideLoop R 0 θ)).2‖ < R' ∧
      0 < (ρ : ℝ) * (conj (F.change F' i i' T (sideLoop R 0 θ)).2 *
        (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 θ) (sideVel R θ)).2).im) :
    Winds (fun θ => (F.change F' i i' T (sideLoop R 0 θ)).2) ρ := by
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  set Ψ := F.change F' i i' T
  have hdz : ∀ θ, HasDerivAt (fun θ => Ψ (sideLoop R 0 θ))
      (fderiv ℝ Ψ (sideLoop R 0 θ) (sideVel R θ)) θ := fun θ =>
    ((hΨd.differentiableOn (by simp)).differentiableAt
      (hDo.mem_nhds (hmem θ).1)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sideLoop R 0 θ)
  have hexit : ∀ θ θ', ∀ c : ℝ, 0 < c → c ≤ 1 →
      (Ψ (sideLoop R 0 θ)).2 = c * (Ψ (sideLoop R 0 θ')).2 →
      F.annulus i R (0, θ) = F.annulus i R (0, θ') := fun θ θ' c hc hc1 e =>
    F.annulus_eq_of_ray F' i i' hl hR' (hmem θ).1 (hmem θ').1 (hmem θ).2.1 (hmem θ').2.1
      (hmem θ').2.2.1.le hc hc1 e
  clear_value Ψ
  refine winds_rounds (z := fun θ => (Ψ (sideLoop R 0 θ)).2)
    (U := fun θ => (fderiv ℝ Ψ (sideLoop R 0 θ) (sideVel R θ)).2)
    (fun θ => (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp_hasDerivAt θ (hdz θ))
    (fun θ => congrArg (fun q => (Ψ q.1).2) (periodic_sideLoop R 0 θ)) hρ
    (fun θ => (hmem θ).2.2.2) fun θ θ' c hc e => ?_
  have hee : F.annulus i R (0, θ) = F.annulus i R (0, θ') := by
    rcases le_total c 1 with h | h
    · exact hexit θ θ' c hc h e
    · refine (hexit θ' θ c⁻¹ (inv_pos.2 hc) (inv_le_one_of_one_le₀ h) ?_).symm
      have e' : (Ψ (sideLoop R 0 θ)).2 = c * (Ψ (sideLoop R 0 θ')).2 := e
      rw [e', Complex.ofReal_inv, ← mul_assoc,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hc.ne'), one_mul]
  have := equator_injective hR hee
  rw [cylPoint_eq, cylPoint_eq] at this
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR.1.ne')
    (congrArg Prod.snd (axes.injective this))

include hb

/-- The sides of the plane follow the orientations. -/
theorem orientation_change (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {o o' : ℤ}
    (ho : ∀ Y : ℝ × ℂ, |Y.1| ≤ R / 2 → ‖Y.2‖ ≤ R →
      0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap)
    (ho' : ∀ Y : ℝ × ℂ, |Y.1| ≤ R' / 2 → ‖Y.2‖ ≤ R' →
      0 < (o' : ℝ) * LinearMap.det (F'.reading i' L Y).toLinearMap)
    (ho1 : o' = 1 ∨ o' = -1) {T : ℝ} {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hmem : ∀ θ, sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧
      (F.change F' i i' T (sideLoop R 0 θ)).1 = 0 ∧
      ‖(F.change F' i i' T (sideLoop R 0 θ)).2‖ < R' ∧
      0 < (ρ : ℝ) * (conj (F.change F' i i' T (sideLoop R 0 θ)).2 *
        (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 θ) (sideVel R θ)).2).im) :
    0 < ((o * o' * ρ : ℤ) : ℝ) *
      (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 0) (1, 0)).1 := by
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  obtain ⟨hY₀, h1, hlt, hρ0⟩ := hmem 0
  have hu : (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 0) (sideVel R 0)).1 = 0 := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp_hasDerivAt (0 : ℝ)
      (((hΨd.differentiableOn (by simp)).differentiableAt
        (hDo.mem_nhds hY₀)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_sideLoop R 0 0))
    rw [show (Prod.fst ∘ F.change F' i i' T ∘ sideLoop R 0) = fun _ => (0 : ℝ) from
      funext fun θ => (hmem θ).2.1] at h
    exact h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  set Ψ := F.change F' i i' T
  set U₁ := fderiv ℝ Ψ (sideLoop R 0 0) (sideVel R 0) with hU₁
  obtain ⟨hty, hc', hx⟩ := F.point_change F' i i' hl hY₀
  obtain ⟨d, hd, htr⟩ := F.exists_triple_levelVector i L hLc hLi hY₀.1 hY₀.2.1
    (ho _ (by simp [sideLoop]; linarith [hR.1]) (by simp [sideLoop, abs_of_pos hR.1]))
  obtain ⟨d', hd', htr'⟩ := F'.exists_triple_levelVector i' L hLc hLi hty hc'
    (ho' _ (by rw [h1, abs_zero]; linarith [hR'.1]) hlt.le)
  set m := (fderiv ℝ Ψ (sideLoop R 0 0) (1, 0)).1 with hm
  have h3 := htr (1, 0) (sideVel R 0)
  have h3' := htr' (fderiv ℝ Ψ (sideLoop R 0 0) (1, 0)) U₁
  rw [F.levelVector_change F' i i' L hl hY₀, hU₁, F.levelVector_change F' i i' L hl hY₀, hx]
    at h3'
  set P := F.exitMap i (axes (sideLoop R 0 0))
  set A := F.levelVector i L (sideLoop R 0 0) (1, 0)
  set B := F.levelVector i L (sideLoop R 0 0) (sideVel R 0)
  have hN : triple (L P (w P)) A B = -(R ^ 2) * d := by
    rw [h3]
    simp [triple, saddleField, sideLoop, sideVel]
    ring
  set X := (conj (Ψ (sideLoop R 0 0)).2 * U₁.2).im with hX
  have hN' : triple (L P (w' P)) A B = -(m * X) * d' := by
    rw [h3']
    simp [triple, saddleField, Ψ, U₁, hX, hm,
      show (F.change F' i i' T (sideLoop R 0 0)).1 = 0 from h1,
      show (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 0) (sideVel R 0)).1 = 0 from hu]
    ring
  -- Cramer in the tangent space
  have hcram := triple_cramer (L P (w P)) A B (L P (w' P))
  have htan : triple (L P (w P)) A B • w' P = triple (L P (w' P)) A B • w P +
      (triple (L P (w P)) (L P (w' P)) B •
        (mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes (sideLoop R 0 0)) (axes (1, 0))) +
      triple (L P (w P)) A (L P (w' P)) •
        (mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes (sideLoop R 0 0)) (axes (sideVel R 0)))) :=
    hLi P (by
      rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul]
      exact hcram)
  have hap : triple (L P (w P)) A B * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w' P)) =
      triple (L P (w' P)) A B * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w P)) := by
    have h := congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P) htan
    simp only [map_smul, map_add] at h
    refine h.trans ?_
    show _ * _ + (_ * (show ℝ from _) + _ * (show ℝ from _)) = _
    rw [F.mfderiv_other_exitMap F' i hl hY₀.1 hY₀.2.1,
      F.mfderiv_other_exitMap F' i hl hY₀.1 hY₀.2.1, mul_zero, mul_zero, add_zero, add_zero]
  have hlev : P ∈ F.level := F.exit_mem_level hY₀.2.1
  have ha := F'.increasing P (F'.ne_zero_of_level (hl.le hlev))
  have hb' := F.increasing_level F' hb hl hlev
  rw [hN, hN'] at hap
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w' P)) = α at hap ha
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F'.f P (w P)) = β at hap hb'
  have hX' : 0 < (ρ : ℝ) * X := hρ0
  have hsq : ((o' : ℝ) * o' * (ρ * ρ)) = 1 := by
    rcases ho1 with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
  have hprod : ((o * o' * ρ : ℤ) : ℝ) * m * ((o' : ℝ) * d' * β) * ((ρ : ℝ) * X) =
      (o : ℝ) * d * α * R ^ 2 * ((o' : ℝ) * o' * (ρ * ρ)) := by
    push_cast
    linear_combination ((o : ℝ) * o' ^ 2 * ρ ^ 2) * hap
  rw [hsq, mul_one] at hprod
  have hpos : 0 < (o : ℝ) * d * α * R ^ 2 := mul_pos (mul_pos hd ha) (pow_pos hR.1 2)
  rw [← hprod] at hpos
  exact pos_of_mul_pos_left (pos_of_mul_pos_left hpos hX'.le) (mul_pos hd' hb').le

include hci hC hne

omit hb hl in
/-- A time back to the other saddle: the equator goes into the plane. -/
theorem exists_time_change : ∃ T : ℝ, ∀ θ,
    sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧ (F.change F' i i' T (sideLoop R 0 θ)).1 = 0 ∧
      (F.change F' i i' T (sideLoop R 0 θ)).2 ≠ 0 ∧
      ‖(F.change F' i i' T (sideLoop R 0 θ)).2‖ < R' := by
  have hC' : IsCompact (F'.circle i') := hci ▸ hC
  have hne' : (F'.circle i').Nonempty := hci ▸ hne
  have hcy' : Continuous fun θ : ℝ => F'.cyl i' R' (0, θ) := continuous_iff_continuousAt.2 fun θ =>
    (continuousAt_cyl hR' (p := (0, θ)) (by simp [hR'.1.le])).comp
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨T₀, hT₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).bddAbove_image
    (F'.continuousOn_time.comp hcy'.continuousOn fun θ _ => equator_mem_crossing hR' hC' hne' θ))
  refine ⟨T₀ + 1, fun θ => ?_⟩
  set T := T₀ + 1 with hT
  obtain ⟨b, hb0, hbR, hb⟩ : ∃ b : ℂ, b ≠ 0 ∧ ‖b‖ < R' ∧
      F'.Θ (-T) (F.annulus i R (0, θ)) = F'.point i' (0, b) := by
    obtain ⟨θ', hθ'⟩ := (mem_circle_iff hR' hC' hne').1
      (hci ▸ equator_exit_mem_circle hR (equator_mem_crossing hR hC hne θ) :
        F.annulus i R (0, θ) ∈ F'.circle i')
    obtain ⟨φ, hφ, eφ⟩ := (show Periodic (cylPoint R' 0) (2 * π) from
      cylPoint_add_two_pi R' 0).exists_mem_Ico₀ Real.two_pi_pos θ'
    set t := F'.time (F'.cyl i' R' (0, θ'))
    have ht : t ≤ T₀ := hT₀ ⟨φ, ⟨hφ.1, hφ.2.le⟩, by simp only [comp_apply, t, cyl, eφ]⟩
    have hb : cylPoint R' 0 θ' ∈ ball (0 : R3) (3 * R') :=
      mem_ball_zero_iff.2 (norm_cylPoint_lt hR' (by simp [hR'.1.le]) θ')
    refine ⟨(Real.exp (t - T) : ℂ) * ((R' : ℂ) * Complex.exp (θ' * Complex.I)),
      by simp [hR'.1.ne', Complex.exp_ne_zero], ?_, ?_⟩
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hR'.1.le, mul_one]
      exact mul_lt_of_lt_one_left hR'.1 (Real.exp_lt_one_iff.2 (by linarith))
    · rw [← hθ', annulus, exit, ← F'.flow_add, show -T + t = t - T by ring, cyl,
        flow_plane hR' hb (by simp [cylPoint]) (by linarith)]
      show _ = (F'.e i').symm (axes (0, _))
      congr 1
      rw [cylPoint_eq, ← map_smul, Prod.smul_mk, smul_zero, Complex.real_smul]
  have heq := F.exitMap_sideLoop i R 0 θ
  have hty : axes ((0 : ℝ), b) ∈ (F'.e i').target :=
    (mem_target_of_small hR' (Y := (0, b))
      (by rw [abs_zero]; linarith [hR'.1]) hbR.le).2.1
  have e : F.change F' i i' T (sideLoop R 0 θ) = (0, b) := by
    simp only [change, heq, hb, point, (F'.e i').right_inv hty, axes.symm_apply_apply]
  refine ⟨⟨?_, ?_, by rw [heq, hb]; exact (F'.e i').map_target hty⟩, ?_, ?_, ?_⟩
  · exact (mem_target_of_small hR (Y := sideLoop R 0 θ)
      (by simp [sideLoop]; linarith [hR.1])
      (by simp [sideLoop, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR.1])).2.1
  · simpa [point, cyl, cylPoint_eq, sideLoop] using equator_mem_crossing hR hC hne θ
  all_goals simp [e, hb0, hbR]

/-- **The equator and its signs.**  For some time the change carries the equator once around in
the plane to the side `ρ`, and the sides of the plane by `o o' ρ`. -/
theorem exists_change (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {o o' : ℤ}
    (ho : ∀ Y : ℝ × ℂ, |Y.1| ≤ R / 2 → ‖Y.2‖ ≤ R →
      0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap)
    (ho' : ∀ Y : ℝ × ℂ, |Y.1| ≤ R' / 2 → ‖Y.2‖ ≤ R' →
      0 < (o' : ℝ) * LinearMap.det (F'.reading i' L Y).toLinearMap)
    (ho1 : o' = 1 ∨ o' = -1) :
    ∃ (T : ℝ) (ρ : ℤ), (ρ = 1 ∨ ρ = -1) ∧
      (∀ θ, sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧
        (F.change F' i i' T (sideLoop R 0 θ)).1 = 0 ∧
        ‖(F.change F' i i' T (sideLoop R 0 θ)).2‖ < R' ∧
        0 < (ρ : ℝ) * (conj (F.change F' i i' T (sideLoop R 0 θ)).2 *
          (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 θ) (sideVel R θ)).2).im) ∧
      Winds (fun θ => (F.change F' i i' T (sideLoop R 0 θ)).2) ρ ∧
      0 < ((o * o' * ρ : ℤ) : ℝ) *
        (fderiv ℝ (F.change F' i i' T) (sideLoop R 0 0) (1, 0)).1 := by
  obtain ⟨T, hmem₀⟩ := F.exists_time_change F' i i' hci hC hne hR hR'
  obtain ⟨hDo, hΨd⟩ := F.change_spec F' i i' T
  set Ψ := F.change F' i i' T
  have hΨ' : ContinuousOn (fderiv ℝ Ψ) (F.changeDom F' i i' T) :=
    hΨd.continuousOn_fderiv_of_isOpen hDo (by simp)
  have hdz : ∀ θ, HasDerivAt (fun θ => Ψ (sideLoop R 0 θ))
      (fderiv ℝ Ψ (sideLoop R 0 θ) (sideVel R θ)) θ := fun θ =>
    ((hΨd.differentiableOn (by simp)).differentiableAt
      (hDo.mem_nhds (hmem₀ θ).1)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_sideLoop R 0 θ)
  set U₀ : ℝ → ℝ × ℂ := fun θ => fderiv ℝ Ψ (sideLoop R 0 θ) (sideVel R θ) with hU₀
  have hU₀1 : ∀ θ, (U₀ θ).1 = 0 := fun θ => by
    have h1 : HasDerivAt (fun θ => (Ψ (sideLoop R 0 θ)).1) (U₀ θ).1 θ :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)).comp_hasDerivAt θ (hdz θ)
    rw [show (fun θ => (Ψ (sideLoop R 0 θ)).1) = fun _ => (0 : ℝ) from
      funext fun θ => (hmem₀ θ).2.1] at h1
    exact h1.unique (hasDerivAt_const θ 0)
  have hcr₀ : ∀ θ, (conj (Ψ (sideLoop R 0 θ)).2 * (U₀ θ).2).im ≠ 0 := fun θ e => by
    obtain ⟨hm, h1, h2, -⟩ := hmem₀ θ
    set b := (Ψ (sideLoop R 0 θ)).2
    have hU : (U₀ θ).2 = ((conj b * (U₀ θ).2).re / Complex.normSq b : ℝ) * b := by
      have hb : (conj b * (U₀ θ).2) = ((conj b * (U₀ θ).2).re : ℂ) :=
        Complex.ext (by simp) (by simpa using e)
      rw [Complex.ofReal_div, ← hb, Complex.normSq_eq_conj_mul_self]
      have : conj b ≠ 0 := by simpa using h2
      field_simp
    refine F.mfderiv_exitMap_ne_zero i hm.1 hm.2.1
      (fun r => ne_smul_saddleField (cross_sideVel hR.1 0 θ).ne' r) (hLi _ ?_)
    rw [map_zero]
    show F.levelVector i L _ _ = 0
    rw [← F.levelVector_change F' i i' L hl hm]
    obtain ⟨hty, hc', -⟩ := F.point_change F' i i' hl hm
    convert F'.levelVector_smul_saddleField i' L hty hc'
      ((conj b * (U₀ θ).2).re / Complex.normSq b) using 2
    refine Prod.ext ?_ ?_
    · show (U₀ θ).1 = _ * -(Ψ (sideLoop R 0 θ)).1
      rw [hU₀1 θ, h1, neg_zero, mul_zero]
    · show (U₀ θ).2 = _ • b
      rw [Complex.real_smul]
      exact hU
  have hz : Continuous fun θ => Ψ (sideLoop R 0 θ) := continuous_iff_continuousAt.2 fun θ =>
    (hdz θ).continuousAt
  have hu : Continuous U₀ := (hΨ'.comp_continuous
    ((continuous_sideLoop R).comp (continuous_const.prodMk continuous_id))
    fun θ => (hmem₀ θ).1).clm_apply (continuous_sideVel R)
  have hcont₀ : Continuous fun θ => (conj (Ψ (sideLoop R 0 θ)).2 * (U₀ θ).2).im :=
    Complex.continuous_im.comp ((Complex.continuous_conj.comp (continuous_snd.comp hz)).mul
      (continuous_snd.comp hu))
  obtain ⟨ρ, hρ, hρ0⟩ : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧
      ∀ θ, 0 < (ρ : ℝ) * (conj (Ψ (sideLoop R 0 θ)).2 * (U₀ θ).2).im := by
    rcases lt_or_gt_of_ne (hcr₀ 0) with h | h
    · refine ⟨-1, Or.inr rfl, fun θ => ?_⟩
      by_contra hle
      push_cast at hle
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont₀ ⟨0, h.le⟩
        ⟨θ, (by linarith : (0 : ℝ) ≤ _)⟩
      exact hcr₀ t ht
    · refine ⟨1, Or.inl rfl, fun θ => ?_⟩
      by_contra hle
      push_cast at hle
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hcont₀
        ⟨θ, (by linarith : _ ≤ (0 : ℝ))⟩ ⟨0, h.le⟩
      exact hcr₀ t ht
  have hmem : ∀ θ, sideLoop R 0 θ ∈ F.changeDom F' i i' T ∧ (Ψ (sideLoop R 0 θ)).1 = 0 ∧
      ‖(Ψ (sideLoop R 0 θ)).2‖ < R' ∧ 0 < (ρ : ℝ) * (conj (Ψ (sideLoop R 0 θ)).2 * (U₀ θ).2).im :=
    fun θ => ⟨(hmem₀ θ).1, (hmem₀ θ).2.1, (hmem₀ θ).2.2.2, hρ0 θ⟩
  exact ⟨T, ρ, hρ, hmem, F.winds_change F' i i' hl hR hR' hρ hmem,
    F.orientation_change F' i i' L hb hl hR hR' hLc hLi ho ho' ho1 hρ hmem⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

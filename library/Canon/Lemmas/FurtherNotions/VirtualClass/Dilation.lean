/-
The multiplicative group acts on polar maps and on the maps that are glued from them.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius
import Canon.Lemmas.GromovWitten.VirtualClass.Roots

/-!
# The action of the torus on glued maps

The multiplicative group acts on polar maps by `z ↦ t z`.  If a map `f` is glued from `P` and `Q`,
then `t f` is glued from `t P` and `t⁻¹ Q`.

## Main results

* `GromovWitten.PolarMap.IsRoots.smul`
* `GromovWitten.IsGlued.smul`
-/

open Function Set OnePoint Filter Topology StableMappingClass.Moduli GromovWitten.FixedMaps
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ}

private theorem chartInfty_dilation (t : ℂˣ) {q : OnePoint ℂ} (hq : q ≠ ((0 : ℂ) : OnePoint ℂ)) :
    chartInfty (dilation t • q) = (t : ℂ)⁻¹ * chartInfty q := by
  induction q using OnePoint.rec with
  | infty => simp [chartInfty_apply]
  | coe z =>
    have hz : z ≠ 0 := fun h => hq (by rw [h])
    rw [dilation_smul_coe, chartInfty_apply, chartInfty_apply, sphereInv_coe_of_ne hz,
      sphereInv_coe_of_ne (mul_ne_zero t.ne_zero hz), chartZero_coe, chartZero_coe, mul_inv]

theorem sphereInv_dilation (t : ℂˣ) (q : OnePoint ℂ) :
    sphereInv (dilation t • q) = dilation t⁻¹ • sphereInv q := by
  induction q using OnePoint.rec with
  | infty => rw [dilation_smul_infty, sphereInv_infty, dilation_smul_coe, mul_zero]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [dilation_smul_coe, mul_zero, sphereInv_zero, dilation_smul_infty]
    · rw [dilation_smul_coe, sphereInv_coe_of_ne hz, sphereInv_coe_of_ne (mul_ne_zero t.ne_zero hz),
        dilation_smul_coe, mul_inv, Units.val_inv_eq_inv_val]

private theorem dilation_smul_eq_infty_iff (t : ℂˣ) {q : OnePoint ℂ} :
    dilation t • q = ∞ ↔ q = ∞ := by
  rw [smul_eq_iff_eq_inv_smul, ← map_inv, dilation_smul_infty]

private theorem PolarMap.order_dilation (P : PolarMap μ) (t : ℂˣ) (i : Fin n) :
    RiemannSurface.order (fun x => chartInfty (dilation t • P.toFun x)) (P.curve.mark i) = μ i := by
  have h : Tendsto (P.toFun ∘ (chartAt ℂ (P.curve.mark i)).symm)
      (𝓝 (chartAt ℂ (P.curve.mark i) (P.curve.mark i))) (𝓝 ∞) := by
    have h1 := P.mdifferentiable.continuous.continuousAt.tendsto.comp
      ((chartAt ℂ (P.curve.mark i)).continuousAt_symm (mem_chart_target ℂ _)).tendsto
    rwa [(chartAt ℂ _).left_inv (mem_chart_source ℂ _),
      (P.toFun_eq_infty_iff _).2 (mem_range_self i)] at h1
  rw [← P.order_mark i]
  refine (meromorphicOrderAt_congr ?_).trans (meromorphicOrderAt_mul_of_ne_zero
    (g := fun _ => (t : ℂ)⁻¹) analyticAt_const (inv_ne_zero t.ne_zero))
  filter_upwards [nhdsWithin_le_nhds (h (isOpen_ne.mem_nhds (infty_ne_coe 0)))] with z hz
  exact chartInfty_dilation t hz

private theorem PolarMap.mk_congr {C : NodalCurve n} {F G : C.carrier → OnePoint ℂ} (h : F = G)
    {h₁ h₂ h₃ h₄ h₁' h₂' h₃' h₄'} :
    (⟨C, F, h₁, h₂, h₃, h₄⟩ : PolarMap μ) = ⟨C, G, h₁', h₂', h₃', h₄'⟩ := by
  subst h
  rfl

/-- The multiplicative group acts on the polar maps by `z ↦ t z`. -/
instance : MulAction ℂˣ (PolarMap μ) where
  smul t P :=
    { curve := P.curve
      toFun := fun x => dilation t • P.toFun x
      mdifferentiable := (mdifferentiable_smul _).comp P.mdifferentiable
      toFun_node := fun k => congrArg (dilation t • ·) (P.toFun_node k)
      toFun_eq_infty_iff := fun x => by rw [dilation_smul_eq_infty_iff, P.toFun_eq_infty_iff]
      order_mark := P.order_dilation t }
  one_smul P := PolarMap.mk_congr (funext fun x => by rw [map_one, one_smul])
  mul_smul s t P := PolarMap.mk_congr (funext fun x => by rw [map_mul, mul_smul]; rfl)

private theorem dilation_smul_mem_sphereDisc (t : ℂˣ) {q : OnePoint ℂ} {R : ℝ} :
    dilation t • q ∈ sphereDisc (‖(t : ℂ)‖ * R) ↔ q ∈ sphereDisc R := by
  induction q using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [dilation_smul_coe, coe_mem_sphereDisc, coe_mem_sphereDisc, norm_mul,
      mul_lt_mul_iff_right₀ (norm_pos_iff.2 t.ne_zero)]

private theorem mul_mem_rootDisc_iff {m : ℕ} {τ u : ℂ} {t : ℂˣ} (hτ : τ ^ m = t) {R : ℝ} :
    τ * u ∈ rootDisc m (‖(t : ℂ)‖ * R) ↔ u ∈ rootDisc m R := by
  rw [mem_rootDisc, mem_rootDisc, norm_mul, mul_pow, ← norm_pow τ, hτ,
    mul_lt_mul_iff_right₀ (norm_pos_iff.2 t.ne_zero)]

private theorem rootDisc_mono {m : ℕ} {R R' : ℝ} (h : R' ≤ R) : rootDisc m R' ⊆ rootDisc m R :=
  fun _ hu => lt_of_lt_of_le hu h

variable {P Q : PolarMap μ} {R : ℝ} {D : Fin n → ℂ → P.curve.carrier}

@[simp]
theorem PolarMap.smul_toFun (t : ℂˣ) (P : PolarMap μ) (x : P.curve.carrier) :
    (t • P).toFun x = dilation t • P.toFun x :=
  rfl

/-- The roots of `t P`: the parameters are divided by a root of `t`. -/
theorem PolarMap.IsRoots.smul {t : ℂˣ} (hD : P.IsRoots (‖(t : ℂ)‖ * R) D) {τ : Fin n → ℂ}
    (hτ : ∀ i, τ i ^ μ i = t) : (t • P).IsRoots R fun i u => D i (τ i * u) := by
  have h0 (i : Fin n) : τ i ≠ 0 := fun h =>
    t.ne_zero (by rw [← hτ i, h, zero_pow (P.order_pos i).ne'])
  have hd (i : Fin n) : (fun u => D i (τ i * u)) '' rootDisc (μ i) R =
      D i '' rootDisc (μ i) (‖(t : ℂ)‖ * R) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, (mul_mem_rootDisc_iff (hτ i)).2 hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(τ i)⁻¹ * u, (mul_mem_rootDisc_iff (hτ i)).1 (by rwa [mul_inv_cancel_left₀ (h0 i)]),
        congrArg (D i) (mul_inv_cancel_left₀ (h0 i) u)⟩
  have hinv (q : OnePoint ℂ) : sphereInv (dilation t • q) ∈ sphereDisc R ↔
      sphereInv q ∈ sphereDisc (‖(t : ℂ)‖ * R) := by
    rw [sphereInv_dilation, ← dilation_smul_mem_sphereDisc t, ← mul_smul, ← map_mul, mul_inv_cancel,
      map_one, one_smul]
  refine ⟨fun i u hu => ?_, fun i u hu v hv h => ?_, fun i k hik => ?_, fun i => ?_,
    fun i u hu => ?_, fun x hx => ?_, fun p hp => ?_⟩
  · exact IsLocalDiffeomorphAt.comp 𝓘(ℂ) _ (isLocalDiffeomorphAt_of_deriv_ne_zero
      (h := fun v : ℂ => τ i * v) (Eventually.of_forall fun v => contDiffAt_const.mul contDiffAt_id)
      (by simpa using h0 i)) (hD.isLocalDiffeomorphAt i _ ((mul_mem_rootDisc_iff (hτ i)).2 hu))
  · exact mul_left_cancel₀ (h0 i) (hD.injOn i ((mul_mem_rootDisc_iff (hτ i)).2 hu)
      ((mul_mem_rootDisc_iff (hτ i)).2 hv) h)
  · rw [onFun, hd, hd]
    exact hD.disjoint hik
  · exact (congrArg (D i) (mul_zero _)).trans (hD.apply_zero i)
  · rw [PolarMap.smul_toFun, hD.toFun_apply i _ ((mul_mem_rootDisc_iff (hτ i)).2 hu), mul_pow, hτ,
      ← dilation_smul_coe, sphereInv_dilation, ← mul_smul, ← map_mul, mul_inv_cancel, map_one,
      one_smul]
  · obtain ⟨i, hi⟩ := hD.exists_apply_eq x ((hinv _).1 hx)
    exact ⟨i, (hd i).symm ▸ hi⟩
  · exact hD.toFun_branch p ((hinv _).1 hp)

private theorem dilation_smul_mem_sphereDisc' (t : ℂˣ) {q : OnePoint ℂ} {R R' : ℝ}
    (h : R' ≤ ‖(t : ℂ)‖ * R) (hq : dilation t • q ∈ sphereDisc R') : q ∈ sphereDisc R :=
  (dilation_smul_mem_sphereDisc t).1 (image_mono (Metric.ball_subset_ball h) hq)

variable {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- **The torus acts on glued maps**: if `f` is glued from `P` and `Q`, then `t f` is glued from
`t P` and `t⁻¹ Q`, if `t` is near the circle. -/
theorem IsGlued.smul (h : IsGlued f P Q R D E j k) {t : ℂˣ} {τ : Fin n → ℂ}
    (hτ : ∀ i, τ i ^ μ i = t) {R' : ℝ} (hR : R' ≤ ‖(t : ℂ)‖ * R) (hR' : ‖(t : ℂ)‖ * R' ≤ R) :
    IsGlued (fun x => dilation t • f x) (t • P) (t⁻¹ • Q) R' (fun i u => D i (τ i * u))
      (fun i u => E i ((τ i)⁻¹ * u)) j k := by
  have ht : R' ≤ ‖((t⁻¹ : ℂˣ) : ℂ)‖ * R := by
    rwa [Units.val_inv_eq_inv_val, norm_inv, le_inv_mul_iff₀ (norm_pos_iff.2 t.ne_zero)]
  have h1 {q : OnePoint ℂ} := dilation_smul_mem_sphereDisc' t (q := q) hR
  have h2 {q : OnePoint ℂ} := dilation_smul_mem_sphereDisc' t⁻¹ (q := q) ht
  refine ⟨fun x hx => h.isLocalDiffeomorphAt_left x (h1 hx),
    fun x hx => h.isLocalDiffeomorphAt_right x (h2 hx), ?_, ?_,
    fun x hx => congrArg _ (h.apply_left x (h1 hx)), fun x hx => ?_, fun i u hu hu' h0 => ?_,
    h.nodePairs_eq⟩
  · refine ⟨fun x hx => ?_, fun x hx y hy => h.bijOn_left.injOn (h1 hx) (h1 hy), fun y hy => ?_⟩
    · rwa [mem_ofPred, h.apply_left x (h1 hx)]
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn (h1 hy)
      rw [mem_ofPred, h.apply_left x hx] at hy
      exact ⟨x, hy, rfl⟩
  · refine ⟨fun x hx => ?_, fun x hx y hy => h.bijOn_right.injOn (h2 hx) (h2 hy), fun y hy => ?_⟩
    · rwa [mem_ofPred, sphereInv_dilation, h.apply_right x (h2 hx), sphereInv_sphereInv]
    · rw [mem_ofPred, sphereInv_dilation] at hy
      obtain ⟨x, hx, rfl⟩ := h.bijOn_right.surjOn (h2 hy)
      rw [h.apply_right x hx, sphereInv_sphereInv] at hy
      exact ⟨x, hy, rfl⟩
  · rw [h.apply_right x (h2 hx), PolarMap.smul_toFun, sphereInv_dilation, inv_inv]
  · have hτ0 : τ i ≠ 0 := fun h => t.ne_zero (by rw [← hτ i, h, zero_pow (P.order_pos i).ne'])
    have hτ' : (τ i)⁻¹ ^ μ i = (t⁻¹ : ℂˣ) := by rw [inv_pow, hτ, Units.val_inv_eq_inv_val]
    have ht' : ‖((t⁻¹ : ℂˣ) : ℂ)‖ * R' ≤ R := by
      rwa [Units.val_inv_eq_inv_val, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 t.ne_zero)]
    have hi := h.apply_root i (τ i * u) (rootDisc_mono hR' ((mul_mem_rootDisc_iff (hτ i)).2 hu))
      (by
        rw [mul_inv]
        exact rootDisc_mono ht' ((mul_mem_rootDisc_iff hτ').2 hu')) (mul_ne_zero hτ0 h0)
    rwa [mul_inv] at hi

end GromovWitten

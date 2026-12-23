/-
Limits of gauge transformations between connections over a part of the sphere which converge locally
uniformly, and their smoothness.
-/
import Canon.Lemmas.Gauge.Patching.Bootstrap
import Canon.Lemmas.InstantonFloer.RadialDerivative
import Canon.Lemmas.Topology.EquicontinuousSubsequence
import Canon.InstantonFloer.Homology

/-!
# Limits of gauge transformations over a part of the sphere

Gauge transformations between connections which converge locally uniformly have a limit of class
`C¹`.  A gauge transformation of class `C¹` between smooth connections is smooth.

## Main results

* `SingularInstanton.exists_gaugeTransform_limit`: the limit.
* `SingularInstanton.mem_gaugeGroup_of_gaugeTransform_eq`: smoothness.
* `SingularInstanton.eq_one_or_eq_neg_one_of_gaugeTransform_eq`: stabilisers of class `C¹`.
-/

open scoped Quaternion Topology ContDiff RealInnerProductSpace
open Filter Metric Set

noncomputable section

namespace SingularInstanton

variable {U V : Set ℍ[ℝ]} {g : ℍ[ℝ] → ℍ[ℝ]} {A B : Form}

/-- The equation for the derivatives of a gauge transformation. -/
theorem frameDeriv_eq_of_gaugeTransform {x : ℍ[ℝ]} (h0 : g x ≠ 0) {a : Fin 3}
    (h : gaugeTransform g A a x = B a x) : frameDeriv a g x = g x * B a x - A a x * g x := by
  rw [← h, gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h0, one_mul,
    mul_inv_cancel_left₀ h0, add_sub_cancel_left]

theorem gaugeTransform_eq_of_frameDeriv {x : ℍ[ℝ]} (h0 : g x ≠ 0) {a : Fin 3}
    (h : frameDeriv a g x = g x * B a x - A a x * g x) : gaugeTransform g A a x = B a x := by
  rw [gaugeTransform, h, mul_sub, inv_mul_cancel_left₀ h0, mul_assoc, add_sub_cancel]

/-- The points of an open part of the sphere, extended along rays. -/
private theorem isOpen_rays (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) :
    IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V} := by
  refine isOpen_iff_mem_nhds.2 fun y hy => ?_
  subst hV
  have hy0 : y ≠ 0 := fun h => by simp [h] at hy
  filter_upwards [(contDiffAt_inv_norm_smul hy0).continuousAt.preimage_mem_nhds
    (hU.mem_nhds hy.1), isOpen_ne.mem_nhds hy0] with z hz hz0
  exact ⟨hz, mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hz0)⟩

/-- The linear map at the point `y` with the values `q` on the frame which is zero on the ray. -/
private def frameMap (y : ℍ[ℝ]) (q : Fin 3 → ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  ∑ a, ((‖y‖ ^ 2)⁻¹ • innerSL ℝ (y * imUnit a)).smulRight (q a)

private theorem frameMap_apply {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (q : Fin 3 → ℍ[ℝ]) (a : Fin 3) :
    frameMap x q (x * imUnit a) = q a := by
  have h1 (b : Fin 3) : ⟪x * imUnit b, x * imUnit a⟫ = Pi.single (M := fun _ => ℝ) b 1 a := by
    rw [← inner_sum_smul_mul_imUnit hx (Pi.single b 1) a]
    simp [Pi.single_apply]
  simp [frameMap, hx, h1, Pi.single_apply]

private theorem norm_frameMap_sub_le {y : ℍ[ℝ]} (hy : y ≠ 0) (q q' : Fin 3 → ℍ[ℝ]) :
    ‖frameMap y q - frameMap y q'‖ ≤ ‖y‖⁻¹ * ∑ a, ‖q a - q' a‖ := by
  have h0 := norm_pos_iff.2 hy
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 : (frameMap y q - frameMap y q') v =
      ∑ a, ((‖y‖ ^ 2)⁻¹ * ⟪y * imUnit a, v⟫) • (q a - q' a) := by
    simp only [frameMap, _root_.sub_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      _root_.smul_apply, innerSL_apply_apply, smul_sub, Finset.sum_sub_distrib, smul_eq_mul]
  rw [h1, mul_right_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [norm_smul, norm_mul, norm_inv, norm_pow, norm_norm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)).trans_eq ?_
  rw [norm_mul, norm_imUnit, mul_one]
  field_simp

/-- The derivative of a gauge transformation which is extended along rays. -/
private theorem hasFDerivAt_gauge (hV : V = U ∩ sphere 0 1) {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V)
    (hg : DifferentiableAt ℝ (fun z => g (‖z‖⁻¹ • z)) y) (h0 : g (‖y‖⁻¹ • y) ≠ 0)
    (h : ∀ a, gaugeTransform g A a (‖y‖⁻¹ • y) = B a (‖y‖⁻¹ • y)) :
    HasFDerivAt (fun z => g (‖z‖⁻¹ • z)) (frameMap y fun a =>
      g (‖y‖⁻¹ • y) * B a (‖y‖⁻¹ • y) - A a (‖y‖⁻¹ • y) * g (‖y‖⁻¹ • y)) y := by
  have hy0 : y ≠ 0 := fun h => by simp [hV, h] at hy
  have h1 := (hasFDerivAt_radial (f := fun _ => g) (p := ((0 : ℝ), y)) hy0
    (DifferentiableAt.comp (g := fun z => g (‖z‖⁻¹ • z)) ((0 : ℝ), y) hg
      differentiableAt_snd)).comp y (hasFDerivAt_prodMk_right (0 : ℝ) y)
  refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp [frameMap, dualForm, alongFrame, Fin.sum_univ_succ (n := 3),
    frameDeriv_eq_of_gaugeTransform h0 (h _)]

/-- **Smoothness**: a gauge transformation of class `C¹` between smooth connections is smooth. -/
theorem mem_gaugeGroup_of_gaugeTransform_eq (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    (hg : ContDiffOn ℝ 1 (fun x => g (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V}) (h1 : ∀ x ∈ V, ‖g x‖ = 1)
    (hA : ∀ a, SmoothOn (A a) V) (hB : ∀ a, SmoothOn (B a) V)
    (h : ∀ a, ∀ x ∈ V, gaugeTransform g A a x = B a x) : g ∈ gaugeGroup V := by
  have ho := isOpen_rays hU hV
  have hne {y : ℍ[ℝ]} (hy : ‖y‖⁻¹ • y ∈ V) : y ≠ 0 := fun h => by simp [hV, h] at hy
  refine ⟨SmoothConvergence.contDiffOn_of_fderiv_eq ho (F := ℍ[ℝ])
    (P := Fin 3 → (ℍ[ℝ] →L[ℝ] ℝ) × ℍ[ℝ] × ℍ[ℝ])
    (Φ := fun p => ∑ a, (p.2 a).1.smulRight (p.1 * (p.2 a).2.1 - (p.2 a).2.2 * p.1))
    (p := fun y a => ((‖y‖ ^ 2)⁻¹ • innerSL ℝ (y * imUnit a), B a (‖y‖⁻¹ • y),
      A a (‖y‖⁻¹ • y))) ?_ ?_ fun y hy => hasFDerivAt_gauge hV hy
        ((hg.contDiffAt (ho.mem_nhds hy)).differentiableAt one_ne_zero)
          (norm_ne_zero_iff.1 (by simp [h1 _ hy])) fun a => h a _ hy, h1⟩
  · refine ContDiff.sum fun a _ => ContDiff.smulRight ?_ ?_ <;> fun_prop
  · refine contDiffOn_pi.2 fun a => ContDiffOn.prodMk ?_ ((hB a).prodMk (hA a))
    refine contDiffOn_clm_apply.2 fun v => ContDiffOn.mul (((contDiff_id.norm_sq ℝ).contDiffOn.inv
      fun y hy => pow_ne_zero 2 (norm_ne_zero_iff.2 (hne hy)))) ?_
    exact ((contDiff_id.mul contDiff_const).inner ℝ contDiff_const).contDiffOn

/-- Gauge transformations of class `C¹` which fix a connection are `1` or `-1` if a gauge
transformation of class `C¹` carries the connection to a smooth irreducible one. -/
theorem eq_one_or_eq_neg_one_of_gaugeTransform_eq (hU : IsOpen U) (hV : V = U ∩ sphere 0 1)
    {u : ℍ[ℝ] → ℍ[ℝ]} (hu : ContDiffOn ℝ 1 (fun x => u (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V})
    (hu1 : ∀ x ∈ V, ‖u x‖ = 1)
    (hg : ContDiffOn ℝ 1 (fun x => g (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V})
    (hg1 : ∀ x ∈ V, ‖g x‖ = 1) (hB : ∀ a, SmoothOn (B a) V) (hi : IsIrreducible V B)
    (h : ∀ a, ∀ x ∈ V, gaugeTransform u A a x = B a x)
    (hA : ∀ a, ∀ x ∈ V, gaugeTransform g A a x = A a x) :
    (∀ x ∈ V, g x = 1) ∨ ∀ x ∈ V, g x = -1 := by
  have ho := isOpen_rays hU hV
  have h0 {f : ℍ[ℝ] → ℍ[ℝ]} (hf : ∀ x ∈ V, ‖f x‖ = 1) {x : ℍ[ℝ]} (hx : x ∈ V) : f x ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [hf x hx])
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  -- the transformation carried over by `u`
  set w : ℍ[ℝ] → ℍ[ℝ] := fun x => star (u x) * (g x * u x) with hwdef
  have hw : ContDiffOn ℝ 1 (fun x => w (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} :=
    ((starL' ℝ).contDiff.comp_contDiffOn hu).mul (hg.mul hu)
  have hw1 : ∀ x ∈ V, ‖w x‖ = 1 := fun x hx => by simp [w, hu1 x hx, hg1 x hx]
  have huw {x : ℍ[ℝ]} (hx : x ∈ V) : u x * w x = g x * u x := by
    rw [hwdef, ← mul_assoc, Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1 x hx]
    simp
  have hwB : ∀ a, ∀ x ∈ V, gaugeTransform w B a x = B a x := fun a x hx => by
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hV ▸ hx : x ∈ U ∩ sphere 0 1).2
    have hx' : ‖x‖⁻¹ • x = x := by rw [hx1, inv_one, one_smul]
    have hxO : ‖x‖⁻¹ • x ∈ V := by rwa [hx']
    have hd {f : ℍ[ℝ] → ℍ[ℝ]} (hf : ContDiffOn ℝ 1 (fun x => f (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V}) :
        DifferentiableAt ℝ (fun x => f (‖x‖⁻¹ • x)) x :=
      (hf.contDiffAt (ho.mem_nhds hxO)).differentiableAt one_ne_zero
    have h1 : frameDeriv a (fun y => u (‖y‖⁻¹ • y) * w (‖y‖⁻¹ • y)) x =
        frameDeriv a (fun y => g (‖y‖⁻¹ • y) * u (‖y‖⁻¹ • y)) x := by
      have h2 : (fun y => u (‖y‖⁻¹ • y) * w (‖y‖⁻¹ • y)) =ᶠ[𝓝 x]
          fun y => g (‖y‖⁻¹ • y) * u (‖y‖⁻¹ • y) :=
        Filter.mem_of_superset (ho.mem_nhds hxO) fun y hy => huw hy
      have h3 := ((hd hg).mul (hd hu)).hasFDerivAt
      exact (frameDeriv_eq_of_hasFDerivAt a (h3.congr_of_eventuallyEq h2)).trans
        (frameDeriv_eq_of_hasFDerivAt a h3).symm
    rw [frameDeriv_mul a (hd hu) (hd hw), frameDeriv_mul a (hd hg) (hd hu), hx',
      frameDeriv_radial a u hx1, frameDeriv_radial a w hx1, frameDeriv_radial a g hx1,
      frameDeriv_eq_of_gaugeTransform (h0 hu1 hx) (h a x hx),
      frameDeriv_eq_of_gaugeTransform (h0 hg1 hx) (hA a x hx)] at h1
    refine gaugeTransform_eq_of_frameDeriv (h0 hw1 hx) (mul_left_cancel₀ (h0 hu1 hx) ?_)
    have h3 := huw hx
    linear_combination (norm := noncomm_ring) h1 + A a x * h3 - h3 * B a x
  have h1 {c : ℍ[ℝ]} (hc : ∀ x : ℍ[ℝ], x * c = c * x) (hw : ∀ x ∈ V, w x = c) :
      ∀ x ∈ V, g x = c := fun x hx =>
    mul_right_cancel₀ (h0 hu1 hx) (by rw [← huw hx, hw x hx, hc])
  exact (hi w (mem_gaugeGroup_of_gaugeTransform_eq hU hV hw hw1 hB hB hwB) hwB).imp
    (h1 fun x => by simp) (h1 fun x => by simp)

/-- Locally uniform convergence by a bound with continuous factors. -/
private theorem tendstoLocallyUniformlyOn_of_norm_le {E F F' : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [NormedAddCommGroup F] [NormedAddCommGroup F'] {s : Set E}
    (hs : IsOpen s) {c e : E → ℝ} (he : ContinuousOn e s) (hc : ContinuousOn c s) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0)) {f : ℕ → E → F} {f' : E → F} {h : ℕ → E → F'} {h' : E → F'}
    (hh : TendstoLocallyUniformlyOn h h' atTop s)
    (hf : ∀ n, ∀ y ∈ s, ‖f n y - f' y‖ ≤ e y * |b n| + c y * ‖h n y - h' y‖) :
    TendstoLocallyUniformlyOn f f' atTop s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hs] at hh ⊢
  refine fun K hKs hK => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKs)
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn (he.mono hKs)
  have h1 := Metric.tendstoUniformlyOn_iff.1 (hh K hKs hK) (ε / (2 * (|C| + 1))) (by positivity)
  have h2 : Tendsto (fun n => C' * |b n|) atTop (𝓝 0) := by simpa using hb.abs.const_mul C'
  filter_upwards [h1, h2.eventually_lt_const (half_pos hε)] with n h3 h4 y hy
  rw [dist_comm, dist_eq_norm]
  refine (hf n y (hKs hy)).trans_lt ?_
  have h5 := h3 y hy
  rw [dist_comm, dist_eq_norm, lt_div_iff₀ (by positivity)] at h5
  have h6 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC' y hy)) (abs_nonneg (b n))
  have h7 := mul_le_mul_of_nonneg_right (((le_abs_self _).trans (hC y hy)).trans (le_abs_self C))
    (norm_nonneg (h n y - h' y))
  nlinarith [norm_nonneg (h n y - h' y)]

/-- **The limit** of gauge transformations between connections which converge locally uniformly. -/
theorem exists_gaugeTransform_limit (hU : IsOpen U) (hV : V = U ∩ sphere 0 1) {m : ℍ[ℝ] → ℝ}
    (hm : ContinuousOn m V) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) {A' B' : ℕ → Form}
    (hA : ∀ a, ContinuousOn (A a) V) (hA' : ∀ n a, ∀ x ∈ V, ‖A' n a x - A a x‖ ≤ m x * b n)
    (hB : ∀ a, ContinuousOn (B a) V) (hB' : ∀ n a, ∀ x ∈ V, ‖B' n a x - B a x‖ ≤ m x * b n)
    {g : ℕ → ℍ[ℝ] → ℍ[ℝ]} (hg : ∀ n, g n ∈ gaugeGroup V)
    (h : ∀ n a, ∀ x ∈ V, gaugeTransform (g n) (A' n) a x = B' n a x) :
    ∃ u : ℍ[ℝ] → ℍ[ℝ], ContDiffOn ℝ 1 (fun x => u (‖x‖⁻¹ • x)) {x | ‖x‖⁻¹ • x ∈ V} ∧
      (∀ x ∈ V, ‖u x‖ = 1) ∧ ∀ a, ∀ x ∈ V, gaugeTransform u A a x = B a x := by
  set O : Set ℍ[ℝ] := {y | ‖y‖⁻¹ • y ∈ V} with hO
  have ho : IsOpen O := isOpen_rays hU hV
  have hne {y : ℍ[ℝ]} (hy : y ∈ O) : y ≠ 0 := fun h => by simp [O, hV, h] at hy
  have hV1 {x : ℍ[ℝ]} (hx : x ∈ V) : ‖x‖⁻¹ • x = x := by
    rw [hV] at hx
    rw [mem_sphere_zero_iff_norm.1 hx.2, inv_one, one_smul]
  have hρ : ContinuousOn (fun y : ℍ[ℝ] => ‖y‖⁻¹ • y) O := fun y hy =>
    (contDiffAt_inv_norm_smul (hne hy)).continuousAt.continuousWithinAt
  have hg0 (n : ℕ) {x : ℍ[ℝ]} (hx : x ∈ V) : g n x ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [(hg n).2 x hx])
  -- the derivatives
  set D : ℕ → ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun n y => frameMap y fun a =>
    g n (‖y‖⁻¹ • y) * B' n a (‖y‖⁻¹ • y) - A' n a (‖y‖⁻¹ • y) * g n (‖y‖⁻¹ • y) with hD
  have hd (n : ℕ) {y : ℍ[ℝ]} (hy : y ∈ O) : HasFDerivAt (fun z => g n (‖z‖⁻¹ • z)) (D n y) y :=
    hasFDerivAt_gauge hV hy (((hg n).1.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
      (hg0 n hy) fun a => h n a _ hy
  set c : ℍ[ℝ] → ℝ := fun y => ‖y‖⁻¹ * ∑ a, (‖A a (‖y‖⁻¹ • y)‖ + ‖B a (‖y‖⁻¹ • y)‖) with hc
  set e : ℍ[ℝ] → ℝ := fun y => ‖y‖⁻¹ * (6 * |m (‖y‖⁻¹ • y)|) with he
  have hinv : ContinuousOn (fun y : ℍ[ℝ] => ‖y‖⁻¹) O := continuous_norm.continuousOn.inv₀
    fun y hy => norm_ne_zero_iff.2 (hne hy)
  have hcc : ContinuousOn c O := hinv.mul (continuousOn_finsetSum _ fun a _ =>
    ((hA a).comp hρ fun _ hy => hy).norm.add ((hB a).comp hρ fun _ hy => hy).norm)
  have hec : ContinuousOn e O :=
    hinv.mul (continuousOn_const.mul (hm.comp hρ fun _ hy => hy).abs)
  have hbound (n : ℕ) (w : ℍ[ℝ]) {y : ℍ[ℝ]} (hy : y ∈ O) :
      ‖D n y - frameMap y fun a => w * B a (‖y‖⁻¹ • y) - A a (‖y‖⁻¹ • y) * w‖ ≤
        e y * |b n| + c y * ‖g n (‖y‖⁻¹ • y) - w‖ := by
    have h1 (a : Fin 3) : ‖g n (‖y‖⁻¹ • y) * B' n a (‖y‖⁻¹ • y) - A' n a (‖y‖⁻¹ • y) *
        g n (‖y‖⁻¹ • y) - (w * B a (‖y‖⁻¹ • y) - A a (‖y‖⁻¹ • y) * w)‖ ≤
          2 * |m (‖y‖⁻¹ • y)| * |b n| + (‖A a (‖y‖⁻¹ • y)‖ + ‖B a (‖y‖⁻¹ • y)‖) *
            ‖g n (‖y‖⁻¹ • y) - w‖ := by
      set x := ‖y‖⁻¹ • y
      have h2 : g n x * B' n a x - A' n a x * g n x - (w * B a x - A a x * w) =
          g n x * (B' n a x - B a x) - (A' n a x - A a x) * g n x +
            ((g n x - w) * B a x - A a x * (g n x - w)) := by noncomm_ring
      have h3 := (le_abs_self _).trans_eq (abs_mul (m x) (b n))
      rw [h2]
      refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, (hg n).2 x hy, one_mul, mul_one]
      linarith [(hB' n a x hy).trans h3, (hA' n a x hy).trans h3]
    refine (norm_frameMap_sub_le (hne hy) _ _).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun a _ => h1 a) (by positivity)).trans_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, Finset.card_univ,
      Fintype.card_fin]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, hc, he]
    ring
  -- a subsequence converges
  have heq : Equicontinuous fun n (y : O) => g n (‖(y : ℍ[ℝ])‖⁻¹ • (y : ℍ[ℝ])) := by
    obtain ⟨K, hK⟩ := hb.abs.bddAbove_range
    refine fun ⟨y, hy⟩ => Metric.equicontinuousAt_iff.2 fun ε hε => ?_
    have h1 : ContinuousOn (fun y => e y * K + c y) O := (hec.mul continuousOn_const).add hcc
    set M := e y * K + c y + 1
    obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (ho.mem_nhds hy)
      ((h1.continuousAt (ho.mem_nhds hy)).eventually_lt_const (lt_add_one (e y * K + c y))))
    have hM : ∀ n, ∀ z ∈ ball y r, ‖D n z‖ ≤ M := fun n z hz => by
      have h2 := hbound n 0 (hrO hz).1
      have h3 : (frameMap z fun a => 0 * B a (‖z‖⁻¹ • z) - A a (‖z‖⁻¹ • z) * 0) = 0 := by
        simp [frameMap]
      rw [h3, sub_zero, sub_zero, (hg n).2 _ (hrO hz).1, mul_one] at h2
      have h4 : 0 ≤ e z := by positivity
      have h5 : |b n| ≤ K := hK (mem_range_self n)
      have h6 : e z * K + c z < M := (hrO hz).2
      linarith [mul_le_mul_of_nonneg_left h5 h4]
    have hM0 : 0 ≤ M := le_trans (norm_nonneg (D 0 y)) (hM 0 y (mem_ball_self hr))
    refine ⟨min r (ε / (M + 1)), lt_min hr (by positivity), fun ⟨z, hz⟩ hzy n => ?_⟩
    have hz1 : dist z y < min r (ε / (M + 1)) := hzy
    have h2 := (convex_ball y r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x hx => (hd n (hrO hx).1).hasFDerivWithinAt) (hM n)
        (mem_ball.2 (hz1.trans_le (min_le_left _ _))) (mem_ball_self hr)
    rw [dist_eq_norm]
    refine h2.trans_lt ?_
    rw [← dist_eq_norm, dist_comm]
    have h3 := hz1.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [dist_nonneg (x := z) (y := y)]
  have := ho.locallyCompactSpace
  obtain ⟨φ, hφ, w, hw, hlim⟩ := heq.exists_subseq_tendstoLocallyUniformly fun y =>
    ⟨closedBall 0 1, isCompact_closedBall 0 1, fun n => by simp [(hg n).2 _ y.2]⟩
  set u : ℍ[ℝ] → ℍ[ℝ] := Function.extend Subtype.val w 1
  have hu : TendstoLocallyUniformlyOn (fun n y => g (φ n) (‖y‖⁻¹ • y)) u atTop O := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    exact hlim.congr_right fun y => (Subtype.val_injective.extend_apply w 1 y).symm
  -- its derivatives converge
  have hDu : TendstoLocallyUniformlyOn (fun n => D (φ n)) (fun y => frameMap y fun a =>
      u y * B a (‖y‖⁻¹ • y) - A a (‖y‖⁻¹ • y) * u y) atTop O :=
    tendstoLocallyUniformlyOn_of_norm_le (F := ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ho hec hcc
      (hb.comp hφ.tendsto_atTop) hu fun n y hy => hbound (φ n) (u y) hy
  have hdu {y : ℍ[ℝ]} (hy : y ∈ O) := hasFDerivAt_of_tendstoLocallyUniformlyOn ho hDu
    (fun n z hz => hd (φ n) hz) (fun z hz => hu.tendsto_at hz) hy
  have hur {y : ℍ[ℝ]} (hy : y ∈ O) : u (‖y‖⁻¹ • y) = u y :=
    tendsto_nhds_unique (hu.tendsto_at (show ‖‖y‖⁻¹ • y‖⁻¹ • ‖y‖⁻¹ • y ∈ V by rwa [hV1 hy]))
      (by simpa only [hV1 hy] using hu.tendsto_at hy)
  have hu1 {x : ℍ[ℝ]} (hx : x ∈ O) : ‖u x‖ = 1 :=
    tendsto_nhds_unique (hu.tendsto_at hx).norm (by simp [(hg _).2 _ hx])
  have hVO {x : ℍ[ℝ]} (hx : x ∈ V) : x ∈ O := by
    rwa [← hV1 hx] at hx
  refine ⟨u, ?_, fun x hx => hu1 (hVO hx), fun a x hx => ?_⟩
  · have h1 := hDu.continuousOn (.of_forall fun n => ((hg (φ n)).1.continuousOn_fderiv_of_isOpen ho
      (by simp)).congr fun y hy => (hd (φ n) hy).fderiv.symm)
    exact ((contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (n := 0) ho.uniqueDiffOn).2
      ⟨by simp, _, contDiffOn_zero.2 h1, fun y hy => (hdu hy).hasFDerivWithinAt⟩).congr
        fun y hy => hur hy
  · refine gaugeTransform_eq_of_frameDeriv (norm_ne_zero_iff.1 (by simp [hu1 (hVO hx)])) ?_
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hV ▸ hx : x ∈ U ∩ sphere 0 1).2
    rw [frameDeriv_eq_of_hasFDerivAt a (hdu (hVO hx)), frameMap_apply hx1, hV1 hx]

end SingularInstanton

/-
The contribution of a mark to the power sums of critical values.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.ContourValues
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The contribution of a mark to the power sums

Near a mark a function with a pole of order `d` is `φ s = s ^ (-d) G s` in a coordinate `s`.  It
contributes to the `m`th power sum of the critical values by the residue of `-φ ^ m d log φ'`.  The
contribution is continuous in `G`.  If `φ` is a polynomial `Q` in `1 / s`, it is the sum of the
values of `Q ^ m` at the critical points of `Q` and twice the value at `0`.  So for functions
`Q (1 / (s k (u s))) + h (u s)`, which have a pole with leading term `u ^ d / ζ ^ d` in the
coordinate `ζ = u s`, the contribution is continuous at `u = 0` too.

## Main definitions

* `GromovWitten.markPowerSum`.

## Main results

* `GromovWitten.markPowerSum_polynomial`, `GromovWitten.tendsto_markPowerSum_polar`.
-/

open Set Filter Topology Metric Polynomial

noncomputable section

namespace GromovWitten

open StableMappingClass.Moduli TopologicalRecursion

/-- The contribution of a mark to the `m`th power sum of the critical values of a function that is
`φ` in a coordinate at the mark. -/
def markPowerSum (m : ℕ) (φ : ℂ → ℂ) : ℂ :=
  -residue (fun s => φ s ^ m * logDeriv (deriv φ) s) 0

/-- Only the values near the mark, off the mark, matter. -/
theorem markPowerSum_congr {φ ψ : ℂ → ℂ} (h : φ =ᶠ[𝓝[≠] 0] ψ) (m : ℕ) :
    markPowerSum m φ = markPowerSum m ψ := by
  refine congrArg Neg.neg (residue_congr ?_)
  filter_upwards [h, (eventually_eventually_nhdsWithin (s := {(0 : ℂ)}ᶜ)).2 h,
    self_mem_nhdsWithin] with s hs hs' (hs0 : s ≠ 0)
  have hd : φ =ᶠ[𝓝 s] ψ := by
    rwa [(isOpen_compl_singleton.mem_nhds hs0 : {0}ᶜ ∈ 𝓝 s) |> nhdsWithin_eq_nhds.2] at hs'
  rw [hs, (logDeriv_congr_nhds hd.deriv).eq_of_nhds]

/-- The integral of `g d log p` over a circle round the roots of a polynomial `p`. -/
theorem circleIntegral_mul_derivative_div {p : ℂ[X]} (hp : p ≠ 0) {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) {R : ℝ} (hR : 0 < R) (hroots : ∀ w ∈ p.roots, ‖w‖ < R) :
    (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), g w * (p.derivative.eval w / p.eval w) =
      (p.roots.map g).sum := by
  have hne : ∀ w ∈ sphere (0 : ℂ) R, p.eval w ≠ 0 := fun w hw h => by
    have := hroots w ((mem_roots hp).2 h)
    rw [mem_sphere_zero_iff_norm.1 hw] at this
    exact this.false
  rw [circleIntegral.integral_congr hR.le (g := fun w => (p.roots.map fun z => g w / (w - z)).sum)
    fun w hw => ?_]
  · have key : ∀ S : Multiset ℂ, (∀ w ∈ S, ‖w‖ < R) →
        CircleIntegrable (fun w => (S.map fun z => g w / (w - z)).sum) 0 R ∧
          (2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R), (S.map fun z => g w / (w - z)).sum =
            (S.map g).sum := by
      intro S
      induction S using Multiset.induction_on with
      | empty => intro _; simp [circleIntegral]
      | cons a S ih =>
        intro hS
        obtain ⟨hi, hs⟩ := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
        have ha := hS a (Multiset.mem_cons_self a S)
        have hi' : CircleIntegrable (fun w => g w / (w - a)) 0 R := by
          refine ContinuousOn.circleIntegrable hR.le (hg.continuous.continuousOn.div (by fun_prop)
            fun w hw => sub_ne_zero.2 fun h => ?_)
          rw [h, mem_sphere_zero_iff_norm] at hw
          exact ha.ne hw
        simp only [Multiset.map_cons, Multiset.sum_cons]
        refine ⟨hi'.add hi, ?_⟩
        have hc := (hg.diffContOnCl (s := ball 0 R)).circleIntegral_sub_inv_smul
          (mem_ball_zero_iff.2 ha)
        rw [circleIntegral.integral_add hi' hi, mul_add, hs]
        simp only [smul_eq_mul, inv_mul_eq_div] at hc
        rw [hc, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
    exact (key _ hroots).2
  · simp only
    rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero (hne w hw),
      ← Multiset.sum_map_mul_left]
    simp only [mul_one_div]

/-- **The contribution of a polynomial** in `1 / s`. -/
theorem markPowerSum_polynomial {Q : ℂ[X]} (hQ : Q.derivative ≠ 0) (c : ℂ) (m : ℕ) :
    markPowerSum m (fun s => Q.eval (1 / s) + c) =
      2 * (Q.eval 0 + c) ^ m + (Q.derivative.roots.map fun w => (Q.eval w + c) ^ m).sum := by
  have hp : X ^ 2 * Q.derivative ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) hQ
  have hroots : (X ^ 2 * Q.derivative).roots = 0 ::ₘ 0 ::ₘ Q.derivative.roots := by
    rw [roots_mul hp, roots_X_pow, two_nsmul, add_assoc, Multiset.singleton_add,
      Multiset.singleton_add]
  set φ : ℂ → ℂ := fun s => Q.eval (1 / s) + c with hφ
  have hdiv : ∀ z : ℂ, z ≠ 0 → HasDerivAt (fun z => 1 / z) (-(1 / z ^ 2)) z := fun z hz => by
    simpa [div_eq_mul_inv] using hasDerivAt_inv hz
  have hφ' : ∀ s : ℂ, s ≠ 0 → HasDerivAt φ (Q.derivative.eval (1 / s) * -(1 / s ^ 2)) s :=
    fun s hs => ((Q.hasDerivAt (1 / s)).comp s (hdiv s hs)).add_const c
  have hφ'' : ∀ s : ℂ, s ≠ 0 → deriv φ =ᶠ[𝓝 s] fun s => Q.derivative.eval (1 / s) * -(1 / s ^ 2) :=
    fun s hs => by
      filter_upwards [isOpen_ne.mem_nhds hs] with t ht using (hφ' t ht).deriv
  have hinv : MeromorphicAt (fun s : ℂ => 1 / s) 0 := by fun_prop
  have hm : MeromorphicAt φ 0 := by
    simp only [hφ, eval_eq_sum_range]
    exact (MeromorphicAt.fun_sum fun j _ => (MeromorphicAt.const _ _).mul (hinv.pow j)).add
      (MeromorphicAt.const _ _)
  have hlim : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ w ∈ (X ^ 2 * Q.derivative).roots.toFinset, ‖w‖ < ρ⁻¹ :=
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually
      ((Finset.eventually_all _).2 fun w _ => eventually_gt_atTop ‖w‖)
  obtain ⟨ρ, hρ, hr, hρ0⟩ := ((hasCircleResidue_residue ((hm.pow m).mul
    (hm.deriv.deriv.div hm.deriv))).and (hlim.and self_mem_nhdsWithin)).exists
  have hR : 0 < ρ⁻¹ := inv_pos.2 hρ0
  have hc := circleIntegral_mul_derivative_div hp (g := fun w => (Q.eval w + c) ^ m) (by fun_prop)
    hR fun w hw => hr w (Multiset.mem_toFinset.2 hw)
  rw [hroots, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
    ← add_assoc, ← two_mul] at hc
  have h2 := circleIntegral_comp_div hR one_ne_zero (fun s => φ s ^ m * logDeriv (deriv φ) s)
  rw [norm_one, one_div, inv_inv] at h2
  have h3 : (∮ w in C(0, ρ⁻¹), (Q.eval w + c) ^ m *
      ((X ^ 2 * Q.derivative).derivative.eval w / (X ^ 2 * Q.derivative).eval w)) =
      -∮ v in C(0, ρ⁻¹), 1 / v ^ 2 * (φ (1 / v) ^ m * logDeriv (deriv φ) (1 / v)) := by
    rw [← neg_one_mul (∮ v in C(0, ρ⁻¹), _), ← circleIntegral.integral_const_mul]
    refine circleIntegral.integral_congr hR.le fun w hw => ?_
    rw [mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw.trans_ne hR.ne')
    have hs0 : 1 / w ≠ 0 := one_div_ne_zero hw0
    have hww : 1 / (1 / w) = w := one_div_one_div w
    have hQw : Q.derivative.eval w ≠ 0 := fun h0 => by
      refine (hr w ?_).ne hw
      rw [Multiset.mem_toFinset, mem_roots hp]
      simp [h0]
    have hd2 : HasDerivAt (fun s => Q.derivative.eval (1 / s) * -(1 / s ^ 2))
        (w ^ 4 * Q.derivative.derivative.eval w + 2 * w ^ 3 * Q.derivative.eval w) (1 / w) := by
      have ha := (Q.derivative.hasDerivAt (1 / (1 / w))).comp (1 / w) (hdiv _ hs0)
      have hb : HasDerivAt (fun s : ℂ => -(1 / s ^ 2)) (2 * w ^ 3) (1 / w) := by
        have := ((hasDerivAt_pow 2 (1 / w)).inv (pow_ne_zero 2 hs0)).neg
        simp only [← one_div] at this
        refine (this.congr_deriv ?_)
        simp
        field_simp
      refine (ha.mul hb).congr_deriv ?_
      simp only [Function.comp_apply, hww]
      field_simp
    have h0 : deriv φ (1 / w) = -(w ^ 2 * Q.derivative.eval w) := by
      rw [(hφ' _ hs0).deriv, hww]
      field_simp
    rw [logDeriv_apply, (hφ'' _ hs0).deriv_eq, hd2.deriv, h0]
    simp only [hφ, hww, derivative_mul, derivative_X_pow, eval_add, eval_mul, eval_pow, eval_X]
    simp
    field_simp
    ring
  rw [markPowerSum, ← hc, h3, h2]
  have h4 : (∮ s in C(0, ρ), φ s ^ m * logDeriv (deriv φ) s) = 2 * Real.pi * Complex.I *
      residue (fun s => φ s ^ m * logDeriv (deriv φ) s) 0 := hρ.2
  rw [h4, mul_neg, ← mul_assoc, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, one_mul]

/-- A locally uniformly convergent family at moving points. -/
theorem tendsto_apply_of_tendstoLocallyUniformlyOn {ι κ : Type*} {l : Filter ι} {p : Filter κ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hF : TendstoLocallyUniformlyOn F f l U)
    (hU : IsOpen U) (hf : ContinuousOn f U) {a : κ → ι} (ha : Tendsto a p l) {z : κ → ℂ} {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) (hz : Tendsto z p (𝓝 z₀)) : Tendsto (fun y => F (a y) (z y)) p (𝓝 (f z₀)) :=
  tendsto_comp_of_locally_uniform_limit (F := fun y => F (a y)) (hf.continuousAt (hU.mem_nhds hz₀))
    hz fun v hv => by
      obtain ⟨t, ht, h⟩ := hF v hv z₀ hz₀
      exact ⟨t, hU.nhdsWithin_eq hz₀ ▸ ht, ha.eventually h⟩

/-- Functions that converge at moving points to a continuous function converge locally
uniformly. -/
theorem tendstoLocallyUniformlyOn_of_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {U : Set ℂ} (hf : ContinuousOn f U)
    (hF : ∀ s ∈ U, Tendsto (fun y : ι × ℂ => F y.1 y.2) (l ×ˢ 𝓝 s) (𝓝 (f s))) :
    TendstoLocallyUniformlyOn F f l U :=
  tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun s hs =>
    (Tendsto.prodMk_nhds ((hf s hs).tendsto.comp tendsto_snd) ((hF s hs).mono_left
      (Filter.prod_mono le_rfl nhdsWithin_le_nhds))).mono_right (nhds_le_uniformity _)

/-- Circle integrals of functions that converge at moving points converge. -/
theorem tendsto_circleIntegral {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hF : ∀ s ∈ sphere (0 : ℂ) ρ,
      Tendsto (fun y : ι × ℂ => F y.1 y.2) (l ×ˢ 𝓝 s) (𝓝 (f s)))
    (hf : ContinuousOn f (sphere 0 ρ)) (hFc : ∀ᶠ a in l, ContinuousOn (F a) (sphere 0 ρ)) :
    Tendsto (fun a => ∮ s in C(0, ρ), F a s) l (𝓝 (∮ s in C(0, ρ), f s)) := by
  have hu : TendstoUniformlyOn F f l (sphere 0 ρ) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 ρ)).1
      (tendstoLocallyUniformlyOn_of_tendsto hf hF)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := exists_pos_mul_lt hε (2 * Real.pi * ρ)
  filter_upwards [hFc, Metric.tendstoUniformlyOn_iff.1 hu η hη] with a ha hd
  rw [dist_eq_norm, ← circleIntegral.integral_sub (ha.circleIntegrable hρ) (hf.circleIntegrable hρ)]
  refine (circleIntegral.norm_integral_le_of_norm_le_const hρ fun s hs => ?_).trans_lt hηε
  rw [← dist_eq_norm, dist_comm]
  exact (hd s hs).le

/-- The derivative of `s ^ (-d) G s` times `s ^ (d + 1)`. -/
def poleDeriv (d : ℕ) (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  s * deriv G s - d * G s

/-- The derivative of `s ^ (-d) G s`. -/
theorem hasDerivAt_inv_pow_mul {d : ℕ} {G : ℂ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hG : DifferentiableAt ℂ G s) :
    HasDerivAt (fun s => (s ^ d)⁻¹ * G s) ((s ^ (d + 1))⁻¹ * poleDeriv d G s) s := by
  refine (((hasDerivAt_pow d s).inv (pow_ne_zero d hs)).mul hG.hasDerivAt).congr_deriv ?_
  rw [poleDeriv]
  rcases d with _ | d
  · simp [hs]
  · simp only [Nat.add_sub_cancel, Pi.inv_apply]
    field_simp
    ring

/-- The integrand of `markPowerSum` for `φ s = s ^ (-d) G s`. -/
def poleIntegrand (m d : ℕ) (G : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((s ^ d)⁻¹ * G s) ^ m *
    (((1 - d) * deriv G s + s * deriv (deriv G) s) / poleDeriv d G s - (d + 1) / s)

/-- The contribution of a mark as an integral over a fixed circle. -/
theorem markPowerSum_eq_circleIntegral {d : ℕ} {δ ρ : ℝ} (hρ : 0 < ρ) (hρδ : ρ < δ) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball 0 δ)) (h0 : ∀ s ∈ closedBall 0 ρ, poleDeriv d G s ≠ 0)
    (m : ℕ) : ContinuousOn (poleIntegrand m d G) (sphere 0 ρ) ∧
      markPowerSum m (fun s => (s ^ d)⁻¹ * G s) =
        -((2 * Real.pi * Complex.I)⁻¹ * ∮ s in C(0, ρ), poleIntegrand m d G s) := by
  have hV : IsOpen (ball (0 : ℂ) δ ∩ {0}ᶜ) := isOpen_ball.inter isOpen_compl_singleton
  have hG' := hG.deriv isOpen_ball
  have hG'' := hG'.deriv isOpen_ball
  have hH : DifferentiableOn ℂ (poleDeriv d G) (ball 0 δ) :=
    (differentiableOn_id.mul hG').sub (hG.const_mul (d : ℂ))
  have hU := (hH.mono (inter_subset_left (t := {(0 : ℂ)}ᶜ))).continuousOn.isOpen_inter_preimage hV
    isOpen_compl_singleton (t := {(0 : ℂ)}ᶜ)
  have hsub : (ball (0 : ℂ) δ ∩ {0}ᶜ) ∩ poleDeriv d G ⁻¹' {0}ᶜ ⊆ ball 0 δ :=
    inter_subset_left.trans inter_subset_left
  have hθ : DifferentiableOn ℂ (poleIntegrand m d G)
      ((ball (0 : ℂ) δ ∩ {0}ᶜ) ∩ poleDeriv d G ⁻¹' {0}ᶜ) := by
    refine ((DifferentiableOn.mul (DifferentiableOn.inv (by fun_prop) fun s hs =>
      pow_ne_zero d hs.1.2) (hG.mono hsub)).pow m).mul (DifferentiableOn.sub
        (DifferentiableOn.div (((hG'.const_mul _).add (differentiableOn_id.mul hG'')).mono hsub)
          (hH.mono hsub) fun s hs => hs.2)
        (DifferentiableOn.div (by fun_prop) differentiableOn_id fun s hs => hs.1.2))
  have hK : ∀ r : ℝ, 0 < r → closedBall (0 : ℂ) ρ \ ball 0 r ⊆
      (ball (0 : ℂ) δ ∩ {0}ᶜ) ∩ poleDeriv d G ⁻¹' {0}ᶜ := fun r hr s hs =>
    ⟨⟨closedBall_subset_ball hρδ hs.1, fun h => hs.2 (h ▸ mem_ball_self hr)⟩, h0 s hs.1⟩
  refine ⟨hθ.continuousOn.mono ((sphere_subset_annulus le_rfl (Or.inl rfl)).trans (hK ρ hρ)), ?_⟩
  rw [markPowerSum, neg_inj]
  refine HasCircleResidue.residue_eq (HasCircleResidue.congr (f := poleIntegrand m d G) ?_ ?_)
  · filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    refine ⟨(hθ.continuousOn.mono ((sphere_subset_annulus hr.2.le (Or.inl rfl)).trans
      (hK r hr.1))).circleIntegrable hr.1.le, ?_⟩
    rw [← circleIntegral_eq_of_annulus hr.1.le hr.2.le hU (hK r hr.1) hθ, ← mul_assoc,
      mul_inv_cancel₀ Complex.two_pi_I_ne_zero, one_mul]
  · filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hρ)),
      self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    have hsδ : s ∈ ball (0 : ℂ) δ := ball_subset_ball hρδ.le hs
    have hev : deriv (fun s => (s ^ d)⁻¹ * G s) =ᶠ[𝓝 s]
        fun s => (s ^ (d + 1))⁻¹ * poleDeriv d G s := by
      filter_upwards [hV.mem_nhds ⟨hsδ, hs0⟩] with t ht
      exact (hasDerivAt_inv_pow_mul ht.2 (hG.differentiableAt (isOpen_ball.mem_nhds ht.1))).deriv
    have hHd := hH.differentiableAt (isOpen_ball.mem_nhds hsδ)
    have hH' : deriv (poleDeriv d G) s = (1 - d) * deriv G s + s * deriv (deriv G) s := by
      have h1 := (((hasDerivAt_id s).mul (hG'.differentiableAt
        (isOpen_ball.mem_nhds hsδ)).hasDerivAt).sub ((hG.differentiableAt
          (isOpen_ball.mem_nhds hsδ)).hasDerivAt.const_mul (d : ℂ)))
      exact h1.deriv.trans (by simp; ring)
    have hHs := h0 s (ball_subset_closedBall hs)
    rw [poleIntegrand, logDeriv_apply, hev.deriv_eq, (hasDerivAt_inv_pow_mul hs0 hHd).deriv,
      hev.self_of_nhds, ← hH', poleDeriv]
    congr 1
    push_cast
    field_simp
    ring

/-- **Continuity of the contribution of a mark**: for `φ s = s ^ (-d) G s` it is continuous in
`G`. -/
theorem tendsto_markPowerSum {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    {G : ι → ℂ → ℂ} {G₀ : ℂ → ℂ} (hG : ∀ᶠ a in l, DifferentiableOn ℂ (G a) (ball 0 δ))
    (hG₀ : DifferentiableOn ℂ G₀ (ball 0 δ)) (hlim : TendstoLocallyUniformlyOn G G₀ l (ball 0 δ))
    (h0 : G₀ 0 ≠ 0) (m : ℕ) :
    Tendsto (fun a => markPowerSum m fun s => (s ^ d)⁻¹ * G a s) l
      (𝓝 (markPowerSum m fun s => (s ^ d)⁻¹ * G₀ s)) := by
  have hcont := fun {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) δ)) => hf.continuousOn
  have hG₀' := hG₀.deriv isOpen_ball
  have hG' : ∀ᶠ a in l, DifferentiableOn ℂ (deriv (G a)) (ball 0 δ) :=
    hG.mono fun a ha => ha.deriv isOpen_ball
  have hlim' : TendstoLocallyUniformlyOn (fun a => deriv (G a)) (deriv G₀) l (ball 0 δ) :=
    hlim.deriv hG isOpen_ball
  have hlim'' : TendstoLocallyUniformlyOn (fun a => deriv (deriv (G a))) (deriv (deriv G₀)) l
      (ball 0 δ) := hlim'.deriv hG' isOpen_ball
  -- convergence at moving points
  have hH : ∀ s ∈ ball (0 : ℂ) δ, Tendsto (fun y : ι × ℂ => poleDeriv d (G y.1) y.2) (l ×ˢ 𝓝 s)
      (𝓝 (poleDeriv d G₀ s)) := fun s hs =>
    (tendsto_snd.mul (tendsto_apply_of_tendstoLocallyUniformlyOn hlim' isOpen_ball
      (hcont hG₀') tendsto_fst hs tendsto_snd)).sub
      ((tendsto_apply_of_tendstoLocallyUniformlyOn hlim isOpen_ball (hcont hG₀) tendsto_fst hs
        tendsto_snd).const_mul _)
  have h00 : poleDeriv d G₀ 0 ≠ 0 := by
    simp [poleDeriv, h0, hd.ne']
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1
    ((hH 0 (mem_ball_self hδ)).eventually_ne h00)
  have hB₀ : ∀ᶠ s in 𝓝 (0 : ℂ), poleDeriv d G₀ s ≠ 0 := by
    have hc : ContinuousAt (poleDeriv d G₀) 0 :=
      ((continuousOn_id.mul (hcont hG₀')).sub (continuousOn_const.mul (hcont hG₀))).continuousAt
        (isOpen_ball.mem_nhds (mem_ball_self hδ))
    exact hc.eventually_ne h00
  obtain ⟨ρ, hρ, hρB⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hB.and hB₀).and (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  have hρδ : ρ < δ := by
    have := (hρB (mem_closedBall_zero_iff.2 (by simp [abs_of_pos hρ]) :
      (ρ : ℂ) ∈ closedBall 0 ρ)).2
    simpa [abs_of_pos hρ] using this
  obtain ⟨hc₀, he₀⟩ := markPowerSum_eq_circleIntegral hρ hρδ hG₀ (fun s hs => (hρB hs).1.2) m
  have hev := (hA.and hG).mono fun a ha =>
    markPowerSum_eq_circleIntegral hρ hρδ ha.2 (fun s hs => hAB ha.1 (hρB hs).1.1) m
  rw [he₀]
  refine Tendsto.congr' (hev.mono fun a ha => ha.2.symm) ((tendsto_circleIntegral hρ.le
    (fun s hs => ?_) hc₀ (hev.mono fun a ha => ha.1)).const_mul _).neg
  have hsB := hρB (sphere_subset_closedBall hs)
  have hs0 : s ≠ 0 := norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 hs).trans_ne hρ.ne')
  have hs' := (tendsto_snd : Tendsto Prod.snd (l ×ˢ 𝓝 s) (𝓝 s))
  have h1 := tendsto_apply_of_tendstoLocallyUniformlyOn hlim isOpen_ball (hcont hG₀)
    (tendsto_fst (g := 𝓝 s)) hsB.2 tendsto_snd
  have h2 := tendsto_apply_of_tendstoLocallyUniformlyOn hlim' isOpen_ball (hcont hG₀')
    (tendsto_fst (g := 𝓝 s)) hsB.2 tendsto_snd
  have h3 := tendsto_apply_of_tendstoLocallyUniformlyOn hlim'' isOpen_ball
    (hcont (hG₀'.deriv isOpen_ball)) (tendsto_fst (g := 𝓝 s)) hsB.2 tendsto_snd
  exact ((((hs'.pow d).inv₀ (pow_ne_zero d hs0)).mul h1).pow m).mul
    ((((h2.const_mul _).add (hs'.mul h3)).div (hH s hsB.2) hsB.1.2).sub
      (tendsto_const_nhds.div hs' hs0))

/-- The factor `G` of `Q (1 / (s k (u s))) + h (u s) = s ^ (-d) G s`. -/
def polarFactor (d : ℕ) (Q : ℂ[X]) (u : ℂ) (k h : ℂ → ℂ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), Q.coeff j * (s ^ (d - j) * (k (u * s))⁻¹ ^ j) + s ^ d * h (u * s)

/-- The factor splits off. -/
theorem inv_pow_mul_polarFactor {d : ℕ} {Q : ℂ[X]} (hQ : Q.natDegree = d) (u : ℂ) (k h : ℂ → ℂ)
    {s : ℂ} (hs : s ≠ 0) :
    (s ^ d)⁻¹ * polarFactor d Q u k h s = Q.eval (1 / (s * k (u * s))) + h (u * s) := by
  rw [polarFactor, eval_eq_sum_range, hQ, mul_add, inv_mul_cancel_left₀ (pow_ne_zero d hs),
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjd : j ≤ d := Finset.mem_range_succ_iff.1 hj
  rw [pow_sub₀ _ hs hjd, one_div, mul_inv, mul_pow, inv_pow s]
  have : s ^ d ≠ 0 := pow_ne_zero d hs
  field_simp

/-- **Continuity of the contribution of a mark** in the polynomial, the number `u`, the coordinate
`ζ ↦ ζ k ζ` and the holomorphic part. -/
theorem tendsto_markPowerSum_polar {ι : Type*} {l : Filter ι} {d : ℕ} (hd : 0 < d) {δ : ℝ}
    (hδ : 0 < δ) {Q : ι → ℂ[X]} {Q₀ : ℂ[X]} (hQ : ∀ᶠ a in l, (Q a).natDegree = d)
    (hQ₀ : Q₀.Monic ∧ Q₀.natDegree = d)
    (hcoeff : ∀ j, Tendsto (fun a => (Q a).coeff j) l (𝓝 (Q₀.coeff j))) {u : ι → ℂ} {u₀ : ℂ}
    (hu : Tendsto u l (𝓝 u₀)) {k h : ι → ℂ → ℂ} {k₀ h₀ : ℂ → ℂ}
    (hk : ∀ᶠ a in l, DifferentiableOn ℂ (k a) (ball 0 δ)) (hk₀ : DifferentiableOn ℂ k₀ (ball 0 δ))
    (hklim : TendstoLocallyUniformlyOn k k₀ l (ball 0 δ)) (hk0 : k₀ 0 ≠ 0)
    (hh : ∀ᶠ a in l, DifferentiableOn ℂ (h a) (ball 0 δ)) (hh₀ : DifferentiableOn ℂ h₀ (ball 0 δ))
    (hhlim : TendstoLocallyUniformlyOn h h₀ l (ball 0 δ)) (m : ℕ) :
    Tendsto (fun a => markPowerSum m fun s => (Q a).eval (1 / (s * k a (u a * s))) + h a (u a * s))
      l (𝓝 (markPowerSum m fun s => Q₀.eval (1 / (s * k₀ (u₀ * s))) + h₀ (u₀ * s))) := by
  -- a small disc
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1
    ((tendsto_apply_of_tendstoLocallyUniformlyOn hklim isOpen_ball hk₀.continuousOn
      (tendsto_fst (g := 𝓝 0)) (mem_ball_self hδ) tendsto_snd).eventually_ne hk0)
  obtain ⟨ε, hε, hεB⟩ := Metric.nhds_basis_ball.mem_iff.1 ((hB.and
    ((hk₀.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))).eventually_ne
      hk0)).and (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  set M := ‖u₀‖ + 1
  have hM : 0 < M := by positivity
  have hball : ∀ v : ℂ, ‖v‖ ≤ M → ∀ s ∈ ball (0 : ℂ) (ε / M), v * s ∈ ball (0 : ℂ) ε := by
    intro v hv s hs
    rw [mem_ball_zero_iff] at hs ⊢
    rw [norm_mul]
    calc ‖v‖ * ‖s‖ ≤ M * ‖s‖ := by gcongr
      _ < M * (ε / M) := by gcongr
      _ = ε := mul_div_cancel₀ ε hM.ne'
  have hu₀ : ‖u₀‖ ≤ M := (lt_add_one _).le
  have huM : ∀ᶠ a in l, ‖u a‖ ≤ M := (hu.norm.eventually_lt_const (lt_add_one _)).mono
    fun a ha => ha.le
  have hdiff : ∀ (P : ℂ[X]) (v : ℂ) (κ η : ℂ → ℂ), ‖v‖ ≤ M → DifferentiableOn ℂ κ (ball 0 δ) →
      DifferentiableOn ℂ η (ball 0 δ) → (∀ ζ ∈ ball (0 : ℂ) ε, κ ζ ≠ 0) →
      DifferentiableOn ℂ (polarFactor d P v κ η) (ball 0 (ε / M)) := by
    intro P v κ η hv hκ hη h0
    have hmaps : MapsTo (fun s => v * s) (ball (0 : ℂ) (ε / M)) (ball 0 δ) := fun s hs =>
      (hεB (hball v hv s hs)).2
    have h1 : DifferentiableOn ℂ (fun s => κ (v * s)) (ball 0 (ε / M)) :=
      hκ.comp (by fun_prop) hmaps
    have h2 : DifferentiableOn ℂ (fun s => η (v * s)) (ball 0 (ε / M)) :=
      hη.comp (by fun_prop) hmaps
    exact (DifferentiableOn.fun_sum fun j _ => (DifferentiableOn.mul (by fun_prop)
      ((h1.inv fun s hs => h0 _ (hball v hv s hs)).pow j)).const_mul _).add
      (DifferentiableOn.mul (by fun_prop) h2)
  have hd₀ := hdiff Q₀ u₀ k₀ h₀ hu₀ hk₀ hh₀ fun ζ hζ => (hεB hζ).1.2
  have hlim := tendsto_markPowerSum (l := l) hd (div_pos hε hM)
    (G := fun a => polarFactor d (Q a) (u a) (k a) (h a)) (G₀ := polarFactor d Q₀ u₀ k₀ h₀)
    (by
      filter_upwards [huM, hk, hh, hA] with a h1 h2 h3 h4
      exact hdiff _ _ _ _ h1 h2 h3 fun ζ hζ => hAB h4 (hεB hζ).1.1) hd₀
    (tendstoLocallyUniformlyOn_of_tendsto hd₀.continuousOn fun s hs => ?_) ?_ m
  · have hcongr : ∀ (P : ℂ[X]) (v : ℂ) (κ η : ℂ → ℂ), P.natDegree = d →
        markPowerSum m (fun s => (s ^ d)⁻¹ * polarFactor d P v κ η s) =
          markPowerSum m fun s => P.eval (1 / (s * κ (v * s))) + η (v * s) :=
      fun P v κ η hP => markPowerSum_congr (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
        exact inv_pow_mul_polarFactor hP v κ η hs) m
    rw [hcongr Q₀ u₀ k₀ h₀ hQ₀.2] at hlim
    exact hlim.congr' (hQ.mono fun a ha => hcongr _ _ _ _ ha)
  · have hs' := hεB (hball u₀ hu₀ s hs)
    have hus : Tendsto (fun y : ι × ℂ => u y.1 * y.2) (l ×ˢ 𝓝 s) (𝓝 (u₀ * s)) :=
      (hu.comp tendsto_fst).mul tendsto_snd
    have h1 := tendsto_apply_of_tendstoLocallyUniformlyOn hklim isOpen_ball hk₀.continuousOn
      (tendsto_fst (g := 𝓝 s)) hs'.2 hus
    have h2 := tendsto_apply_of_tendstoLocallyUniformlyOn hhlim isOpen_ball hh₀.continuousOn
      (tendsto_fst (g := 𝓝 s)) hs'.2 hus
    exact (tendsto_finsetSum _ fun j _ => ((hcoeff j).comp tendsto_fst).mul
      ((tendsto_snd.pow _).mul ((h1.inv₀ hs'.1.2).pow j))).add ((tendsto_snd.pow d).mul h2)
  · rw [polarFactor, Finset.sum_eq_single_of_mem d (by simp) fun j hj hjd => by
      rw [zero_pow (by have := Finset.mem_range_succ_iff.1 hj; omega)]
      simp]
    have hc : Q₀.coeff d = 1 := hQ₀.2 ▸ hQ₀.1.coeff_natDegree
    simp [hc, hk0, hd.ne']

end GromovWitten

/-
Families of Cauchy-Riemann problems with one end, and their bounds.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndWeight
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignCalculus
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearOperators

/-!
# Bounds of families

The problems of a smooth family with a static end are admissible operators in the weighted spaces of
the half plane, with one bound for all times of a compact set.  A single problem is a family that
does not change.

## Main definitions

* `KnotContact.EndFamily.const`, `KnotContact.EndFamily.comp`: constant families, and other times.

## Main results

* `KnotContact.EndFamily.exists_form`: the equations as sums of linear functions of values.
* `KnotContact.EndFamily.exists_isAdmissible`: the bounds.
-/

open MeasureTheory Set Filter Topology Bornology Asymptotics
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight area scale)

/-- Linear maps that are injective and depend continuously on a point of a compact set are bounded
below together. -/
theorem exists_norm_le_of_injective {Y E F : Type*} [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set Y}
    (hK : IsCompact K) {L : Y → E →L[ℝ] F} (hL : ContinuousOn L K)
    (hi : ∀ y ∈ K, Function.Injective (L y)) : ∃ C : ℝ, ∀ y ∈ K, ∀ v, ‖v‖ ≤ C * ‖L y v‖ := by
  have := FiniteDimensional.proper_real E
  have hc : ContinuousOn (fun x : Y × E => ‖L x.1 x.2‖⁻¹) (K ×ˢ Metric.sphere (0 : E) 1) := by
    refine ContinuousOn.inv₀ ((hL.comp continuousOn_fst fun x hx => hx.1).clm_apply
      continuousOn_snd).norm fun x hx => norm_ne_zero_iff.2 fun h => ?_
    have h1 := hi x.1 hx.1 (h.trans (map_zero _).symm)
    simp [h1] at hx
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hc
  refine ⟨C, fun y hy v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h1 : ‖L y (‖v‖⁻¹ • v)‖⁻¹ ≤ C :=
    (le_abs_self _).trans (hC (y, ‖v‖⁻¹ • v) ⟨hy, by simp [norm_smul, hv'.ne']⟩)
  have h2 : 0 < ‖L y v‖ := norm_pos_iff.2 fun h => hv (hi y hy (h.trans (map_zero _).symm))
  rw [map_smul, norm_smul, norm_inv, norm_norm, mul_inv, inv_inv, ← div_eq_mul_inv,
    div_le_iff₀ h2] at h1
  exact h1

/-- A totally real frame gives a basis of the complex vectors. -/
theorem injective_frame_add {F : (Fin 3 → ℝ) →L[ℝ] Vec}
    (h : LinearIndependent ℂ fun i => F (Pi.single i 1)) :
    Function.Injective (F.coprod (Complex.I • F)) := by
  have h1 : ∀ a : Fin 3 → ℝ, F a = ∑ i, (a i : ℂ) • F (Pi.single i 1) := fun a => by
    conv_lhs => rw [← Finset.univ_sum_single a]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (a i), ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul, mul_one]
    exact (Complex.coe_smul (a i) _).symm
  refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ hab => ?_
  have h2 := Fintype.linearIndependent_iff.1 h (fun i => (a i : ℂ) + Complex.I * b i) (by
    rw [ContinuousLinearMap.coprod_apply, smul_apply, h1 a, h1 b, Finset.smul_sum,
      ← Finset.sum_add_distrib] at hab
    simpa only [add_smul, mul_smul] using hab)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa using congrArg Complex.re (h2 i)
  · simpa using congrArg Complex.im (h2 i)

theorem IsTameFrame.mono {X : Finset ℂ} {C C' : ℝ} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    (h : IsTameFrame X C F) (hC : C ≤ C') : IsTameFrame X C' F :=
  ⟨h.contDiffOn, fun s hs => (h.norm_le s hs).trans hC, fun s hs => (h.norm_deriv_le s hs).trans hC,
    fun s hs a b => (h.le_norm s hs a b).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

/-- The scale of one marked point. -/
theorem scale_singleton (a z : ℂ) : scale {a} z = ‖z - a‖ := by
  simp [scale, ScaledHalfPlane.density]

theorem isMarking_neg_I : IsMarking {-Complex.I} :=
  ⟨Finset.singleton_nonempty _, by simp⟩

theorem notMem_neg_I {z : ℂ} (hz : z ∈ upperHalf) : z ∉ ({-Complex.I} : Finset ℂ) := fun h => by
  rw [Finset.mem_singleton.1 h] at hz
  norm_num [upperHalf] at hz

/-- Sums of the sizes of the coefficients of an equation are at most those of its parts. -/
theorem sum_norm_finsetSum_le {V ι : Type*} [NormedAddCommGroup V] {c : ℂ → ℝ} (hc : ∀ z, 0 ≤ c z)
    (s : Finset ι) (g : ι → ℂ →₀ V) :
    ((∑ k ∈ s, g k).sum fun z ℓ => ‖ℓ‖ / c z) ≤ ∑ k ∈ s, (g k).sum fun z ℓ => ‖ℓ‖ / c z := by
  classical
  have h2 : ∀ f g : ℂ →₀ V, ((f + g).sum fun z ℓ => ‖ℓ‖ / c z) ≤
      (f.sum fun z ℓ => ‖ℓ‖ / c z) + g.sum fun z ℓ => ‖ℓ‖ / c z := fun f g => by
    have h3 := fun (h : ℂ →₀ V) (hh : h.support ⊆ f.support ∪ g.support) =>
      Finsupp.sum_of_support_subset h hh (fun z ℓ => ‖ℓ‖ / c z) (fun z _ => by simp)
    rw [h3 _ Finsupp.support_add, h3 f Finset.subset_union_left, h3 g Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le _ _) (hc z)
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h2 _ _).trans (add_le_add le_rfl ih)

/-- Bounded maps that vanish beyond the radius `ρ` are bounded in the weighted spaces. -/
theorem exists_eLpNorm_smul_le (ρ δ : ℝ) : ∃ A : ℝ, ∀ (u : ℂ → Vec) (B : ℝ), 0 ≤ B →
    (∀ z ∈ upperHalf, ‖u z‖ ≤ B) → (∀ z ∈ upperHalf, ρ ≤ ‖z‖ → u z = 0) →
      eLpNorm (fun z => scale {-Complex.I} z • u z) 4
        (area {-Complex.I} (endWeight {-Complex.I} δ 0)) ≤ ENNReal.ofReal (A * B) := by
  set g : ℂ → ℝ := fun z => (|ρ| + 1) * max 0 (|ρ| + 1 - ‖z‖) with hg
  have hgm : MemLp g 4 (area {-Complex.I} (endWeight {-Complex.I} δ 0)) := by
    refine Gluing.memLp_endWeight isMarking_neg_I (by fun_prop : Continuous g).continuousOn
      (fun a ha => ?_) ⟨|δ| + 1, by linarith [neg_le_abs δ], ?_⟩
    · exact absurd (congrArg Complex.im (Finset.mem_singleton.1 ha)) (by simp)
    · refine (isBigO_zero _ _).congr' ?_ .rfl
      filter_upwards [mem_inf_of_left
        (tendsto_norm_cobounded_atTop.eventually_ge_atTop (|ρ| + 1))] with z hz
      have hz' : |ρ| + 1 ≤ ‖z‖ := hz
      rw [hg]
      simp [max_eq_left (sub_nonpos.2 hz')]
  refine ⟨(eLpNorm g 4 (area {-Complex.I} (endWeight {-Complex.I} δ 0))).toReal,
    fun u B hB hu hfar => ?_⟩
  rw [mul_comm, ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal hgm.2.ne]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul ((withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem ScaledHalfPlane.measurableSet_upperHalf).mono fun z hz => ?_)) _
  rcases le_total ‖z‖ |ρ| with hzρ | hzρ
  · have h3 : 1 ≤ max 0 (|ρ| + 1 - ‖z‖) := le_max_of_le_right (by linarith)
    have h4 : scale {-Complex.I} z ≤ |ρ| + 1 := by
      rw [scale_singleton, sub_neg_eq_add]
      exact (norm_add_le _ _).trans (by rw [Complex.norm_I]; linarith)
    have h5 : 0 ≤ scale {-Complex.I} z := inv_nonneg.2 (Real.sqrt_nonneg _)
    rw [norm_smul, Real.norm_of_nonneg h5, hg, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul (hu z hz) (h4.trans (le_mul_of_one_le_right (by positivity) h3)) h5 hB
  · rw [hfar z hz ((le_abs_self ρ).trans hzρ), smul_zero, norm_zero]
    positivity

/-- The value of a sum of linear functions of values at points. -/
theorem sum_sum_single {ι : Type*} [Fintype ι] (z : ι → ℂ) (l : ι → Vec →L[ℝ] ℝ) (ξ : ℂ → Vec) :
    ((∑ k, Finsupp.single (z k) (l k)).sum fun z ℓ => ℓ (ξ z)) = ∑ k, l k (ξ (z k)) := by
  rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
  exact Finset.sum_congr rfl fun k _ => Finsupp.sum_single_index
    (h := fun (z : ℂ) (ℓ : Vec →L[ℝ] ℝ) => ℓ (ξ z)) rfl

/-- An equation determines the linear functions of values. -/
theorem finsupp_eq_of_sum_eq {f g : ℂ →₀ (Vec →L[ℝ] ℝ)}
    (h : ∀ ξ : ℂ → Vec, (f.sum fun z ℓ => ℓ (ξ z)) = g.sum fun z ℓ => ℓ (ξ z)) : f = g := by
  classical
  refine Finsupp.ext fun z => ContinuousLinearMap.ext fun v => ?_
  have h1 : ∀ f : ℂ →₀ (Vec →L[ℝ] ℝ),
      (f.sum fun w ℓ => ℓ ((Pi.single z v : ℂ → Vec) w)) = f z v := fun f => by
    rw [Finsupp.sum, Finset.sum_eq_single z (fun w _ hw => by rw [Pi.single_eq_of_ne hw, map_zero])
      fun hz => by rw [Finsupp.notMem_support_iff.1 hz, zero_apply], Pi.single_eq_same]
  rw [← h1, ← h1, h]

namespace EndFamily

variable {top : EndOperator}

/-- A problem as a family that does not change. -/
def const (E : EndProblem) (hE : E.IsOver top)
    (hi : ∀ j, E.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hfar : ∃ R : ℝ, ∀ j, ∀ z ∈ upperHalf, R ≤ ‖z‖ → E.image j z = 0)
    (hf : ∀ i, E.form i ∈ discForms (Fin.elim0 : Fin 0 → ℝ)) : EndFamily top where
  unknowns := E.unknowns
  equations := E.equations
  frame _ := E.frame
  potential _ := E.potential
  image _ := E.image
  form _ := E.form
  radius := max hE.eq_top.choose hfar.choose
  contDiff_frame := hE.contDiff_frame.comp contDiff_snd
  totallyReal _ := hE.totallyReal
  contDiffOn_potential := hE.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2
  continuousOn_image j :=
    (puncturedHalf_elim0 ▸ (hi j).2.1).continuousOn.comp continuousOn_snd fun _ h => h.2
  isContinuousForm i := isContinuousForm_const (hf i)
  frame_far _ s hs := hE.eq_top.choose_spec.1 s ((le_max_left _ _).trans hs)
  potential_far _ z hz h := hE.eq_top.choose_spec.2 z hz ((le_max_left _ _).trans h)
  image_far _ j z hz h := hfar.choose_spec j z hz ((le_max_right _ _).trans h)

/-- A family at other times. -/
def comp (Z : EndFamily top) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) : EndFamily top where
  unknowns := Z.unknowns
  equations := Z.equations
  frame t := Z.frame (φ t)
  potential t := Z.potential (φ t)
  image t := Z.image (φ t)
  form t := Z.form (φ t)
  radius := Z.radius
  contDiff_frame := Z.contDiff_frame.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd)
  totallyReal t := Z.totallyReal (φ t)
  contDiffOn_potential := Z.contDiffOn_potential.comp
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h => ⟨mem_univ _, h.2⟩
  continuousOn_image j := (Z.continuousOn_image j).comp
    ((hφ.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun _ h => ⟨mem_univ _, h.2⟩
  isContinuousForm i := by
    obtain ⟨N, z, l, h, h'⟩ := Z.isContinuousForm i
    exact ⟨N, fun k t => z k (φ t), fun k t => l k (φ t), fun k => ⟨(h k).1.comp hφ.continuous,
      (h k).2.1.comp hφ.continuous, fun t => (h k).2.2 _⟩, fun t => h' _⟩
  frame_far t := Z.frame_far (φ t)
  potential_far t := Z.potential_far (φ t)
  image_far t := Z.image_far (φ t)

variable (Z : EndFamily top)

/-- The equations of a family as sums of linear functions of values at points. -/
theorem exists_form : ∃ f : ℝ → Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ),
    (∀ t i ξ, Z.form t i ξ = (f t i).sum fun z ℓ => ℓ (ξ z)) ∧
      ∀ i, ∃ (N : ℕ) (z : Fin N → ℝ → ℂ) (l : Fin N → ℝ → Vec →L[ℝ] ℝ),
        (∀ k, Continuous (z k) ∧ Continuous (l k) ∧ ∀ t, z k t ∈ upperHalf) ∧
          ∀ t, f t i = ∑ k, Finsupp.single (z k t) (l k t) := by
  choose N z l h using Z.isContinuousForm
  refine ⟨fun t i => ∑ k, Finsupp.single (z i k t) (l i k t), fun t i ξ => ?_,
    fun i => ⟨N i, z i, l i, (h i).1, fun _ => rfl⟩⟩
  exact ((h i).2 t ξ).trans (sum_sum_single _ _ _).symm

/-- Far out the boundary condition of a family is constant. -/
theorem frame_eq_frame {R ρ : ℝ} (h : top.IsStatic R) (hρ : max Z.radius R ≤ ρ) (t s : ℝ) :
    Z.frame t s = Z.frame t (max (-ρ) (min s ρ)) := by
  have hR := (le_max_right _ _).trans hρ
  have hr := (le_max_left _ _).trans hρ
  have hρ0 : 0 < ρ := h.1.trans_le hR
  rcases le_total ρ s with hs | hs
  · rw [min_eq_right hs, max_eq_right (by linarith), Z.frame_far t s (hr.trans (hs.trans
      (le_abs_self s))), Z.frame_far t ρ (hr.trans (le_abs_self ρ)), h.2.1 s (hR.trans hs),
      h.2.1 ρ hR]
  rw [min_eq_left hs]
  rcases le_total s (-ρ) with hs' | hs'
  · rw [max_eq_left hs', Z.frame_far t s (hr.trans (by linarith [neg_le_abs s])),
      Z.frame_far t (-ρ) (hr.trans (by rw [abs_neg]; exact le_abs_self ρ)),
      h.2.2.1 s (by linarith), h.2.2.1 (-ρ) (by linarith)]
  · rw [max_eq_right hs']

/-- The terms of order zero of a family are bounded at the scale. -/
theorem exists_norm_potential_le {R : ℝ} (h : top.IsStatic R) {K : Set ℝ} (hK : IsCompact K) :
    ∃ A : ℝ, ∀ t ∈ K, ∀ z ∈ upperHalf, (‖z‖ + 1) * ‖Z.potential t z‖ ≤ A := by
  set ρ := max (max Z.radius R) 1 with hρ
  have hρ1 : 1 ≤ ρ := le_max_right _ _
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hR : R ≤ ρ := (le_max_right _ _).trans (le_max_left _ _)
  have hr : Z.radius ≤ ρ := (le_max_left _ _).trans (le_max_left _ _)
  have hc : IsCompact (upperHalf ∩ Metric.closedBall (0 : ℂ) ρ) :=
    (isCompact_closedBall _ _).inter_left ScaledHalfPlane.isClosed_upperHalf
  obtain ⟨A, hA⟩ := (hK.prod hc).exists_bound_of_continuousOn
    (Z.contDiffOn_potential.continuousOn.mono (prod_mono (subset_univ _) inter_subset_left))
  refine ⟨(ρ + 1) * A, fun t ht z hz => ?_⟩
  rcases le_total ‖z‖ ρ with hzρ | hzρ
  · exact mul_le_mul (by linarith) (hA (t, z) ⟨ht, hz, mem_closedBall_zero_iff.2 hzρ⟩)
      (norm_nonneg _) (by positivity)
  have hz0 : 0 < ‖z‖ := hρ0.trans_le hzρ
  set c := ‖z‖ / ρ with hcdef
  have hc1 : 1 ≤ c := (one_le_div hρ0).2 hzρ
  have hc0 : 0 < c := one_pos.trans_le hc1
  set z' := (c : ℂ)⁻¹ * z with hz'
  have hz'm : z' ∈ upperHalf := by
    show 0 ≤ z'.im
    rw [hz', ← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_nonneg (by positivity) hz
  have hzn : ‖z'‖ = ρ := by
    rw [hz', norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc0.le, hcdef]
    field_simp
  have h1 := h.2.2.2 z' hz'm (hR.trans hzn.ge) c hc1
  have h2 : (c : ℂ) * z' = z := by
    rw [hz', mul_inv_cancel_left₀ (by exact_mod_cast hc0.ne')]
  rw [h2, ← Z.potential_far t z hz (hr.trans hzρ),
    ← Z.potential_far t z' hz'm (hr.trans hzn.ge)] at h1
  have h3 := hA (t, z') ⟨ht, hz'm, mem_closedBall_zero_iff.2 hzn.le⟩
  rw [← h1, norm_smul, Real.norm_of_nonneg hc0.le] at h3
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hcdef]
  have : (ρ + 1) * (‖z‖ / ρ) = ‖z‖ + ‖z‖ / ρ := by field_simp
  rw [this]
  exact add_le_add le_rfl hc1

/-- The derivative of the frames of a family depends continuously on the time. -/
theorem continuous_deriv_frame : Continuous fun x : ℝ × ℝ => deriv (Z.frame x.1) x.2 := by
  have hF := Z.contDiff_frame
  have h (t s : ℝ) : HasDerivAt (Z.frame t)
      (fderiv ℝ (fun x : ℝ × ℝ => Z.frame x.1 x.2) (t, s) (0, 1)) s :=
    ((hF.differentiable (by simp)) (t, s)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s t).prodMk (hasDerivAt_id s))
  simp only [fun x : ℝ × ℝ => (h x.1 x.2).deriv]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The frames of a family are tame, with one bound. -/
theorem exists_isTameFrame {R : ℝ} (h : top.IsStatic R) {K : Set ℝ} (hK : IsCompact K) :
    ∃ A, ∀ t ∈ K, IsTameFrame {-Complex.I} A (Z.frame t) := by
  set ρ := max Z.radius R with hρ
  have hρ0 : 0 < ρ := h.1.trans_le (le_max_right _ _)
  have hI : ∀ s : ℝ, max (-ρ) (min s ρ) ∈ Icc (-ρ) ρ := fun s =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hF := Z.contDiff_frame
  obtain ⟨A₁, hA₁⟩ := (hK.prod (isCompact_Icc (a := -ρ) (b := ρ))).exists_bound_of_continuousOn
    hF.continuous.continuousOn
  obtain ⟨A₂, hA₂⟩ := (hK.prod (isCompact_Icc (a := -ρ) (b := ρ))).exists_bound_of_continuousOn
    Z.continuous_deriv_frame.continuousOn
  have hL : Continuous fun x : ℝ × ℝ =>
      (Z.frame x.1 x.2).coprod (Complex.I • Z.frame x.1 x.2) := by
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (hF.continuous.clm_comp continuous_const).add
      ((hF.continuous.const_smul Complex.I).clm_comp continuous_const)
  obtain ⟨A₃, hA₃⟩ := exists_norm_le_of_injective (hK.prod (isCompact_Icc (a := -ρ) (b := ρ)))
    hL.continuousOn fun x _ => injective_frame_add (Z.totallyReal x.1 x.2)
  refine ⟨max A₁ (max ((ρ + 1) * A₂) A₃), fun t ht => ⟨?_, fun s _ => ?_, fun s _ => ?_,
    fun s _ a b => ?_⟩⟩
  · exact (hF.comp (contDiff_const.prodMk contDiff_id)).contDiffOn
  · rw [Z.frame_eq_frame h le_rfl]
    exact (hA₁ (t, _) ⟨ht, hI s⟩).trans (le_max_left _ _)
  · have hs : ‖(s : ℂ) - -Complex.I‖ ≤ |s| + 1 := by
      rw [sub_neg_eq_add]
      refine (norm_add_le _ _).trans_eq ?_
      rw [Complex.norm_real, Complex.norm_I, Real.norm_eq_abs]
    rw [scale_singleton]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    rcases le_or_gt |s| ρ with hsρ | hsρ
    · exact mul_le_mul (hs.trans (by linarith)) (hA₂ (t, s) ⟨ht, abs_le.1 hsρ⟩) (norm_nonneg _)
        (by positivity)
    · have h1 : Z.frame t =ᶠ[𝓝 s] fun _ => Z.frame t s := by
        rcases lt_abs.1 hsρ with h1 | h1
        · filter_upwards [lt_mem_nhds h1] with s' hs'
          rw [Z.frame_eq_frame h le_rfl t s', Z.frame_eq_frame h le_rfl t s, min_eq_right hs'.le,
            min_eq_right h1.le]
        · filter_upwards [gt_mem_nhds (lt_neg.1 h1)] with s' hs'
          rw [Z.frame_eq_frame h le_rfl t s', Z.frame_eq_frame h le_rfl t s,
            min_eq_left (by linarith), min_eq_left (by linarith), max_eq_left hs'.le,
            max_eq_left (by linarith)]
      rw [h1.deriv_eq, deriv_const, norm_zero, mul_zero]
      exact mul_nonneg (by positivity) ((norm_nonneg _).trans (hA₂ (t, 0) ⟨ht, by
        constructor <;> linarith⟩))
  · rw [Z.frame_eq_frame h le_rfl]
    have h1 := hA₃ (t, _) ⟨ht, hI s⟩ (a, b)
    exact (norm_fst_le (a, b)).trans (h1.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)))

/-- The equations of a family and their bounds. -/
theorem exists_form_le {f : ℝ → Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ t i ξ, Z.form t i ξ = (f t i).sum fun z ℓ => ℓ (ξ z)) {K : Set ℝ} (hK : IsCompact K)
    {w : ℂ → ℝ} (hw : ContinuousOn w upperHalf) (hw0 : ∀ z ∈ upperHalf, 0 < w z)
    (hw1 : ∀ z, 0 ≤ w z) :
    ∃ A : ℝ, ∀ t ∈ K, ∀ i, (∀ z ∈ (f t i).support, z ∈ upperHalf ∧ ‖z‖ ≤ A) ∧
      ((f t i).sum fun z ℓ => ‖ℓ‖ / w z) ≤ A := by
  obtain ⟨g, hg, hgN⟩ := Z.exists_form
  obtain rfl : f = g := funext fun t => funext fun i => finsupp_eq_of_sum_eq fun ξ =>
    (hf t i ξ).symm.trans (hg t i ξ)
  have h1 : ∀ i, ∃ A : ℝ, ∀ t ∈ K, (∀ z ∈ (f t i).support, z ∈ upperHalf ∧ ‖z‖ ≤ A) ∧
      ((f t i).sum fun z ℓ => ‖ℓ‖ / w z) ≤ A := fun i => by
    obtain ⟨N, z, l, h1, h2⟩ := hgN i
    have hc : ContinuousOn (fun t => (∑ k, ‖l k t‖ / w (z k t)) + ∑ k, ‖z k t‖) K :=
      (continuousOn_finsetSum _ fun k _ => (h1 k).2.1.norm.continuousOn.div
        ((hw.comp_continuous (h1 k).1 (h1 k).2.2).continuousOn)
          fun t _ => (hw0 _ ((h1 k).2.2 t)).ne').add
        (continuousOn_finsetSum _ fun k _ => (h1 k).1.norm.continuousOn)
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hc
    have h3 : ∀ t, 0 ≤ ∑ k, ‖l k t‖ / w (z k t) := fun t => Finset.sum_nonneg fun k _ =>
      div_nonneg (norm_nonneg _) (hw0 _ ((h1 k).2.2 t)).le
    have h4 : ∀ t, 0 ≤ ∑ k, ‖z k t‖ := fun t => Finset.sum_nonneg fun k _ => norm_nonneg _
    refine ⟨A, fun t ht => ⟨fun y hy => ?_, ?_⟩⟩
    · rw [h2] at hy
      obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hy)
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hk)]
      refine ⟨(h1 k).2.2 t, ?_⟩
      have h5 := Finset.single_le_sum (f := fun k => ‖z k t‖) (fun k _ => norm_nonneg _)
        (Finset.mem_univ k)
      linarith [h3 t, le_abs_self ((∑ k, ‖l k t‖ / w (z k t)) + ∑ k, ‖z k t‖), hA t ht,
        Real.norm_eq_abs ((∑ k, ‖l k t‖ / w (z k t)) + ∑ k, ‖z k t‖)]
    · rw [h2]
      refine (sum_norm_finsetSum_le hw1 _ _).trans ?_
      have h5 : ∀ k, ((Finsupp.single (z k t) (l k t)).sum fun z ℓ => ‖ℓ‖ / w z) =
          ‖l k t‖ / w (z k t) := fun k => Finsupp.sum_single_index (by simp)
      rw [Finset.sum_congr rfl fun k _ => h5 k]
      linarith [h4 t, le_abs_self ((∑ k, ‖l k t‖ / w (z k t)) + ∑ k, ‖z k t‖), hA t ht,
        Real.norm_eq_abs ((∑ k, ‖l k t‖ / w (z k t)) + ∑ k, ‖z k t‖)]
  choose A hA using h1
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  exact ⟨B, fun t ht i => ⟨fun z hz => ⟨((hA i t ht).1 z hz).1, ((hA i t ht).1 z hz).2.trans
    (hB ⟨i, rfl⟩)⟩, (hA i t ht).2.trans (hB ⟨i, rfl⟩)⟩⟩

/-- The images of the added unknowns of a family are bounded in the weighted spaces. -/
theorem exists_eLpNorm_image_le {K : Set ℝ} (hK : IsCompact K) (δ : ℝ) : ∃ A : ℝ, ∀ t ∈ K, ∀ j,
    eLpNorm (fun z => scale {-Complex.I} z • Z.image t j z) 4
      (area {-Complex.I} (endWeight {-Complex.I} δ 0)) ≤ ENNReal.ofReal A := by
  have hc : IsCompact (upperHalf ∩ Metric.closedBall (0 : ℂ) Z.radius) :=
    (isCompact_closedBall _ _).inter_left ScaledHalfPlane.isClosed_upperHalf
  have h1 : ∀ j, ∃ B : ℝ, ∀ x ∈ K ×ˢ (upperHalf ∩ Metric.closedBall (0 : ℂ) Z.radius),
      ‖Z.image x.1 j x.2‖ ≤ B := fun j => (hK.prod hc).exists_bound_of_continuousOn
    ((Z.continuousOn_image j).mono (prod_mono (subset_univ _) inter_subset_left))
  choose B hB using h1
  obtain ⟨B', hB'⟩ := (Set.finite_range B).bddAbove
  obtain ⟨A, hA⟩ := exists_eLpNorm_smul_le Z.radius δ
  refine ⟨A * |B'|, fun t ht j => hA _ _ (abs_nonneg _) (fun z hz => ?_) (Z.image_far t j)⟩
  rcases le_total ‖z‖ Z.radius with hzρ | hzρ
  · exact (hB j (t, z) ⟨ht, hz, mem_closedBall_zero_iff.2 hzρ⟩).trans
      ((hB' ⟨j, rfl⟩).trans (le_abs_self B'))
  · rw [Z.image_far t j z hz hzρ, norm_zero]
    exact abs_nonneg _

/-- **Bounds of families.**  The problems of a family at the times of a compact set are admissible
operators with one bound. -/
theorem exists_isAdmissible (h : ∃ R, top.IsStatic R)
    {f : ℝ → Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hf : ∀ t i ξ, Z.form t i ξ = (f t i).sum fun z ℓ => ℓ (ξ z)) {K : Set ℝ} (hK : IsCompact K)
    (r : Vec) (δ : ℝ) :
    ∃ A, ∀ t ∈ K, IsTameFrame {-Complex.I} A (Z.frame t) ∧
      (∀ j, ∀ z ∈ upperHalf, A ≤ ‖z‖ → Z.image t j z = 0) ∧
      (∀ i, ∀ z ∈ (f t i).support, z ∈ upperHalf ∧ ‖z‖ ≤ A) ∧
      (((Z.at t).problem r).bordered {-Complex.I} (endWeight {-Complex.I} δ 0)
        (f t)).IsAdmissible 1 A := by
  obtain ⟨R, hR⟩ := h
  have hw : IsWeight {-Complex.I} (|-δ| * 1) (endWeight {-Complex.I} δ 0) := by
    have : endWeight {-Complex.I} δ 0 = fun z => scale {-Complex.I} z ^ (-δ) :=
      funext fun z => by rw [endWeight, Real.rpow_zero, mul_one]
    rw [this]
    exact (ScaledHalfPlane.isWeight_scale isMarking_neg_I).rpow (-δ)
  have hsd : upperHalf \ (({-Complex.I} : Finset ℂ) : Set ℂ) = upperHalf :=
    sdiff_eq_left.2 (Set.disjoint_left.2 fun z hz h => notMem_neg_I hz h)
  obtain ⟨A₁, h₁⟩ := Z.exists_isTameFrame hR hK
  obtain ⟨A₂, h₂⟩ := Z.exists_norm_potential_le hR hK
  obtain ⟨A₃, h₃⟩ := Z.exists_eLpNorm_image_le hK δ
  obtain ⟨A₄, h₄⟩ := Z.exists_form_le hf hK (w := endWeight {-Complex.I} δ 0)
    (hsd ▸ hw.contDiffOn.continuousOn) (fun z hz => hw.pos z (hsd.symm ▸ hz)) fun z =>
      mul_nonneg (Real.rpow_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) _)
        (Real.rpow_nonneg (by positivity) _)
  have hslice : ∀ t : ℝ, MapsTo (fun z : ℂ => (t, z)) upperHalf (univ ×ˢ upperHalf) :=
    fun t z hz => ⟨mem_univ _, hz⟩
  set A := |-δ| * 1 + |A₁| + |A₂| + |A₃| + |A₄| + |Z.radius| with hA
  obtain ⟨hA0, hA1, hA2, hA3, hA4, hA5⟩ : |-δ| * 1 ≤ A ∧ A₁ ≤ A ∧ A₂ ≤ A ∧ A₃ ≤ A ∧ A₄ ≤ A ∧
      Z.radius ≤ A := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (-δ), le_abs_self A₁, abs_nonneg A₁,
      le_abs_self A₂, abs_nonneg A₂, le_abs_self A₃, abs_nonneg A₃, le_abs_self A₄, abs_nonneg A₄,
      le_abs_self Z.radius, abs_nonneg Z.radius]
  have hsc : ∀ z : ℂ, scale {-Complex.I} z ≤ ‖z‖ + 1 := fun z => by
    rw [scale_singleton, sub_neg_eq_add]
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_I])
  refine ⟨A, fun t ht => ⟨(h₁ t ht).mono hA1, fun j z hz h => Z.image_far t j z hz (hA5.trans h),
    fun i z hz => ⟨((h₄ t ht i).1 z hz).1, ((h₄ t ht i).1 z hz).2.trans hA4⟩, isMarking_neg_I,
    by simp [DiscProblem.bordered], hw.mono hA0, ?_, fun z hz => ?_, fun j => ?_, fun j => ?_,
    fun i z hz => ?_, fun i => (h₄ t ht i).2.trans hA4⟩⟩
  · exact (Z.contDiffOn_potential.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (hslice t)).mono sdiff_subset
  · exact (mul_le_mul_of_nonneg_right (hsc z) (norm_nonneg _)).trans ((h₂ t ht z hz.1).trans hA2)
  · exact ((Z.continuousOn_image j).comp (continuousOn_const.prodMk continuousOn_id)
      (hslice t)).mono sdiff_subset
  · exact (h₃ t ht j).trans (ENNReal.ofReal_le_ofReal hA3)
  · exact ⟨((h₄ t ht i).1 z hz).1, notMem_neg_I ((h₄ t ht i).1 z hz).1⟩

end EndFamily

end KnotContact

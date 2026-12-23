/-
Parts of a punctured surface as parts of a cylinder.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderRellich
import Canon.Lemmas.FloerApplications.Taubes.Surface.Ends

/-!
# Tubes in a punctured surface

A chart less a point is a part of the cylinder.  So every point of a punctured surface, and every
puncture, has a neighbourhood that is a part of the cylinder, and functions with support there are
functions on the cylinder.

## Main definitions

* `FarFloer.Taubes.tubePoint z₀ w`, `FarFloer.Taubes.tubeCoordinate z₀ w`: the coordinate on the
  chart at `z₀` less the point with the coordinate `w`.
* `FarFloer.Taubes.tubeFactor X z₀ w`: the factor between the two operators.
* `FarFloer.Taubes.IsTube v z₀ w K`: the set `K` is a part of the cylinder.
-/

universe u

open Complex EmbeddedContact Filter Set
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {f : v.Domain → ℂ} {z₀ z : v.Domain} {w : ℂ} {q : ℝ × ℝ}

/-- The cylinder as the plane less the point `w`. -/
def annulus (w ζ : ℂ) : ℂ := w + exp (-(2 * Real.pi * ζ))

theorem annulus_add_I (w ζ : ℂ) : annulus w (ζ + I) = annulus w ζ := by
  have h : exp (-(2 * Real.pi * I)) = 1 := by rw [exp_neg, exp_two_pi_mul_I, inv_one]
  rw [annulus, annulus, mul_add, neg_add, exp_add, h, mul_one]

theorem hasDerivAt_annulus (w ζ : ℂ) :
    HasDerivAt (annulus w) (-(2 * Real.pi) * (annulus w ζ - w)) ζ :=
  ((((hasDerivAt_id ζ).const_mul (2 * Real.pi : ℂ)).fun_neg.cexp).const_add w).congr_deriv
    (by simp [annulus]; ring)

theorem annulus_ne (w ζ : ℂ) : annulus w ζ ≠ w := fun h => exp_ne_zero _ (add_eq_left.1 h)

theorem contDiff_annulus (w : ℂ) : ContDiff ℝ ∞ (annulus w) :=
  contDiff_const.add (contDiff_const.mul contDiff_id).neg.cexp

theorem tendsto_annulus (w : ℂ) (q : ℝ × ℝ) : Tendsto (fun q : ℝ × ℝ => annulus w (q.1 + q.2 * I))
    (𝓝 q) (𝓝 (annulus w (q.1 + q.2 * I))) :=
  ((contDiff_annulus w).continuous.comp (by fun_prop)).tendsto q

/-- The point with the coordinate `s + i t` about the point `w` of the chart at `z₀`. -/
def tubePoint (z₀ : v.Domain) (w : ℂ) (q : ℝ × ℝ) : v.Domain :=
  (chartAt ℂ z₀).symm (annulus w (q.1 + q.2 * I))

/-- The coordinate `s + i t` about the point `w` of the chart at `z₀`. -/
def tubeCoordinate (z₀ : v.Domain) (w : ℂ) (z : v.Domain) : ℝ × ℝ :=
  equivRealProdCLM (-((2 * Real.pi : ℂ)⁻¹ * log (chartAt ℂ z₀ z - w)))

theorem annulus_tubeCoordinate (h : chartAt ℂ z₀ z ≠ w) :
    annulus w ((tubeCoordinate z₀ w z).1 + (tubeCoordinate z₀ w z).2 * I) = chartAt ℂ z₀ z := by
  have hp : (2 * Real.pi : ℂ) ≠ 0 := by simp
  have h2 (ζ : ℂ) : ((equivRealProdCLM ζ).1 : ℂ) + (equivRealProdCLM ζ).2 * I = ζ := re_add_im ζ
  rw [tubeCoordinate, h2, annulus, mul_neg, neg_neg, mul_inv_cancel_left₀ hp,
    exp_log (sub_ne_zero.2 h), add_sub_cancel]

theorem tubePoint_tubeCoordinate (hz : z ∈ (chartAt ℂ z₀).source) (h : chartAt ℂ z₀ z ≠ w) :
    tubePoint z₀ w (tubeCoordinate z₀ w z) = z := by
  rw [tubePoint, annulus_tubeCoordinate h, (chartAt ℂ z₀).left_inv hz]

theorem exists_tubeCoordinate_tubePoint
    (h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target) :
    ∃ n : ℤ, tubeCoordinate z₀ w (tubePoint z₀ w q) = (q.1, q.2 + n) := by
  obtain ⟨n, hn⟩ := log_exp_exists (-(2 * Real.pi * (q.1 + q.2 * I)))
  refine ⟨-n, ?_⟩
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h1 : -((2 * Real.pi : ℂ)⁻¹ * (-(2 * Real.pi * (q.1 + q.2 * I)) + n * (2 * Real.pi * I))) =
      (q.1 + (q.2 - n : ℝ) * I : ℂ) := by
    push_cast
    field_simp
    ring
  rw [tubeCoordinate, tubePoint, (chartAt ℂ z₀).right_inv h, annulus, add_sub_cancel_left, hn, h1]
  refine Prod.ext ?_ ?_ <;> simp [sub_eq_add_neg]


/-- The factor between the operator on the surface and the one on the cylinder. -/
def tubeFactor (X : v.Domain → ℂ) (z₀ : v.Domain) (w : ℂ) (z : v.Domain) : ℂ :=
  conj (-(2 * Real.pi) * (chartAt ℂ z₀ z - w)) * (conj (fieldInChart v X z₀ (chartAt ℂ z₀ z)))⁻¹

theorem tubeFactor_eq_zero (h : chartAt ℂ z₀ z = w) : tubeFactor X z₀ w z = 0 := by
  rw [tubeFactor, h, sub_self, mul_zero, map_zero, zero_mul]

/-- The coordinate on the cylinder is a coordinate on the surface. -/
theorem isCoordinate_tube [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (z₀ : v.Domain) (w : ℂ) :
    IsCoordinate v X ((chartAt ℂ z₀).symm ∘ annulus w)
      (fun ζ => tubeFactor X z₀ w ((chartAt ℂ z₀).symm (annulus w ζ)))
      (annulus w ⁻¹' ((chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)) := by
  have h := isCoordinate_chart hX z₀
  refine (h.comp (h.isOpen.preimage (contDiff_annulus w).continuous)
    (fun ζ _ => (hasDerivAt_annulus w ζ).differentiableAt.differentiableWithinAt)
    (fun ζ _ => ?_) fun ζ hζ => hζ).congr fun ζ hζ => ?_
  · rw [(hasDerivAt_annulus w ζ).deriv]
    exact mul_ne_zero (by simp) (sub_ne_zero.2 (annulus_ne w ζ))
  · beta_reduce
    rw [(hasDerivAt_annulus w ζ).deriv, tubeFactor, (chartAt ℂ z₀).right_inv hζ.1]

/-- The Cauchy-Riemann derivative in a complex coordinate. -/
theorem dbarField_comp {F : ℂ → ℂ} (hF : DifferentiableAt ℝ F (q.1 + q.2 * I)) :
    dbarField (fun s t => F (s + t * I)) q.1 q.2 =
      fderiv ℝ F (q.1 + q.2 * I) 1 + I * fderiv ℝ F (q.1 + q.2 * I) I := by
  have h1 := (hF.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s + q.2 * I : ℂ)) q.1
    ((hasDerivAt_id q.1).ofReal_comp.add_const _)).deriv
  have h2 := (hF.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q.1 + t * I : ℂ)) q.2
    ((((hasDerivAt_id q.2).ofReal_comp.mul_const I)).const_add _)).deriv
  rw [ofReal_one, one_mul] at h2
  exact congrArg₂ (fun a b => a + I * b) h1 h2

/-- The operator on the cylinder. -/
theorem dbarField_comp_tubePoint [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hq : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target)
    (hi : tubePoint z₀ w q ∈ v.interior)
    (hf : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (tubePoint z₀ w q)) :
    dbarField (fun s t => f (tubePoint z₀ w (s, t))) q.1 q.2 =
      tubeFactor X z₀ w (tubePoint z₀ w q) * surfaceOperator v X 0 f (tubePoint z₀ w q) := by
  have h := isCoordinate_tube hX z₀ w
  have h1 : DifferentiableAt ℝ (f ∘ (chartAt ℂ z₀).symm ∘ annulus w) (q.1 + q.2 * I) :=
    (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := f) (q.1 + q.2 * I : ℂ) hf
      (h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds ⟨hq, hi⟩)))).differentiableAt (by simp)
  refine (dbarField_comp h1).trans ((h.operator_eq (T := 0) ⟨hq, hi⟩
    (hf.mdifferentiableAt (by simp))).trans ?_)
  rw [Pi.zero_apply, zero_apply, sub_zero]
  rfl

/-- Test functions are smooth at all points. -/
theorem contMDiff_of_mem_surfaceTests [T1Space v.Domain] (hf : f ∈ surfaceTests v) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f := fun z => by
  by_cases hz : z ∈ v.punctures
  · exact contMDiffAt_const.congr_of_eventuallyEq (hf.2 z hz)
  · exact hf.1.contMDiffAt (isOpen_punctured.mem_nhds hz)

variable (v z₀ w) in
/-- The closed set `K` lies in the chart at `z₀`, and the point with the coordinate `w` is the only
puncture in `K` and lies at `z₀`. -/
structure IsTube (K : Set v.Domain) : Prop where
  isClosed : IsClosed K
  subset : K ⊆ (chartAt ℂ z₀).source
  eq_iff {z : v.Domain} : z ∈ K → (chartAt ℂ z₀ z = w ↔ z ∈ v.punctures)
  eq_of_mem {z : v.Domain} : z ∈ K → z ∈ v.punctures → z = z₀

/-- A function on the surface as a function on the cylinder, zero off the chart. -/
def tubeLift (z₀ : v.Domain) (w : ℂ) (a : v.Domain → ℂ) (q : ℝ × ℝ) : ℂ :=
  (chartAt ℂ z₀).target.indicator (a ∘ (chartAt ℂ z₀).symm) (annulus w (q.1 + q.2 * I))

theorem tubeLift_of_mem {a : v.Domain → ℂ}
    (h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target) :
    tubeLift z₀ w a q = a (tubePoint z₀ w q) := indicator_of_mem h _

theorem tubeLift_of_notMem {a : v.Domain → ℂ}
    (h : annulus w (q.1 + q.2 * I) ∉ (chartAt ℂ z₀).target) : tubeLift z₀ w a q = 0 :=
  indicator_of_notMem h _

theorem tubeLift_mul (a f : v.Domain → ℂ) (q : ℝ × ℝ) :
    tubeLift z₀ w a q * f (tubePoint z₀ w q) = tubeLift z₀ w (fun z => a z * f z) q := by
  by_cases h : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target
  · rw [tubeLift_of_mem h, tubeLift_of_mem h]
  · rw [tubeLift_of_notMem h, tubeLift_of_notMem h, zero_mul]

namespace IsTube

variable {K : Set v.Domain} [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]

omit [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- A function with support in a tube is zero far from it. -/
theorem eventually_indicator (hK : IsTube v z₀ w K) (hf : ∀ z ∉ K, f z = 0) {y : ℂ}
    (hy : y ∉ chartAt ℂ z₀ '' K) : ∀ᶠ y in 𝓝 y,
      (chartAt ℂ z₀).target.indicator (f ∘ (chartAt ℂ z₀).symm) y = 0 := by
  have h1 : IsClosed (chartAt ℂ z₀ '' K) :=
    (hK.isClosed.isCompact.image_of_continuousOn
      ((chartAt ℂ z₀).continuousOn.mono hK.subset)).isClosed
  filter_upwards [h1.isOpen_compl.mem_nhds hy] with y hy
  refine indicator_apply_eq_zero.2 fun h => hf _ fun h2 => hy ⟨_, h2, (chartAt ℂ z₀).right_inv h⟩

/-- **Test functions** on the surface with support in a tube are test functions on the cylinder. -/
theorem tubeLift_mem (hK : IsTube v z₀ w K) (hf : f ∈ surfaceTests v) (hs : ∀ z ∉ K, f z = 0) :
    tubeLift z₀ w f ∈ cylinderSpace.tests := by
  set F := (chartAt ℂ z₀).target.indicator (f ∘ (chartAt ℂ z₀).symm) with hF
  have h1 : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ chartAt ℂ z₀ '' K
    · obtain ⟨z, hz, rfl⟩ := hy
      have h2 := (chartAt ℂ z₀).map_source (hK.subset hz)
      have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ (chartAt ℂ z₀).symm) (chartAt ℂ z₀ z) :=
        (contMDiff_of_mem_surfaceTests hf _).comp _ ((contMDiffOn_chart_symm
          (I := 𝓘(ℝ, ℂ))).contMDiffAt ((chartAt ℂ z₀).open_target.mem_nhds h2))
      refine (contMDiffAt_iff_contDiffAt.1 h3).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt ℂ z₀).open_target.mem_nhds h2] with y hy
      exact indicator_of_mem hy _
    · exact contDiffAt_const.congr_of_eventuallyEq (hK.eventually_indicator hs hy)
  have h2 : ∀ᶠ y in 𝓝 w, F y = 0 := by
    by_cases hw : w ∈ chartAt ℂ z₀ '' K
    · obtain ⟨z, hz, rfl⟩ := hw
      have h3 := (hf.2 z ((hK.eq_iff hz).1 rfl))
      have h4 := (chartAt ℂ z₀).tendsto_symm (hK.subset hz)
      filter_upwards [h4.eventually h3] with y hy
      exact indicator_apply_eq_zero.2 fun _ => hy
    · exact hK.eventually_indicator hs hw
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  obtain ⟨R, hR⟩ := (hK.isClosed.isCompact.image_of_continuousOn
    ((chartAt ℂ z₀).continuousOn.mono hK.subset)).isBounded.subset_ball w
  have h4 (ζ : ℂ) : dist (annulus w ζ) w = Real.exp (-(2 * Real.pi * ζ.re)) := by
    rw [dist_eq_norm, annulus, add_sub_cancel_left, norm_exp]
    simp
  refine ⟨⟨?_, fun s t => ?_⟩, |Real.log δ| + |Real.log (max R 1)|, fun s t hst => ?_⟩
  · exact h1.comp ((contDiff_annulus w).comp ((ofRealCLM.contDiff.comp contDiff_fst).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)))
  · have h5 : (s + (t + 1 : ℝ) * I : ℂ) = s + t * I + I := by
      push_cast
      ring
    change F (annulus w (s + (t + 1 : ℝ) * I)) = F (annulus w (s + t * I))
    rw [h5, annulus_add_I]
  · change F (annulus w (s + t * I)) = 0
    have h5 : dist (annulus w (s + t * I)) w = Real.exp (-(2 * Real.pi * s)) := by simp [h4]
    have h6 := Real.pi_gt_three
    have h7 := abs_nonneg (Real.log δ)
    have h8 := abs_nonneg (Real.log (max R 1))
    rcases le_total 0 s with h | h
    · rw [abs_of_nonneg h] at hst
      refine h3 _ (Metric.mem_ball.2 ?_)
      rw [h5, ← Real.lt_log_iff_exp_lt hδ]
      nlinarith [neg_abs_le (Real.log δ)]
    · rw [abs_of_nonpos h] at hst
      refine (hK.eventually_indicator hs fun h9 => ?_).self_of_nhds
      have h10 := Metric.mem_ball.1 (hR h9)
      rw [h5] at h10
      have h11 := (Real.lt_log_iff_exp_lt (by positivity)).2 (h10.trans_le (le_max_left R 1))
      nlinarith [le_abs_self (Real.log (max R 1))]

end IsTube

/-- The vector field in the chart at a puncture. -/
theorem eventually_fieldInChart (hX : IsSurfaceField v σ l X) {p : v.Domain}
    (hp : p ∈ v.punctures) :
    ∀ᶠ z in 𝓝[≠] p, fieldInChart v X p (chartAt ℂ p z) =
      -(2 * Real.pi * (σ p : ℤ)) * (chartAt ℂ p z - chartAt ℂ p p) * endTurn v p (σ p) (l p) z := by
  filter_upwards [hX.eventually_eq p hp, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h hzp hz
  have h1 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) h)
  have hs : ((σ p : ℤ) : ℂ) * (σ p : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : endCoordinateDeriv v p (σ p) z (X z) = -((σ p : ℤ) / (2 * Real.pi)) *
      (chartAt ℂ p z - chartAt ℂ p p)⁻¹ * fieldInChart v X p (chartAt ℂ p z) := by
    unfold endCoordinateDeriv fieldInChart
    rw [smul_apply, (chartAt ℂ p).left_inv hz, smul_eq_mul]
  rw [← h, h2]
  field_simp
  linear_combination -fieldInChart v X p (chartAt ℂ p z) * hs

/-- The factor at a puncture. -/
theorem eventually_tubeFactor [T1Space v.Domain] (hX : IsSurfaceField v σ l X) {p : v.Domain}
    (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, tubeFactor X p (chartAt ℂ p p) z =
      (σ p : ℤ) * endTurn v p (σ p) (l p) z := by
  filter_upwards [eventually_fieldInChart hX hp, self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with z h hzp hz
  have h1 : chartAt ℂ p z - chartAt ℂ p p ≠ 0 := sub_ne_zero.2 fun h =>
    hzp ((chartAt ℂ p).injOn hz (mem_chart_source ℂ p) h)
  have hs : ((σ p : ℤ) : ℂ) * (σ p : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have hs' : conj ((σ p : ℤ) : ℂ) = (σ p : ℤ) := map_intCast conj _
  have ht : endTurn v p (σ p) (l p) z * conj (endTurn v p (σ p) (l p) z) = 1 := by
    rw [mul_conj', norm_endTurn, ofReal_one, one_pow]
  have h2 : conj (-(2 * Real.pi) * (chartAt ℂ p z - chartAt ℂ p p)) ≠ 0 :=
    (map_ne_zero conj).2 (mul_ne_zero (by simp) h1)
  have h3 : conj (-(2 * Real.pi * (σ p : ℤ)) * (chartAt ℂ p z - chartAt ℂ p p) *
      endTurn v p (σ p) (l p) z) = conj (-(2 * Real.pi) * (chartAt ℂ p z - chartAt ℂ p p)) *
        ((σ p : ℤ) * conj (endTurn v p (σ p) (l p) z)) := by
    simp only [map_mul, map_neg, hs']
    ring
  rw [tubeFactor, h, h3, mul_inv, mul_inv_cancel_left₀ h2]
  refine inv_eq_of_mul_eq_one_left ?_
  linear_combination endTurn v p (σ p) (l p) z * conj (endTurn v p (σ p) (l p) z) * hs + ht

/-- The factor is smooth and nonzero off the punctures. -/
theorem contMDiffAt_tubeFactor [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hz : z ∈ (chartAt ℂ z₀).source) (hi : z ∈ v.interior)
    (hw : chartAt ℂ z₀ z ≠ w) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (tubeFactor X z₀ w) z ∧ tubeFactor X z₀ w z ≠ 0 := by
  have h := isCoordinate_tube hX z₀ w
  have h1 := tubePoint_tubeCoordinate hz hw
  set q := tubeCoordinate z₀ w z
  have h2 : annulus w (q.1 + q.2 * I) ∈ (chartAt ℂ z₀).target :=
    (annulus_tubeCoordinate hw).symm ▸ (chartAt ℂ z₀).map_source hz
  have h2' : tubePoint z₀ w q ∈ v.interior := h1.symm ▸ hi
  have h3 : (q.1 + q.2 * I : ℂ) ∈ annulus w ⁻¹' ((chartAt ℂ z₀).target ∩
      (chartAt ℂ z₀).symm ⁻¹' v.interior) := ⟨h2, h2'⟩
  have h4 := h.contMDiffAt (f := tubeFactor X z₀ w) h3
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds h3))
  have h5 := h.ne_zero h3
  rw [← h1]
  exact ⟨h4, h5⟩

/-- The factor is bounded from both sides on a tube. -/
theorem IsTube.exists_norm_tubeFactor_le [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) {K : Set v.Domain}
    (hK : IsTube v z₀ w K) :
    ∃ C, ∀ z ∈ K, ‖tubeFactor X z₀ w z‖ ≤ C ∧ ‖(tubeFactor X z₀ w z)⁻¹‖ ≤ C := by
  refine hK.isClosed.isCompact.induction_on (p := fun S => ∃ C, ∀ z ∈ S,
    ‖tubeFactor X z₀ w z‖ ≤ C ∧ ‖(tubeFactor X z₀ w z)⁻¹‖ ≤ C) ⟨0, fun _ h => h.elim⟩
    (fun S T hST ⟨C, hC⟩ => ⟨C, fun z hz => hC z (hST hz)⟩)
    (fun S T ⟨C, hC⟩ ⟨D, hD⟩ => ⟨max C D, fun z hz => ?_⟩) fun z hz => ?_
  · rcases hz with hz | hz
    · exact ⟨(hC z hz).1.trans (le_max_left _ _), (hC z hz).2.trans (le_max_left _ _)⟩
    · exact ⟨(hD z hz).1.trans (le_max_right _ _), (hD z hz).2.trans (le_max_right _ _)⟩
  · by_cases hi : z ∈ v.punctures
    · obtain rfl := hK.eq_of_mem hz hi
      obtain rfl := (hK.eq_iff hz).2 hi
      refine ⟨_, nhdsWithin_le_nhds (eventually_nhdsWithin_iff.1 (eventually_tubeFactor hX hi)), 1,
        fun y hy => ?_⟩
      by_cases hyz : y = z
      · rw [hyz, tubeFactor_eq_zero rfl, inv_zero, norm_zero]
        exact ⟨zero_le_one, zero_le_one⟩
      · have h1 := hy hyz
        have h2 : ‖tubeFactor X z (chartAt ℂ z z) y‖ = 1 := by
          rw [h1, norm_mul, norm_endTurn, mul_one]
          rcases Int.units_eq_one_or (σ z) with h | h <;> simp [h]
        rw [norm_inv, h2, inv_one]
        exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨h1, h2⟩ := contMDiffAt_tubeFactor hX (hK.subset hz) hi ((hK.eq_iff hz).not.2 hi)
      have h3 := h1.continuousAt.norm.eventually_le_const (lt_add_one _)
      have h4 := (h1.continuousAt.inv₀ h2).norm.eventually_le_const (lt_add_one _)
      refine ⟨_, nhdsWithin_le_nhds (h3.and h4), max _ _, fun y hy =>
        ⟨hy.1.trans (le_max_left _ _), hy.2.trans (le_max_right _ _)⟩⟩

/-- The derivative of a function that is smooth at the punctures is continuous, and zero there. -/
theorem continuous_surfaceOperator [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) :
    Continuous (surfaceOperator v X 0 f) := continuous_iff_continuousAt.2 fun p => by
  by_cases hp : p ∈ v.punctures
  · have h0 : surfaceOperator v X 0 f p = 0 := surfaceOperator_of_mem_punctures hp
    rw [continuousAt_iff_punctured_nhds, h0]
    set F := f ∘ (chartAt ℂ p).symm
    have h1 : ContDiffAt ℝ ∞ F (chartAt ℂ p p) := contMDiffAt_iff_contDiffAt.1
      (hf.contMDiffAt.comp _ ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ))).contMDiffAt
        ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))))
    have h2 : Tendsto (chartAt ℂ p) (𝓝[≠] p) (𝓝 (chartAt ℂ p p)) :=
      ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun z => conj (fieldInChart v X p (chartAt ℂ p z))) (𝓝[≠] p) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ ((h2.sub_const (chartAt ℂ p p)).norm.const_mul (2 * Real.pi)
        |>.trans_eq (by simp))
      filter_upwards [eventually_fieldInChart hX hp] with z hz
      have h4 : ‖((σ p : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (σ p) with h | h <;> simp [h]
      rw [RCLike.norm_conj, hz, norm_mul, norm_mul, norm_neg, norm_mul, h4, norm_endTurn, norm_mul,
        norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_ofNat, mul_one, mul_one]
    have h4 : Tendsto (fun z => fderiv ℝ F (chartAt ℂ p z)) (𝓝[≠] p) (𝓝 (fderiv ℝ F _)) :=
      (h1.fderiv_right (m := ∞) (by simp)).continuousAt.tendsto.comp h2
    have hG : Continuous fun L : ℂ →L[ℝ] ℂ => L 1 + I * L I := by fun_prop
    have h5 := h3.mul ((hG.tendsto _).comp h4)
    rw [zero_mul] at h5
    refine h5.congr' ?_
    filter_upwards [self_mem_nhdsWithin, eventually_mem_interior p,
      nhdsWithin_le_nhds ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))]
      with z hzp hi hz
    have h6 := isCoordinate_chart hX p
    have h7 : chartAt ℂ p z ∈ (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' v.interior :=
      ⟨(chartAt ℂ p).map_source hz, by rwa [mem_preimage, (chartAt ℂ p).left_inv hz]⟩
    have h8 := h6.operator_eq (T := 0) h7 (hf.mdifferentiable (by simp) _)
    rw [(chartAt ℂ p).left_inv hz, Pi.zero_apply, zero_apply, sub_zero] at h8
    exact (congrArg (_ * ·) h8).trans (mul_inv_cancel_left₀ (inv_eq_zero.not.1 (h6.ne_zero h7)) _)
  · exact (contMDiffOn_surfaceOperator (fun _ => exists_isCoordinate hX) contMDiffOn_const
      hf.contMDiffOn).continuousOn.continuousAt (isOpen_punctured.mem_nhds hp)

end FarFloer.Taubes

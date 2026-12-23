/-
Slices of connections over a cobordism which are carried along with the pieces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.GraphForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.FamilyEquation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Slices
import Canon.Lemmas.FurtherProofs.SingularForms.Variation
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Slices of connections which are carried along

A shear of the product of a line with the three-sphere carries connections along, and the slices of
the new connection are the old one over graphs.  The gradient of an invariant function of the
connections on the complement of a link is defined for these slices, after a transformation with
unit values which makes them connections over the orbifold.

## Main results

* `FurtherProofs.SingularCobordism.gaugeTransform_slide`: gauge transformations commute with
  shears.
* `FurtherProofs.Orbifold.IsSphere.graphForm_eq_readForm`: the slices as forms over graphs.
* `FurtherProofs.Orbifold.IsSphere.readForm_starTwo_variation`: the gradient.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open SingularInstanton TranslationFamily Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (readForm)

noncomputable section

namespace FurtherProofs.SingularCobordism

/-- The transform by the inverse of a function with unit values. -/
theorem gaugeTransform_star {g : ℍ[ℝ] → ℍ[ℝ]} (hg : ∀ x, ‖g x‖ = 1) (B : Form) :
    gaugeTransform (fun x => star (g x)) (gaugeTransform g B) = B := by
  have hs : StarModule ℝ ℍ[ℝ] := ⟨fun r q => Quaternion.star_smul r q⟩
  funext a x
  have h1 : frameDeriv a g x * star (g x) + g x * star (frameDeriv a g x) = 0 := by
    let γ (s : ℝ) : ℍ[ℝ] := g (x * (Real.cos s • (1 : ℍ[ℝ]) + Real.sin s • imUnit a))
    have h0 : γ 0 = g x := by simp [γ]
    show deriv γ 0 * star (g x) + g x * star (deriv γ 0) = 0
    by_cases h : DifferentiableAt ℝ γ 0
    · have h2 := h.hasDerivAt.mul h.hasDerivAt.star
      have h3 : (γ * fun s => star (γ s)) = fun _ => 1 :=
        funext fun s => mul_star_of_norm_eq_one (hg _)
      rw [h3, h0] at h2
      exact h2.unique (hasDerivAt_const 0 1)
    · rw [deriv_zero_of_not_differentiableAt h, zero_mul, star_zero, mul_zero, add_zero]
  have h2 : frameDeriv a (fun x => star (g x)) x = star (frameDeriv a g x) := deriv.star ..
  have h3 : (star (g x))⁻¹ = g x := inv_eq_of_mul_eq_one_left (mul_star_of_norm_eq_one (hg x))
  have h4 : (g x)⁻¹ = star (g x) := inv_eq_of_mul_eq_one_left (star_mul_of_norm_eq_one (hg x))
  rw [gaugeTransform, gaugeTransform, h2, h3, h4]
  have h5 (p : ℍ[ℝ]) : g x * (star (g x) * p) = p := by
    rw [← mul_assoc, mul_star_of_norm_eq_one (hg x), one_mul]
  rw [mul_add, add_mul, mul_assoc (star _), h5, h5, mul_assoc, mul_star_of_norm_eq_one (hg x),
    mul_one, add_assoc, h1, add_zero]

/-- **Gauge transformations commute with shears.** -/
theorem gaugeTransform_slide {q : ℝ → ℍ[ℝ] → ℍ[ℝ]} {h : ℍ[ℝ] → ℝ} (A : PairPath) {t : ℝ} {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) (hh : SmoothOn h (Metric.sphere 0 1))
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t - h x, x)) (k : Fin 3) :
    gaugeTransform (fun y => q (t - h y) y) (slide h A t).2 k x =
      gaugeTransform (q (t - h x)) (A (t - h x)).2 k x - frameDeriv k h x •
        ((q (t - h x) x)⁻¹ * (A (t - h x)).1 x * q (t - h x) x +
          (q (t - h x) x)⁻¹ * deriv (fun s => q s x) (t - h x)) := by
  set h' : ℍ[ℝ] → ℝ := fun y => h (‖y‖⁻¹ • y)
  have e (y : ℍ[ℝ]) (hy : ‖y‖ = 1) : h y = h' y := by simp [h', hy]
  have hs : ContDiffAt ℝ ∞ h' x := SmoothOn.contDiffAt_radial isOpen_univ (univ_inter _).symm hh
    (mem_sphere_zero_iff_norm.2 hx)
  have h1 : frameDeriv k (fun y => q (t - h y) y) x = frameDeriv k (fun y => q (t - h' y) y) x :=
    frameDeriv_congr_sphere k (fun y hy => by rw [e y hy]) hx
  have h2 := hq.hasFDerivAt
  have h3 := frameDeriv_shear (f := q) (t := t) hx (hs.differentiableAt (by simp))
    (by rwa [← e x hx]) k
  rw [clm_prod_eq, ← deriv_time_eq (f := q) hx h2, ← frameDeriv_slice (f := q) hx h2,
    ← frameDeriv_congr_sphere k e hx] at h3
  rw [gaugeTransform, gaugeTransform, h1, h3, slide]
  simp only [mul_add, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, neg_smul, smul_add, mul_neg]
  abel

end FurtherProofs.SingularCobordism

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram}
  {M B : Form} {R : Gram} {r : X → ℍ[ℝ]} {x : X} [MeasurableSpace E] [BorelSpace E]

/-- **Slices of connections over the cylinder**, over a graph. -/
theorem graphForm_eq_readForm (h : IsSphere V G M R F r) {A' : ℝ × X → PropertyP.FormSpace}
    {q : ℝ → ℍ[ℝ] → ℍ[ℝ]} {A : PairPath} {f : ℍ[ℝ] → ℝ} (hf : SmoothOn f (Metric.sphere 0 1))
    {t : ℝ} (hx : r x ∈ V)
    (hq : DifferentiableAt ℝ (fun p : ℝ × ℍ[ℝ] => q p.1 (‖p.2‖⁻¹ • p.2)) (t - f (r x), r x))
    (hA : A' (t - f (r x), x) = WithLp.toLp 2 (Fin.cons
      ((q (t - f (r x)) (r x))⁻¹ * (A (t - f (r x))).1 (r x) * q (t - f (r x)) (r x) +
        (q (t - f (r x)) (r x))⁻¹ * deriv (fun s => q s (r x)) (t - f (r x)))
      (readForm R r (gaugeTransform (q (t - f (r x))) (A (t - f (r x))).2 - M) x))) :
    T.graphForm A' (fun y => t - f (r y)) x =
      readForm R r (gaugeTransform (fun y => q (t - f y) y) (slide f A t).2 - M) x := by
  have h1 : ‖r x‖ = 1 := h.norm_eq_one x
  have hVs : V ⊆ Metric.sphere 0 1 := h.eq_inter ▸ inter_subset_right
  refine PiLp.ext fun i => ?_
  rw [T.graphForm_apply, hA]
  have hx' : (r ∘ proj) (lift x : Cover I X) ∈ V := by rwa [Function.comp_apply, proj_lift]
  have h0 := hf.mono_sphere hVs
  have h3 : IsDiffFunctionAt I (f ∘ r) x :=
    (h.isReading.contMDiffAt_comp h0 hx').of_le (by exact ENat.LEInfty.out)
  have h2 : T.frameDeriv i (fun y => t - f (r y)) x = -∑ a, R (r x) i a • frameDeriv a f (r x) := by
    have h4 := h.isReading.frameDeriv_comp h0 hx' i
    rw [Function.comp_apply, proj_lift] at h4
    refine (T.frameDeriv_comp_real i (p := fun u => t - u) (by fun_prop) h3).trans ?_
    rw [deriv_const_sub, deriv_id'', neg_one_mul]
    exact congrArg Neg.neg h4
  rw [h2]
  simp only [readForm, Pi.sub_apply, SingularCobordism.gaugeTransform_slide A h1 hf hq,
    Fin.cons_succ, Fin.cons_zero, smul_sub, Finset.sum_sub_distrib, neg_smul, Finset.sum_smul,
    smul_assoc]
  abel

variable [I.Boundaryless] [CompactSpace (Cover I X)] {f : Form → ℝ} {g : ℍ[ℝ] → ℍ[ℝ]}

/-- **The gradient of an invariant function** at the transform of a connection. -/
theorem variation_gaugeTransform (h : IsSphere V G M R F r) (hB : B ∈ configurationSpace V G M)
    (hf : ∀ B ∈ configurationSpace V G M, f (gaugeTransform g B) = f B) (hg : g ∈ gaugeGroup V)
    {ν : Form} (hν : IsVariation V f B ν) :
    variation V f (gaugeTransform g B) = fun c x => star (g x) * variation V f B c x * g x := by
  have hVs : V ⊆ Metric.sphere 0 1 := h.eq_inter ▸ inter_subset_right
  rw [hν.variation_eq h.isReading.isOpen h.eq_inter]
  obtain ⟨hν1, hν2, hν3, hν4⟩ := hν
  refine IsVariation.variation_eq h.isReading.isOpen h.eq_inter
    ⟨fun c => ((star_mem_gaugeGroup hg).1.mul (hν1 c)).mul hg.1, fun c x => ?_, fun c x hx => ?_,
      fun b hb1 hb2 ⟨K, hKV, hK, h0⟩ => ?_⟩
  · show (star (g x) * ν c x * g x).re = 0
    rw [re_star_mul_mul, hν2 c x, mul_zero]
  · show star (g x) * ν c x * g x = 0
    rw [hν3 c x hx, mul_zero, zero_mul]
  let b' : Form := fun c x => g x * b c x * star (g x)
  have hb0 (c : Fin 3) (x : ℍ[ℝ]) (hx : x ∉ K) : b' c x = 0 := by
    show g x * b c x * star (g x) = 0
    rw [h0 c x hx, mul_zero, zero_mul]
  have hbV (c : Fin 3) : SmoothOn (b' c) V :=
    (hg.1.mul ((hb1 c).mono_sphere hVs)).mul (star_mem_gaugeGroup hg).1
  have hbre (c : Fin 3) (x : ℍ[ℝ]) : (b' c x).re = 0 := by
    have h2 := re_star_mul_mul (star (g x)) (b c x)
    rw [star_star, hb2 c x, mul_zero] at h2
    exact h2
  have h1 := hν4 b' (fun c => SmoothOn.of_support_subset h.isReading.isOpen h.eq_inter (hbV c)
    hK.isClosed hKV (hb0 c)) hbre ⟨K, hKV, hK, hb0⟩
  have h2 : (sphereIntegral fun x => ∑ c, ⟪ν c x, b' c x⟫) =
      sphereIntegral fun x => ∑ c, ⟪star (g x) * ν c x * g x, b c x⟫ :=
    congrArg sphereIntegral (funext fun x => Finset.sum_congr rfl fun c _ =>
      inner_mul_mul_star (g x) (ν c x) (b c x))
  rw [h2] at h1
  have hf1 : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), readForm R r b' x) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, h.isSmooth_readForm hbV hKV hK hb0⟩
  have hb' : IsOrbifoldSmooth V G M (0, b') := h.isOrbifoldSmooth_of_isSmooth hf1 contDiffOn_const
    hbV (fun q _ => ⟨rfl, fun i => hbre i q⟩) fun _ _ => rfl
  refine h1.congr_of_eventuallyEq (.of_forall fun s => ?_)
  show f (gaugeTransform g B + s • b) = f (B + s • b')
  rw [← hf _ (h.line hB hb' s).1]
  congr 1
  funext c x
  by_cases hx : x ∈ K
  · have hn := hg.2 x (hKV hx)
    have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (hn.trans_ne one_ne_zero)
    show (g x)⁻¹ * B c x * g x + (g x)⁻¹ * frameDeriv c g x + s • b c x =
      (g x)⁻¹ * (B c x + s • (g x * b c x * star (g x))) * g x + (g x)⁻¹ * frameDeriv c g x
    have h3 : (g x)⁻¹ * (g x * b c x * star (g x)) * g x = b c x := by
      have h4 : star (g x) * g x = 1 := by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hn, mul_one,
          Quaternion.coe_one]
      rw [mul_assoc, mul_assoc _ (star _), h4, mul_one, inv_mul_cancel_left₀ hg0]
    rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h3]
    abel
  · have h3 : (B + s • b') c x = B c x := by
      show B c x + s • b' c x = B c x
      rw [hb0 c x hx, smul_zero, add_zero]
    show gaugeTransform g B c x + s • b c x = gaugeTransform g (B + s • b') c x
    rw [h0 c x hx, smul_zero, add_zero, gaugeTransform, gaugeTransform, h3]

/-- **The gradient at a connection which is carried to one over the orbifold** by a function with
unit values. -/
theorem readForm_starTwo_variation [MeasurableSpace X] [BorelSpace X] (h : IsSphere V G M R F r)
    {S : SliceTerm F} (hS : IsTermOf V R r G M f S)
    (hν : ∀ B ∈ configurationSpace V G M, ∃ ν, IsVariation V f B ν)
    (hf : ∀ B ∈ configurationSpace V G M, ∀ g ∈ gaugeGroup V, f (gaugeTransform g B) = f B)
    (hg : ∀ x, ‖g x‖ = 1) (hgV : SmoothOn g V) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection a) (e : ∀ x, r x ∈ V → a x = readForm R r (gaugeTransform g B - M) x)
    (hx : r x ∈ V) (i : Fin 3) :
    readForm R r (starTwo G (variation V f B)) x i = g (r x) * S.toFun a x i * (g (r x))⁻¹ := by
  have hgg : g ∈ gaugeGroup V := ⟨hgV, fun x _ => hg x⟩
  obtain ⟨h1, h2⟩ := h.mem_configurationSpace ha e
  have h3 := hS _ h1 x hx
  obtain ⟨ν, hν'⟩ := hν _ h1
  have h4 := h.variation_gaugeTransform h1 (fun C hC => hf C hC _ (star_mem_gaugeGroup hgg))
    (star_mem_gaugeGroup hgg) hν'
  rw [SingularCobordism.gaugeTransform_star hg] at h4
  have h5 : (g (r x))⁻¹ = star (g (r x)) :=
    inv_eq_of_mul_eq_one_left (star_mul_of_norm_eq_one (hg (r x)))
  rw [h2] at h3
  rw [h4, h3, h5]
  simp only [readForm, starTwo, star_star, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc]

end FurtherProofs.Orbifold.IsSphere

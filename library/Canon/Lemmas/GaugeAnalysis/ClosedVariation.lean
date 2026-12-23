/-
The first and second variation of the perturbed Chern-Simons functional.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.Closed.GradientDerivSymmetric
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal

/-!
# Variations of the perturbed Chern-Simons functional

On a closed 3-manifold the gradient of the Chern-Simons functional is `-(1/2π²) *F_A`, so its
critical connections are exactly the flat ones; for a perturbation `π` the functional
`cs - f_π / 2π²` has as critical connections exactly the members of `criticalSet`.  The part on
1-forms of the extended Hessian is the derivative of `*F_A + grad π A`, and it is symmetric.

## Main results

* `GaugeAnalysis.isGradient_chernSimons`: the gradient of the Chern-Simons functional.
* `GaugeAnalysis.forall_hasDerivAt_chernSimons_iff`: its critical connections are the flat ones.
* `GaugeAnalysis.mem_criticalSet_iff_forall_hasDerivAt`: the critical set is that of the perturbed
  functional.
* `GaugeAnalysis.hasDerivAt_vectorField`: the Hessian linearises the vector field.
* `GaugeAnalysis.l2Inner_hessian_comm`: it is symmetric on 1-forms.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MeasureTheory InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The line through a connection in the direction of a connection is a smooth path. -/
theorem isSmoothPath_line {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    IsSmoothPath fun s : ℝ => A + s • b := fun a =>
  ((hA a).1.comp contMDiff_snd).add (contMDiff_fst.smul ((hb a).1.comp contMDiff_snd))

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The velocity of the line is its direction. -/
theorem formVelocity_line (A b : Form M) (t : ℝ) :
    formVelocity (fun s : ℝ => A + s • b) t = b := by
  funext a x
  exact ((((hasDerivAt_id t).smul_const (b a x)).const_add (A a x)).congr_deriv
    (one_smul ℝ (b a x))).deriv

variable (e : OrientedFrame o)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The first variation of the Chern-Simons functional**: its derivative at `A` along a smooth
imaginary 1-form `b` is `-(1/2π²) ⟨*F_A, b⟩`. -/
theorem hasDerivAt_chernSimons_line {A b : Form M} (hA : IsConnection A) (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => chernSimons e (A + s • b))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (starCurvature e A) b) 0 := by
  have h := hasDerivAt_chernSimons e (isSmoothPath_line hA hb)
    (fun s => hA.add (hb.smul s)) 0
  rw [formVelocity_line] at h
  simpa using h

/-- The gradient of the Chern-Simons functional at a connection is `-(1/2π²) *F_A`. -/
theorem isGradient_chernSimons {A : Form M} (hA : IsConnection A) :
    IsGradient e (chernSimons e) A (-(1 / (2 * Real.pi ^ 2)) • starCurvature e A) := by
  refine ⟨(isConnection_starCurvature hA).smul _, fun b hb _ => ?_⟩
  refine (hasDerivAt_chernSimons_line e hA hb).congr_deriv ?_
  simp only [l2Inner, Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, integral_const_mul]

omit [T2Space M] in
/-- A continuous form which pairs to zero with itself is zero. -/
theorem eq_zero_of_l2Inner_self {ν : Form M}
    (hν : ∀ a, Continuous (ν a)) (h : l2Inner e ν ν = 0) : ν = 0 := by
  have hz := eq_zero_of_integral_eq_zero (e := e)
    (continuous_finsetSum _ fun a _ => (hν a).inner (hν a))
    (fun x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    (integrable_inner_forms e hν hν) h
  funext a x
  exact inner_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun a _ => real_inner_self_nonneg).1 (congrFun hz x) a (Finset.mem_univ a))

/-- **The critical connections of the Chern-Simons functional are the flat connections.** -/
theorem forall_hasDerivAt_chernSimons_iff {A : Form M} (hA : IsConnection A) :
    (∀ b, IsConnection b → HasDerivAt (fun s : ℝ => chernSimons e (A + s • b)) 0 0) ↔
      starCurvature e A = 0 := by
  have hF : IsConnection (starCurvature e A) := isConnection_starCurvature hA
  constructor
  · intro h
    refine eq_zero_of_l2Inner_self e (fun a => (hF a).1.continuous) ?_
    have h' := (h _ hF).unique (hasDerivAt_chernSimons_line e hA hF)
    exact (mul_eq_zero.1 h'.symm).resolve_left
      (neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero))))
  · intro h b hb
    refine (hasDerivAt_chernSimons_line e hA hb).congr_deriv ?_
    simp [l2Inner, h]

variable {e} (P : PerturbationFamily e) (π : P.Element)

/-- **The first variation of the perturbed functional** `cs - f_π / 2π²`: its derivative at `A`
along `b` is `-(1/2π²) ⟨*F_A + grad π A, b⟩`. -/
theorem hasDerivAt_chernSimons_sub_eval {A b : Form M} (hA : IsConnection A)
    (hb : IsConnection b) :
    HasDerivAt (fun s : ℝ => chernSimons e (A + s • b) -
        1 / (2 * Real.pi ^ 2) * P.eval π (A + s • b))
      (-(1 / (2 * Real.pi ^ 2)) * l2Inner e (vectorField P π A) b) 0 := by
  have h := hasDerivAt_perturbedChernSimons (P := P) (π := π) (isSmoothPath_line hA hb)
    (fun s => hA.add (hb.smul s)) 0
  rw [formVelocity_line] at h
  simpa [perturbedChernSimons] using h

/-- **The critical set is the set of critical connections of the perturbed functional.** -/
theorem mem_criticalSet_iff_forall_hasDerivAt {A : Form M} (hA : IsConnection A) :
    A ∈ criticalSet P π ↔ ∀ b, IsConnection b →
      HasDerivAt (fun s : ℝ => chernSimons e (A + s • b) -
        1 / (2 * Real.pi ^ 2) * P.eval π (A + s • b)) 0 0 := by
  have hV : IsConnection (vectorField P π A) := isConnection_vectorField P π hA
  refine ⟨fun h b hb => (hasDerivAt_chernSimons_sub_eval P π hA hb).congr_deriv ?_,
    fun h => ⟨hA, eq_zero_of_l2Inner_self e (fun a => (hV a).1.continuous) ?_⟩⟩
  · simp [l2Inner, h.2]
  · have h' := (h _ hV).unique (hasDerivAt_chernSimons_sub_eval P π hA hV)
    exact (mul_eq_zero.1 h'.symm).resolve_left
      (neg_ne_zero.2 (one_div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 Real.pi_ne_zero))))

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The covariant derivative of the zero function is zero. -/
theorem covDeriv_zero (A : Form M) (a : Fin 3) (x : M) : covDeriv e A 0 a x = 0 := by
  simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
    Ring.lie_def]
  exact add_zero _

omit [T2Space M] [CompactSpace M] in
/-- The Hessian of a pair without function has as form part the curl and the derivative of the
gradient. -/
theorem hessian_form_snd (A b : Form M) :
    (hessian P π A (0, b)).2 = starCovCurl e A b + P.gradientDeriv π A b := by
  funext a x
  simp [hessian, extendedHessian, covDeriv_zero]

omit [T2Space M] in
/-- **The Hessian linearises the vector field**: on pairs without function its 1-form part is
the derivative of `*F + grad π` along the form. -/
theorem hasDerivAt_vectorField {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (x : M) :
    HasDerivAt (fun s : ℝ => vectorField P π (A + s • b) a x)
      ((hessian P π A (0, b)).2 a x) 0 := by
  have h := hasDerivAt_starCurvature e (isSmoothPath_line hA hb) 0 a x
  rw [formVelocity_line] at h
  simp only [zero_smul, add_zero] at h
  rw [hessian_form_snd]
  exact h.add (hasDerivAt_gradient_zero P π hA hb a x)

/-- **The Hessian is symmetric on 1-forms.** -/
theorem l2Inner_hessian_comm {A b c : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (hc : IsConnection c) :
    l2Inner e (hessian P π A (0, b)).2 c = l2Inner e b (hessian P π A (0, c)).2 := by
  have hsym : ∀ ν μ : Form M, l2Inner e ν μ = l2Inner e μ ν := fun ν μ => by
    simp only [l2Inner, real_inner_comm]
  have hcont : ∀ {B : Form M}, IsConnection B → ∀ a, Continuous (starCovCurl e A B a) := by
    intro B hB a
    have h : ∀ i, Continuous (A i) := fun i => (hA i).1.continuous
    have h' : ∀ i, Continuous (B i) := fun i => (hB i).1.continuous
    have h'' : ∀ i j, Continuous (e.deriv i (B j)) :=
      fun i j => (e.contMDiff_deriv i (hB j).1).continuous
    have hs : ∀ i j k, Continuous (Manifold.structureFunction e.isFrame i j k) := fun i j k =>
      (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous
    unfold starCovCurl
    simp only [Ring.lie_def]
    fun_prop
  have hadd : ∀ {u v w : Form M}, (∀ a, Continuous (u a)) → (∀ a, Continuous (v a)) →
      (∀ a, Continuous (w a)) → l2Inner e (u + v) w = l2Inner e u w + l2Inner e v w := by
    intro u v w hu hv hw
    simp only [l2Inner, Pi.add_apply, inner_add_left, Finset.sum_add_distrib]
    exact integral_add (integrable_inner_forms e hu hw) (integrable_inner_forms e hv hw)
  have hg : ∀ {B : Form M}, IsConnection B → ∀ a, Continuous (P.gradientDeriv π A B a) :=
    fun hB a => continuous_gradientDeriv P π hA hB a
  rw [hsym b, hessian_form_snd, hessian_form_snd,
    hadd (hcont hb) (hg hb) fun a => (hc a).1.continuous,
    hadd (hcont hc) (hg hc) fun a => (hb a).1.continuous,
    l2Inner_starCovCurl_comm e hA hb hc, l2Inner_gradientDeriv_comm P π hA hb hc,
    hsym b (starCovCurl e A c)]

end GaugeAnalysis

end
